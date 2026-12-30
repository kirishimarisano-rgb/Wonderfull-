import Lean

open Lean Elab

namespace LeanProofWorker

/-- Foundational axioms allowed in formal-papers. -/
def foundationalAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Standard foundational axioms forbidden under strict audit (zero sorry / native_decide). -/
def forbiddenAxioms : List Name :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler, `Lean.ofReduceNat]

/-- Build Lean Options matching upstream `lakefile.toml` with synchronous elaboration. -/
def buildStrictOptions : Options :=
  let o : Options := {}
  let o := o.set `Elab.async (DataValue.ofBool false)
  let o := o.set `pp.unicode.fun (DataValue.ofBool true)
  let o := o.set `autoImplicit (DataValue.ofBool false)
  let o := o.set `relaxedAutoImplicit (DataValue.ofBool false)
  let o := o.set `maxSynthPendingDepth (DataValue.ofNat 3)
  let o := o.set `warn.sorry (DataValue.ofBool true)
  let o := o.set `warningAsError (DataValue.ofBool true)
  let o := o.set `weak.linter.flexible (DataValue.ofBool true)
  let o := o.set `weak.linter.mathlibStandardSet (DataValue.ofBool true)
  let o := o.set `weak.linter.sorryStatement (DataValue.ofBool true)
  let o := o.set `weak.linter.structurePropField (DataValue.ofBool true)
  let o := o.set `weak.linter.style.header (DataValue.ofBool false)
  let o := o.set `weak.linter.style.longFile (DataValue.ofNat 1500)
  let o := o.set `weak.linter.style.longFileDefValue (DataValue.ofNat 1500)
  o

structure AxiomState where
  seen   : NameMap (Array Name) := {}
  axioms : NameSet := {}

abbrev AxiomM := ReaderT Environment (StateM AxiomState)

private partial def collectAxiomsRec (c : Name) : AxiomM Unit := do
  let s ← get
  if let some axs := s.seen.find? c then
    modify fun st => { st with axioms := axs.foldl (·.insert ·) st.axioms }
    return
  let saved := s.axioms
  modify fun st => { st with axioms := {}, seen := st.seen.insert c #[] }
  let env ← read
  let collect (e : Expr) : AxiomM Unit := e.getUsedConstants.forM collectAxiomsRec
  if forbiddenAxioms.contains c || foundationalAxioms.contains c || (c.toString.splitOn "megatheoremAx").length > 1 then
    modify fun st => { st with axioms := st.axioms.insert c }
  else
    -- Only recurse into local module declarations (map₂) and non-module defs/thms;
    -- in Lean 4.36 module mode, imported theorem proofs are opaque stubs in .olean
    -- (full transitive audit across all 4,500+ imported modules is also run via `lake exe axioms`).
    match env.constants.map₂.find? c with
    | some (.axiomInfo v) =>
      modify fun st => { st with axioms := st.axioms.insert c }
      collect v.type
    | some (.defnInfo v) | some (.thmInfo v) | some (.opaqueInfo v) =>
      collect v.type
      collect v.value
    | some (.ctorInfo v) | some (.recInfo v) =>
      collect v.type
    | some (.inductInfo v) =>
      collect v.type
      v.ctors.forM collectAxiomsRec
    | some (.quotInfo _) => pure ()
    | none =>
      -- Check if an imported constant is a real kernel axiom (not a module-elided theorem stub):
      -- real foundational/forbidden axioms were already caught above; walk imported thm/defn if body present.
      match env.checked.get.find? c with
      | some (.defnInfo v) | some (.thmInfo v) =>
        collect v.type
        collect v.value
      | _ => pure ()
  let result := (← get).axioms.toArray.qsort Name.lt
  modify fun st => { seen := st.seen.insert c result, axioms := result.foldl (·.insert ·) saved }

/-- Collect axioms reachable from `declName` within local declarations & kernel axioms. -/
def collectTransitiveAxioms (env : Environment) (declName : Name) : Array Name :=
  let go : AxiomM (Array Name) := do
    collectAxiomsRec declName
    return ((← get).seen.find? declName).getD #[]
  (go.run (env.setExporting false)).run' {}

/-- Extract user-visible name (stripping `_private.<mod>.<idx>.` prefix if private). -/
def toUserName (n : Name) : Name :=
  (Lean.privateToUserName? n).getD n

/-- True iff any component of `toUserName n` is an internal compiler/elaborator auxiliary name. -/
def isAuxDeclName (n : Name) : Bool :=
  let rec check : Name → Bool
    | .anonymous => false
    | .num _ _ => true
    | .str p s =>
      if s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
         s.startsWith "eq_" || s == "eq_def" || s == "elim" || s == "rec" ||
         s == "casesOn" || s.startsWith "simp_" || s.endsWith "_eq_1" ||
         s == "congr_simp" || s == "brecOn" || s == "below" then true
      else check p
  match n with
  | .anonymous => true
  | _ => check (toUserName n)

structure SubgoalInfo where
  startByte : Nat
  endByte   : Nat
  kind      : String
  goalBefore : String
  goalAfter  : String
  deriving Inhabited

structure DeclSnap where
  fullName           : Name
  userName           : Name
  isPrivate          : Bool
  levelParams        : List Name
  type               : Expr
  baselineAxioms     : Array Name
  baselineHeartbeats : Nat
  baselineMs         : Nat
  startByte          : Nat
  endByte            : Nat
  preState           : Command.State
  subgoals           : Array SubgoalInfo

/-- Walk an `InfoTree` to extract tactic subgoals for `have` blocks (for long-proof slicing). -/
partial def extractHaveSubgoals (tree : InfoTree) (srcLen : Nat) : IO (Array SubgoalInfo) := do
  let ref ← IO.mkRef (#[] : Array SubgoalInfo)
  let rec go (ctx? : Option ContextInfo) (t : InfoTree) : IO Unit := do
    match t with
    | .context pctx child =>
      go (pctx.mergeIntoOuter? ctx?) child
    | .node info children =>
      match info, ctx? with
      | .ofTacticInfo ti, some ctx =>
        let k := ti.stx.getKind.toString
        if (k.splitOn "tacticHave").length > 1 || (k.splitOn "tacticSuffices").length > 1 then
          if let (some sp, some ep) := (ti.stx.getPos?, ti.stx.getTailPos?) then
            if sp.byteIdx < ep.byteIdx && ep.byteIdx <= srcLen && (ep.byteIdx - sp.byteIdx) >= 40 then
              let gBefore ← match ti.goalsBefore.head? with
                | some g =>
                  try
                    let fmt ← ({ ctx with mctx := ti.mctxBefore }).runMetaM {} (Meta.ppGoal g)
                    pure fmt.pretty
                  catch _ => pure ""
                | none => pure ""
              let gAfter ← match ti.goalsAfter.head? with
                | some g =>
                  try
                    let fmt ← ({ ctx with mctx := ti.mctxAfter }).runMetaM {} (Meta.ppGoal g)
                    pure fmt.pretty
                  catch _ => pure ""
                | none => pure ""
              ref.modify (·.push {
                startByte := sp.byteIdx
                endByte := ep.byteIdx
                kind := k
                goalBefore := gBefore
                goalAfter := gAfter
              })
      | _, _ => pure ()
      for c in children do
        go ctx? c
    | .hole _ => pure ()
  go none tree
  ref.get

/-- Convert a MessageLog into separate arrays of error and warning strings. -/
def collectMessages (mlog : MessageLog) : IO (Array String × Array String) := do
  let mut errs : Array String := #[]
  let mut warns : Array String := #[]
  for msg in mlog.toList do
    let txt ← msg.toString (includeEndPos := false)
    match msg.severity with
    | .error => errs := errs.push txt.trimAscii.toString
    | .warning => warns := warns.push txt.trimAscii.toString
    | .information => pure ()
  return (errs, warns)

/-- Check if a single candidate command elaborates cleanly from `snap.preState`. -/
def verifyCandidate (snap : DeclSnap) (code : String) (fileName : String) : IO Json := do
  let inputCtx := Parser.mkInputContext code fileName
  let pmctx : Parser.ParserModuleContext := {
    env := snap.preState.env
    options := snap.preState.scopes.head!.opts
  }
  let mut pstate : Parser.ModuleParserState := {}
  let mut mlog : MessageLog := {}
  let mut cmds : Array Syntax := #[]
  let mut guardCount := 0
  while guardCount < 16 do
    guardCount := guardCount + 1
    let (stx, pstate', mlog') := Parser.parseCommand inputCtx pmctx pstate mlog
    pstate := pstate'
    mlog := mlog'
    if Parser.isTerminalCommand stx then
      break
    cmds := cmds.push stx

  let (parseErrs, parseWarns) ← collectMessages mlog
  if !parseErrs.isEmpty || cmds.size != 1 then
    let extraErr := if cmds.size != 1 then
      #[s!"Expected exactly 1 top-level declaration command, got {cmds.size}"]
    else #[]
    return Json.mkObj [
      ("ok", Json.bool false),
      ("signature_ok", Json.bool false),
      ("axioms_ok", Json.bool false),
      ("single_cmd", Json.bool (cmds.size == 1)),
      ("axioms", Json.arr #[]),
      ("heartbeats", Json.num 0),
      ("elapsed_ms", Json.num 0),
      ("errors", Json.arr ((parseErrs ++ extraErr).map Json.str)),
      ("warnings", Json.arr (parseWarns.map Json.str))
    ]

  let stx := cmds[0]!
  let prePriv := snap.preState.env.setExporting false
  let preLocalMap := prePriv.constants.map₂
  let cmdCtx : Command.Context := {
    fileName := fileName
    fileMap := inputCtx.fileMap
    snap? := none
    cancelTk? := none
  }
  let initState : Command.State := {
    snap.preState with
    messages := mlog
    infoState := { enabled := false }
    snapshotTasks := #[]
  }

  let hb0 ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  let (elabErr?, postState) ←
    match ← ((Command.elabCommandTopLevel stx).run cmdCtx |>.run initState).toBaseIO with
    | .ok (_, st) => pure (none, st)
    | .error e =>
      let msg ← e.toMessageData.toString
      pure (some msg, initState)
  let t1 ← IO.monoMsNow
  let hb1 ← IO.getNumHeartbeats

  let (errs0, warns) ← collectMessages postState.messages
  let errs := match elabErr? with
    | some e => errs0.push e
    | none => errs0

  -- Verify exact kernel signature and no smuggled extra non-aux declarations
  let postPriv := postState.env.setExporting false
  let mut signatureOk := false
  let mut extraNonAux : Array String := #[]
  match postPriv.checked.get.find? snap.fullName with
  | some (.thmInfo info) =>
    if info.levelParams == snap.levelParams && info.type == snap.type then
      signatureOk := true
    else
      extraNonAux := extraNonAux.push s!"Signature mismatch on {snap.userName}"
  | _ =>
    extraNonAux := extraNonAux.push s!"Expected theorem {snap.userName} not found after elaboration"

  -- Reject any newly introduced non-auxiliary constant other than snap.fullName (or compiler-reserved/aux children)
  for (cname, _) in postPriv.constants.map₂.toList do
    if !preLocalMap.contains cname && cname != snap.fullName && !isAuxDeclName cname &&
       !Lean.isReservedName postPriv cname &&
       !snap.fullName.isPrefixOf cname && !(toUserName snap.fullName).isPrefixOf (toUserName cname) then
      extraNonAux := extraNonAux.push s!"Unexpected extra declaration introduced: {cname}"

  let allErrs := errs ++ extraNonAux
  let axioms := if signatureOk then collectTransitiveAxioms postState.env snap.fullName else #[]
  let axiomsOk := signatureOk &&
    axioms.all fun ax =>
      !forbiddenAxioms.contains ax &&
      (foundationalAxioms.contains ax || snap.baselineAxioms.contains ax)

  let ok := allErrs.isEmpty && warns.isEmpty && signatureOk && axiomsOk
  return Json.mkObj [
    ("ok", Json.bool ok),
    ("signature_ok", Json.bool signatureOk),
    ("axioms_ok", Json.bool axiomsOk),
    ("single_cmd", Json.bool true),
    ("axioms", Json.arr (axioms.map (Json.str ·.toString))),
    ("heartbeats", Json.num (hb1 - hb0)),
    ("elapsed_ms", Json.num (t1 - t0)),
    ("errors", Json.arr (allErrs.map Json.str)),
    ("warnings", Json.arr (warns.map Json.str))
  ]

/-- Export relevant imported Mathlib/Paper lemma names and types to JSONL for retrieval. -/
def exportRelevantLemmas (env : Environment) (outPath : String) : IO Nat := do
  let prefixes := #[
    "Matrix.", "Finset.", "Fin.", "ZMod.", "Equiv.", "Polynomial.",
    "Ideal.", "Algebra.", "IsPrimitiveRoot.", "legendreSym.", "Complex.",
    "Nat.", "Int.", "Subgroup.", "orderOf", "frobenius", "minpoly.",
    "IsCoprime.", "Units.", "RingHom.", "CharP.", "geom_sum", "pow_", "mul_",
    "neg_one_pow", "Odd.", "Even."
  ]
  let privEnv := env.setExporting false
  let mut lines : Array String := #[]
  let mut count : Nat := 0
  for (n, cinfo) in privEnv.constants.map₁.toList do
    let ns := n.toString
    if !isAuxDeclName n && !Lean.isPrivateName n then
      if prefixes.any (ns.startsWith ·) then
        match cinfo with
        | .thmInfo v =>
          let tyStr := toString v.type
          -- Keep concise signature entries (skip giant internal types)
          if tyStr.length <= 400 then
            let obj := Json.mkObj [
              ("name", Json.str ns),
              ("kind", Json.str "thm"),
              ("type_raw", Json.str tyStr)
            ]
            lines := lines.push obj.compress
            count := count + 1
            if count >= 25000 then break
        | _ => pure ()
  IO.FS.writeFile outPath ("\n".intercalate lines.toList ++ "\n")
  return count

def parseModuleName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc seg => if seg.isEmpty then acc else .str acc seg) .anonymous

def usage : String :=
  "Usage: lean_proof_worker --file <path> --module <ModName> [--extract-subgoals] [--no-loop]"

partial def parseArgs (args : List String) (file : String) (mod : String) (subgoals : Bool) (noLoop : Bool) :
    (String × String × Bool × Bool) :=
  match args with
  | "--file" :: f :: rest => parseArgs rest f mod subgoals noLoop
  | "--module" :: m :: rest => parseArgs rest file m subgoals noLoop
  | "--extract-subgoals" :: rest => parseArgs rest file mod true noLoop
  | "--no-loop" :: rest => parseArgs rest file mod subgoals true
  | _ :: rest => parseArgs rest file mod subgoals noLoop
  | [] => (file, mod, subgoals, noLoop)

def main (args : List String) : IO UInt32 := do
  let (filePath, modStr, doSubgoals, noLoop) := parseArgs args "" "" false false
  if filePath.isEmpty || modStr.isEmpty then
    IO.eprintln usage
    return 1

  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution

  let input ← IO.FS.readFile filePath
  let opts := buildStrictOptions
  let modName := parseModuleName modStr
  let inputCtx := Parser.mkInputContext input filePath
  let (header, pstate0, mlog0) ← Parser.parseHeader inputCtx
  let (env0, mlog1) ← Elab.processHeader header opts mlog0 inputCtx 0 #[] false modName

  let mut cmdState := Command.mkState env0 mlog1 opts
  cmdState := { cmdState with infoState := { enabled := doSubgoals } }
  let mut pstate := pstate0
  let mut snaps : Std.HashMap String DeclSnap := {}
  let mut declJsonList : Array Json := #[]
  let mut startupErrs : Array String := #[]

  let cmdCtx : Command.Context := {
    fileName := filePath
    fileMap := inputCtx.fileMap
    snap? := none
    cancelTk? := none
  }

  let mut step := 0
  while step < 2000 do
    step := step + 1
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := cmdState.scopes.head!.opts
    }
    let (stx, pstate', mlog') := Parser.parseCommand inputCtx pmctx pstate cmdState.messages
    if Parser.isTerminalCommand stx then
      break
    let preState : Command.State := {
      cmdState with
      messages := {}
      infoState := { enabled := false }
      snapshotTasks := #[]
    }
    let prePriv := cmdState.env.setExporting false
    let preLocalMap := prePriv.constants.map₂
    let runState : Command.State := {
      cmdState with
      messages := mlog'
      infoState := { enabled := doSubgoals }
      snapshotTasks := #[]
    }
    let hb0 ← IO.getNumHeartbeats
    let t0 ← IO.monoMsNow
    let (stepErr?, postState) ←
      match ← ((Command.elabCommandTopLevel stx).run cmdCtx |>.run runState).toBaseIO with
      | .ok (_, st) => pure (none, st)
      | .error e =>
        let msg ← e.toMessageData.toString
        pure (some msg, runState)
    let t1 ← IO.monoMsNow
    let hb1 ← IO.getNumHeartbeats

    if let some e := stepErr? then
      startupErrs := startupErrs.push e
    let (errs, warns) ← collectMessages postState.messages
    for e in errs do startupErrs := startupErrs.push e
    for w in warns do startupErrs := startupErrs.push s!"WARN: {w}"

    -- Detect newly added top-level theorem/lemma constants (filtering out compiler-reserved & aux lemmas)
    let postPriv := postState.env.setExporting false
    let mut addedThms : Array (Name × TheoremVal) := #[]
    for (cname, cinfo) in postPriv.constants.map₂.toList do
      if !preLocalMap.contains cname && !isAuxDeclName cname && !Lean.isReservedName postPriv cname then
        match cinfo with
        | .thmInfo tv => addedThms := addedThms.push (cname, tv)
        | _ => pure ()
    -- Keep root theorem declarations (exclude any constant prefixed by another added theorem)
    let rootThms := addedThms.filter fun (c, _) =>
      let cu := toUserName c
      !addedThms.any fun (other, _) =>
        let ou := toUserName other
        ou != cu && ou.isPrefixOf cu

    if rootThms.size == 1 then
      let (fullName, tv) := rootThms[0]!
      let userName := toUserName fullName
      let isPriv := Lean.isPrivateName fullName
      let axs := collectTransitiveAxioms postState.env fullName
      let startByte := (stx.getPos?.map (·.byteIdx)).getD pstate.pos.byteIdx
      let endByte := (stx.getTailPos?.map (·.byteIdx)).getD pstate'.pos.byteIdx
      let mut subgoals : Array SubgoalInfo := #[]
      if doSubgoals then
        for tree in postState.infoState.trees do
          let sgs ← extractHaveSubgoals tree input.utf8ByteSize
          subgoals := subgoals ++ sgs
      let snap : DeclSnap := {
        fullName := fullName
        userName := userName
        isPrivate := isPriv
        levelParams := tv.levelParams
        type := tv.type
        baselineAxioms := axs
        baselineHeartbeats := hb1 - hb0
        baselineMs := t1 - t0
        startByte := startByte
        endByte := endByte
        preState := preState
        subgoals := subgoals
      }
      snaps := snaps.insert userName.toString snap
      let sgJsons := subgoals.map fun sg => Json.mkObj [
        ("start_byte", Json.num sg.startByte),
        ("end_byte", Json.num sg.endByte),
        ("kind", Json.str sg.kind),
        ("goal_before", Json.str sg.goalBefore),
        ("goal_after", Json.str sg.goalAfter)
      ]
      declJsonList := declJsonList.push <| Json.mkObj [
        ("user_name", Json.str userName.toString),
        ("full_name", Json.str fullName.toString),
        ("is_private", Json.bool isPriv),
        ("start_byte", Json.num startByte),
        ("end_byte", Json.num endByte),
        ("baseline_heartbeats", Json.num (hb1 - hb0)),
        ("baseline_ms", Json.num (t1 - t0)),
        ("baseline_axioms", Json.arr (axs.map (Json.str ·.toString))),
        ("subgoals", Json.arr sgJsons)
      ]

    cmdState := { postState with messages := {}, infoState := { enabled := doSubgoals } }
    pstate := pstate'

  let readyObj := Json.mkObj [
    ("event", Json.str "ready"),
    ("file", Json.str filePath),
    ("module", Json.str modStr),
    ("decl_count", Json.num declJsonList.size),
    ("declarations", Json.arr declJsonList),
    ("startup_errors", Json.arr (startupErrs.map Json.str))
  ]
  let stdout ← IO.getStdout
  stdout.putStrLn readyObj.compress
  stdout.flush

  if noLoop then
    return 0

  let stdin ← IO.getStdin
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    match Json.parse trimmed with
    | .error err =>
      let resp := Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"JSON parse error: {err}")]
      stdout.putStrLn resp.compress
      stdout.flush
    | .ok req =>
      let op := (req.getObjValAs? String "op").toOption.getD ""
      if op == "quit" then
        break
      else if op == "ping" then
        stdout.putStrLn (Json.mkObj [("ok", Json.bool true), ("op", Json.str "pong")]).compress
        stdout.flush
      else if op == "export_lemmas" then
        let outPath := (req.getObjValAs? String "out").toOption.getD "/tmp/lemmas.jsonl"
        let n ← exportRelevantLemmas cmdState.env outPath
        stdout.putStrLn (Json.mkObj [("ok", Json.bool true), ("count", Json.num n), ("out", Json.str outPath)]).compress
        stdout.flush
      else if op == "verify" then
        let reqId := (req.getObjValAs? String "id").toOption.getD ""
        let decl := (req.getObjValAs? String "decl").toOption.getD ""
        let code := (req.getObjValAs? String "code").toOption.getD ""
        match snaps.get? decl with
        | none =>
          let resp := Json.mkObj [
            ("id", Json.str reqId),
            ("decl", Json.str decl),
            ("ok", Json.bool false),
            ("errors", Json.arr #[Json.str s!"Unknown declaration: {decl}"])
          ]
          stdout.putStrLn resp.compress
          stdout.flush
        | some snap =>
          let res ← verifyCandidate snap code filePath
          let resp := match res with
            | .obj kvs =>
              Json.obj (kvs.insert "id" (Json.str reqId) |>.insert "decl" (Json.str decl))
            | other => other
          stdout.putStrLn resp.compress
          stdout.flush
      else
        stdout.putStrLn (Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"Unknown op: {op}")]).compress
        stdout.flush

  return 0

end LeanProofWorker

def main (args : List String) : IO UInt32 := LeanProofWorker.main args
