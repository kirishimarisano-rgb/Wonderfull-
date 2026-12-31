"""Stage 1 & 2 (Engine v2): Dynamic-routed L4 GPU vLLM batch neural proof compression,
retrieval-augmented InfoTree subgoal slicing, localized multi-round compiler-error feedback,
and pre-acceptance Mathlib 100-char / linter style gating with persistent Lean 4.36.0 CPU pool."""

from __future__ import annotations

import argparse
import json
import os
import re
import time
from typing import Any, Dict, List, Optional, Tuple

from metrics import (
    ProofMetrics,
    check_mathlib_style,
    compute_metrics,
    count_lean_tokens,
    count_non_comment_lines,
    discover_paper_files,
    passes_pareto_gate,
    route_declaration,
    split_decl_header_proof,
    static_anticheat_check,
)
from retriever import LocalLemmaRetriever, parse_lean_declarations_from_file
from stage0_deterministic import (
    find_deletable_spans,
    find_subblocks,
    generate_calc_collapses,
    generate_inline_single_have,
    generate_rw_merges,
)
from stage3_style_wrap import wrap_decl_proof_lines
from worker_pool import MultiFileVerifierPool


def short_decl_name(decl_key: str) -> str:
    return decl_key.split("::")[-1].split(".")[-1]


def count_retrieved_lemma_hits(
    new_code: str,
    old_code: str,
    retrieved_lemmas: List[Tuple[str, str]],
) -> int:
    """Count distinct retrieved lemma short/full names newly used in `new_code` (not in `old_code`)."""
    hits = 0
    for lname, _ in retrieved_lemmas:
        sname = lname.split(".")[-1]
        if (lname in new_code and lname not in old_code) or (
            len(sname) >= 4
            and re.search(rf"\b{re.escape(sname)}\b", new_code)
            and not re.search(rf"\b{re.escape(sname)}\b", old_code)
        ):
            hits += 1
    return hits


def strip_think_blocks(text: str) -> str:
    if "</think>" in text:
        text = text.split("</think>")[-1]
    text = re.sub(r"<think>.*?</think>", "", text, flags=re.DOTALL)
    return text.strip()


def extract_code_block(text: str) -> str:
    clean = strip_think_blocks(text)
    blocks = re.findall(r"```(?:lean4|lean)?\s*\n(.*?)```", clean, flags=re.DOTALL)
    if blocks:
        return blocks[-1].strip()
    return clean.strip()


def extract_proof_body(llm_output: str, decl_short_name: str) -> Optional[str]:
    """Extract ONLY the proof body after `:=` so the exact byte-identical upstream header is always preserved."""
    code = extract_code_block(llm_output)
    if not code:
        return None
    m_decl = re.search(
        rf"(?:private\s+|protected\s+)?(?:theorem|lemma)\s+{re.escape(decl_short_name)}\b",
        code,
    )
    if m_decl:
        sub = code[m_decl.start() :]
        try:
            _, proof = split_decl_header_proof(sub)
        except ValueError:
            return None
    else:
        m_any = re.search(r"(?:private\s+|protected\s+)?(?:theorem|lemma)\s+\S+", code)
        if m_any:
            sub = code[m_any.start() :]
            try:
                _, proof = split_decl_header_proof(sub)
            except ValueError:
                return None
        elif code.lstrip().startswith(":="):
            proof = code.lstrip()[2:]
        elif code.lstrip().startswith("by"):
            proof = " " + code.lstrip()
        else:
            indented = "\n".join("  " + ln if ln.strip() else "" for ln in code.splitlines())
            proof = " by\n" + indented

    cut_lines = []
    for ln in proof.splitlines():
        if re.match(r"^(?:end\s+Papers|theorem\s+|lemma\s+|private\s+lemma\s+|private\s+theorem\s+|def\s+|#)", ln):
            break
        cut_lines.append(ln)
    proof = "\n".join(cut_lines).rstrip()
    if not proof.strip():
        return None
    if not proof.startswith((" ", "\n")):
        proof = " " + proof
    return proof


def extract_subblock_replacement(llm_output: str, expected_indent: str) -> Optional[str]:
    code = extract_code_block(llm_output)
    if not code:
        return None
    lines = [ln.rstrip() for ln in code.splitlines() if ln.strip() != ""]
    if not lines:
        return None
    # Strip accidental enclosing `theorem ... := by` if model emitted it
    if re.match(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+", lines[0]):
        return None
    min_ind = min(len(ln) - len(ln.lstrip(" ")) for ln in lines)
    norm = [ln[min_ind:] for ln in lines]
    return "\n".join(expected_indent + ln for ln in norm)


def build_file_context(paper_dir: str, file_path: str, decl_start_byte: int, file_bytes_map: Dict[str, bytes]) -> str:
    parts: List[str] = []
    cur_prefix = file_bytes_map[file_path][:decl_start_byte].decode("utf-8", errors="ignore")

    # Auto-resolve paper-local `import Papers.<Mod>` dependencies
    dep_files: List[str] = []
    for ln in cur_prefix.splitlines():
        m = re.match(r"^(?:public\s+)?import\s+(Papers\.[A-Za-z0-9_.]+)", ln.strip())
        if m:
            cand_rel = m.group(1).replace(".", "/") + ".lean"
            if cand_rel in file_bytes_map and cand_rel != file_path:
                dep_files.append(cand_rel)

    opens = [ln.strip() for ln in cur_prefix.splitlines() if re.match(r"^(?:open|namespace)\s+", ln.strip())]
    if opens:
        parts.append("-- Active namespace & open directives:\n" + "\n".join(opens))

    paper_sigs: List[str] = []
    for df in dep_files:
        for _, sig in parse_lean_declarations_from_file(os.path.join(paper_dir, df), max_sig_chars=220):
            paper_sigs.append(sig)
    cur_lines = cur_prefix.splitlines()
    i = 0
    while i < len(cur_lines):
        ln = cur_lines[i]
        if re.match(r"^(?:@\[[^\]]+\]\s+)*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def)\s+", ln):
            buf = [ln.strip()]
            j = i + 1
            while j < len(cur_lines) and ":=" not in buf[-1] and j - i < 5:
                s = cur_lines[j].strip()
                if not s or s.startswith("--"):
                    break
                buf.append(s)
                j += 1
            sig = " ".join(buf)
            if ":=" in sig:
                sig = sig.split(":=", 1)[0].strip()
            paper_sigs.append(sig[:220])
            i = j
        else:
            i += 1

    if paper_sigs:
        parts.append("-- Available paper definitions & previously proved lemmas:\n" + "\n".join(paper_sigs[-24:]))
    return "\n\n".join(parts)


def format_chat(tokenizer: Any, user_prompt: str, enable_thinking: bool = False) -> str:
    messages = [{"role": "user", "content": user_prompt}]
    try:
        return tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
            enable_thinking=enable_thinking,
        )
    except TypeError:
        return tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
        )


def make_refactor_prompt(
    file_ctx: str,
    retrieved_lemmas: List[Tuple[str, str]],
    current_code: str,
    cur_lines: int,
    cur_tokens: int,
) -> str:
    lemma_txt = "\n".join(f"  {sig}" for _, sig in retrieved_lemmas[:8])
    return (
        "You are an expert Lean 4 (v4.36.0 / Mathlib) proof compression & refactoring engineer.\n"
        "Rewrite ONLY the proof body of the theorem/lemma below to minimize Lean lexical tokens AND line count.\n"
        "Strict rules (enforced by Lean 4.36.0 kernel + `warningAsError = true` + `linter.mathlibStandardSet` + `linter.flexible`):\n"
        "1. Keep the EXACT theorem/lemma declaration header before `:=` unchanged.\n"
        "2. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO warnings.\n"
        "3. Preserve valid Lean 4.36.0 Mathlib lemma names already used in the proof (do NOT invent nonexistent Mathlib names!).\n"
        "4. High-yield compression moves:\n"
        "   - Inline single-use `have` bindings directly into `rw [...]`, `exact ...`, `simpa [...] using ...`, or `rwa [...]`\n"
        "   - Collapse multi-step `calc` blocks into `rw [...]; ring` / `linear_combination` / `simp [...]` / `calc` with fewer lines\n"
        "   - Fuse consecutive `rw` steps into one `rw [...]` and combine `intro`/`obtain`/`rcases`\n"
        "   - Replace verbose `Nat`/`Int` case splits and arithmetic `have` chains with `omega`, `ring`, `linarith`, `nlinarith`, or `grind`\n"
        "   - Avoid non-terminal `simp` (use `simp only [...]` if more tactics follow, or close the goal with `simp [...]` / `simpa [...]`)\n"
        "   - Do NOT cram tactics with `;` if it adds tokens; genuinely simplify the proof terms!\n"
        "5. Output ONLY the rewritten declaration inside a single ```lean4 ... ``` code block (no explanation).\n\n"
        f"{file_ctx}\n\n"
        f"-- Relevant Mathlib 4.36.0 lemmas:\n{lemma_txt}\n\n"
        f"-- Current valid proof ({cur_lines} proof lines, {cur_tokens} proof tokens). Compress it:\n"
        f"```lean4\n{current_code}\n```"
    )


def make_structural_prompt(
    file_ctx: str,
    retrieved_lemmas: List[Tuple[str, str]],
    current_code: str,
    cur_lines: int,
    cur_tokens: int,
) -> str:
    lemma_txt = "\n".join(f"  {sig}" for _, sig in retrieved_lemmas[:12])
    return (
        "You are an expert Lean 4.36.0 mathematician. Find a MUCH SHORTER, cleaner proof of the theorem below "
        "(either by radically simplifying the given proof structure or by using a direct Mathlib lemma/tactic).\n"
        "Requirements: exact same declaration header, zero `sorry`/`admit`/`native_decide`, zero warnings, low heartbeats.\n"
        "Output ONLY the theorem/lemma inside a single ```lean4 ... ``` block.\n\n"
        f"{file_ctx}\n\n"
        f"-- Available Mathlib 4.36.0 lemmas in scope:\n{lemma_txt}\n\n"
        f"-- Current proof ({cur_lines} lines, {cur_tokens} tokens):\n"
        f"```lean4\n{current_code}\n```"
    )


def make_subgoal_prompt(
    decl_header: str,
    goal_before: str,
    subblock_src: str,
    sub_lines: int,
    sub_tokens: int,
    block_kind: str,
    retrieved_lemmas: Optional[List[Tuple[str, str]]] = None,
) -> str:
    goal_part = f"-- Lean 4 tactic goal state BEFORE this block:\n{goal_before[:900]}\n\n" if goal_before else ""
    lemma_part = ""
    if retrieved_lemmas:
        lemma_txt = "\n".join(f"  {sig}" for _, sig in retrieved_lemmas[:8])
        lemma_part = f"-- Relevant Lean 4.36.0 Mathlib & paper-local lemmas:\n{lemma_txt}\n\n"
    if block_kind == "have":
        instr = (
            "Compress this `have`/`suffices` block into a MUCH shorter Lean 4.36.0 version (1–3 lines). "
            "Keep the exact binding name (e.g. `have hfoo ... := ...`) so downstream lines still compile! "
            "Every line MUST be <= 100 chars (`linter.style.longLine`). Avoid non-terminal `simp` (`linter.flexible`) "
            "and unused simp args. Prefer retrieved Mathlib 4.36.0 lemmas or standard tactics "
            "(`omega`, `ring`, `linarith`, `nlinarith`, `grind`, `simp only [...]`, `simpa [...]`, `rw [...]`, `exact ...`)."
        )
    elif block_kind == "calc":
        instr = (
            "Replace this verbose `calc` block with a MUCH shorter Lean 4.36.0 proof (1–3 lines, <= 100 chars/line, "
            "e.g. `rw [...]` + `ring`, `simpa [...]`, `linear_combination`, or a 2-line `calc`). Zero warnings, zero `sorry`."
        )
    else:
        instr = (
            "Compress this bullet branch (`· ...`) into a MUCH shorter Lean 4.36.0 tactic block (1–3 lines, <= 100 chars/line), "
            "keeping the leading `· ` bullet and closing the branch cleanly with zero warnings."
        )
    return (
        f"{instr}\n"
        "Output ONLY the replacement Lean 4 snippet inside a single ```lean4 ... ``` block (no explanation).\n\n"
        f"-- Enclosing theorem:\n```lean4\n{decl_header} by ...\n```\n\n"
        f"{lemma_part}"
        f"{goal_part}"
        f"-- Sub-block to compress ({sub_lines} lines, {sub_tokens} tokens):\n"
        f"```lean4\n{subblock_src}\n```"
    )


def make_feedback_prompt(
    file_ctx: str,
    failed_code: str,
    errors: List[str],
    warnings: List[str],
    target_max_tokens: int,
) -> str:
    diag = "\n".join((errors + [f"WARNING: {w}" for w in warnings])[:6])[:1500]
    hint = ""
    if any("No goals to be solved" in e for e in errors):
        hint = "NOTE: Lean reported `No goals to be solved` — simply remove the superfluous trailing tactic(s)!\n"
    elif any("flexible" in w.lower() or "flexible" in e.lower() for e in errors for w in (warnings or [""])):
        hint = "NOTE: `linter.flexible` triggered — replace non-terminal `simp` with `simp only [...]` or make it close the goal with `simpa`.\n"
    return (
        "Fix ALL Lean 4.36.0 compiler errors and warnings in the compact proof attempt below while keeping it "
        f"STRICTLY SHORTER than {target_max_tokens} proof tokens.\n"
        f"{hint}"
        "Keep the exact theorem header unchanged; zero `sorry`/`admit`/`native_decide`; zero warnings.\n"
        "Output ONLY the fixed declaration inside a single ```lean4 ... ``` block (no explanation).\n\n"
        f"{file_ctx}\n\n"
        f"-- Compact proof attempt:\n```lean4\n{failed_code}\n```\n\n"
        f"-- Exact Lean 4.36.0 compiler errors & remaining goals:\n```\n{diag}\n```"
    )


def extract_subblocks_for_slicing(rec: Dict[str, Any]) -> List[Dict[str, Any]]:
    """Extract multi-line `have`/`suffices`, `calc`, and `·` bullet sub-blocks (>=3 lines) with InfoTree goals."""
    proof = rec["best_proof"]
    plines = proof.splitlines()
    blocks_out: List[Dict[str, Any]] = []

    sg_goals: Dict[str, str] = {}
    for sg in rec.get("subgoals", []):
        first_ln = next((l.strip() for l in sg.get("source", "").splitlines() if l.strip()), "")
        if first_ln and sg.get("goal_before"):
            sg_goals[first_ln[:48]] = sg["goal_before"]

    # 1. `have` / `suffices` blocks (>= 3 lines)
    for s_i, e_i, h_prefix, indent_str in find_subblocks(plines):
        seg = "\n".join(plines[s_i:e_i])
        n_lines = count_non_comment_lines(seg)
        n_toks = count_lean_tokens(seg)
        if n_lines < 3 or n_toks < 25:
            continue
        first_ln = plines[s_i].strip()[:48]
        blocks_out.append({
            "kind": "have",
            "start_line": s_i,
            "end_line": e_i,
            "indent": indent_str,
            "source": seg,
            "lines": n_lines,
            "tokens": n_toks,
            "goal_before": sg_goals.get(first_ln, ""),
        })

    # 2. `calc` blocks (>= 3 lines)
    n = len(plines)
    for i, ln in enumerate(plines):
        if re.match(r"^\s*calc\s*$", ln):
            base_ind = len(ln) - len(ln.lstrip(" "))
            k = i + 1
            while k < n and (not plines[k].strip() or (len(plines[k]) - len(plines[k].lstrip(" "))) > base_ind):
                k += 1
            while k > i + 1 and not plines[k - 1].strip():
                k -= 1
            seg = "\n".join(plines[i:k])
            n_lines = count_non_comment_lines(seg)
            n_toks = count_lean_tokens(seg)
            if n_lines >= 3 and n_toks >= 30:
                blocks_out.append({
                    "kind": "calc",
                    "start_line": i,
                    "end_line": k,
                    "indent": " " * base_ind,
                    "source": seg,
                    "lines": n_lines,
                    "tokens": n_toks,
                    "goal_before": "",
                })

    # 3. Bullet `· ` branches (>= 4 lines)
    for i, ln in enumerate(plines):
        if re.match(r"^\s*·\s+", ln):
            base_ind = len(ln) - len(ln.lstrip(" "))
            k = i + 1
            while k < n and (not plines[k].strip() or (len(plines[k]) - len(plines[k].lstrip(" "))) > base_ind):
                k += 1
            while k > i + 1 and not plines[k - 1].strip():
                k -= 1
            seg = "\n".join(plines[i:k])
            n_lines = count_non_comment_lines(seg)
            n_toks = count_lean_tokens(seg)
            if n_lines >= 4 and n_toks >= 35:
                blocks_out.append({
                    "kind": "bullet",
                    "start_line": i,
                    "end_line": k,
                    "indent": " " * base_ind,
                    "source": seg,
                    "lines": n_lines,
                    "tokens": n_toks,
                    "goal_before": "",
                })

    seen_spans = set()
    dedup = []
    for b in sorted(blocks_out, key=lambda x: (-x["tokens"], x["start_line"])):
        sp = (b["start_line"], b["end_line"])
        if sp not in seen_spans:
            seen_spans.add(sp)
            dedup.append(b)
    return dedup[:12]


def try_early_stop_trim(full_code: str, header: str, errors: List[str]) -> Optional[str]:
    """
    If Lean reported `line L: ... No goals to be solved`, return a candidate proof
    trimmed before line L (zero-GPU instant repair!).
    """
    for e in errors:
        if "No goals to be solved" in e:
            m = re.search(r":(\d+):\d+:\s*error:\s*No goals to be solved", e)
            if m:
                err_line_1idx = int(m.group(1))
                all_lines = full_code.splitlines()
                hdr_lines = len(header.splitlines())
                if hdr_lines < err_line_1idx <= len(all_lines):
                    trimmed_full = "\n".join(all_lines[: err_line_1idx - 1])
                    if trimmed_full.startswith(header):
                        pb = trimmed_full[len(header) :]
                        if pb.strip():
                            return pb
    return None


def quick_deterministic_polish(
    pool: MultiFileVerifierPool,
    uname: str,
    rec: Dict[str, Any],
    base_m: ProofMetrics,
) -> bool:
    improved = False
    header = rec["header"]
    for _ in range(10):
        changed = False
        best_m = ProofMetrics(**rec["best_metrics"])
        plines = rec["best_proof"].splitlines()
        if best_m.proof_lines <= 2:
            break
        cands: List[Tuple[str, str]] = []
        for s_i, e_i, lbl in find_deletable_spans(plines)[:14]:
            cands.append((lbl, "\n".join(plines[:s_i] + plines[e_i:])))
        cands.extend(generate_inline_single_have(plines)[:8])
        cands.extend(generate_rw_merges(plines)[:8])
        cands.extend(generate_calc_collapses(plines)[:4])
        if not cands:
            break
        items = []
        meta = {}
        for idx, (lbl, new_p) in enumerate(cands):
            if count_lean_tokens(new_p) >= best_m.proof_tokens:
                continue
            code = header + new_p
            rid = f"pol|{idx}"
            items.append((rid, uname, code))
            meta[rid] = (code, new_p, lbl)
        if not items:
            break
        vrs = pool.verify_batch(items, timeout=15.0)
        passing = []
        for vr in vrs:
            if vr.ok:
                code, new_p, lbl = meta[vr.req_id]
                cm = compute_metrics(code, vr.heartbeats, vr.elapsed_ms)
                ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                if ok_g:
                    passing.append((cm, code, new_p, lbl))
        if passing:
            passing.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
            cm, code, new_p, lbl = passing[0]
            rec["best_code"] = code
            rec["best_proof"] = new_p
            rec["best_metrics"] = cm.__dict__
            rec["best_notes"].append(f"polish:{lbl}")
            changed = True
            improved = True
        if not changed:
            break
    return improved


def run_gpu_compression(
    paper_dir: str,
    worker_bin: str,
    input_json: str,
    out_dir: str,
    out_name: str = "final_compressed.json",
    model_id: str = "Qwen/Qwen2.5-Coder-14B-Instruct-AWQ",
    quantization: str = "awq_marlin",
    workers_per_file: int = 4,
    samples_refactor: int = 16,
    samples_structural: int = 8,
    samples_subgoal: int = 16,
    feedback_rounds: int = 3,
    samples_feedback: int = 8,
    min_target_lines: int = 1,
    hb_repeats: int = 3,
    gpu_mem_util: float = 0.88,
    max_model_len: int = 6144,
    stage_prefix: str = "stage1",
    short_line_threshold: int = 20,
    max_line_len: int = 100,
) -> Dict[str, Any]:
    os.makedirs(out_dir, exist_ok=True)
    t_all = time.perf_counter()

    with open(input_json, "r", encoding="utf-8") as f:
        in_data = json.load(f)
    ordered_decls: List[str] = in_data["ordered_decls"]
    records: Dict[str, Dict[str, Any]] = in_data["records"]
    prev_summary = in_data.get("summary", {})

    discovered_files = discover_paper_files(paper_dir)
    file_bytes = {fp: open(os.path.join(paper_dir, fp), "rb").read() for fp, _ in discovered_files}

    t_ret = time.perf_counter()
    retriever = LocalLemmaRetriever()
    n_mathlib = retriever.index_mathlib_imports(paper_dir, [fp for fp, _ in discovered_files])
    n_idx = retriever.index_paper_modules(paper_dir, [fp for fp, _ in discovered_files])
    print(f"[GPU Engine v2] Indexed {n_mathlib} Mathlib + {n_idx - n_mathlib} paper-local Lean 4.36.0 lemmas in {time.perf_counter() - t_ret:.2f}s.")

    file_specs = [(fp, mod, workers_per_file) for fp, mod in discovered_files]
    print(f"[GPU Engine] Starting {workers_per_file * len(file_specs)} persistent Lean 4.36.0 CPU workers...")
    pool = MultiFileVerifierPool(paper_dir, worker_bin, file_specs, extract_subgoals_first=False)
    print(f"[GPU Engine] Persistent Lean pool ready in {pool.startup_sec:.2f}s.")

    # Calibrate baseline & current best median-of-3 heartbeats on this L4 VM CPU (in parallel!)
    print(f"[GPU Engine] Calibrating median-of-{hb_repeats} heartbeats across {len(ordered_decls)} declarations in parallel...")
    t_cal = time.perf_counter()
    base_cal = pool.measure_median_batch(
        [(u, records[u]["baseline_code"]) for u in ordered_decls],
        repeats=hb_repeats,
        timeout=35.0,
    )
    non_base_decls = [u for u in ordered_decls if records[u]["best_stage"] != "baseline"]
    best_cal = pool.measure_median_batch(
        [(u, records[u]["best_code"]) for u in non_base_decls],
        repeats=hb_repeats,
        timeout=35.0,
    )
    for uname in ordered_decls:
        rec = records[uname]
        vr_b, b_hb, b_ms = base_cal[uname]
        if not vr_b.ok:
            raise RuntimeError(f"Baseline verify failed on {uname}: {vr_b.errors}")
        rec["baseline_metrics"]["heartbeats"] = b_hb
        rec["baseline_metrics"]["elapsed_ms"] = b_ms
        if rec["best_stage"] != "baseline":
            vr_c, c_hb, c_ms = best_cal[uname]
            base_m = ProofMetrics(**rec["baseline_metrics"])
            cur_m = compute_metrics(rec["best_code"], c_hb, c_ms)
            ok_g, _ = passes_pareto_gate(cur_m, base_m, base_m)
            if vr_c.ok and ok_g:
                rec["best_metrics"] = cur_m.__dict__
            else:
                rec["best_code"] = rec["baseline_code"]
                rec["best_proof"] = rec["baseline_proof"]
                rec["best_metrics"] = rec["baseline_metrics"]
                rec["best_stage"] = "baseline"
                rec["best_notes"] = []
        else:
            rec["best_metrics"]["heartbeats"] = b_hb
            rec["best_metrics"]["elapsed_ms"] = b_ms
    print(f"[GPU Engine] Heartbeat calibration done in {time.perf_counter() - t_cal:.2f}s.")

    start_tokens_total = sum(records[u]["best_metrics"]["proof_tokens"] for u in ordered_decls)
    start_lines_total = sum(records[u]["best_metrics"]["proof_lines"] for u in ordered_decls)

    # Load vLLM on L4 GPU
    from transformers import AutoTokenizer
    from vllm import LLM, SamplingParams

    print(f"[GPU Engine] Loading {model_id} in vLLM (quant={quantization}, gpu_mem_util={gpu_mem_util}, max_model_len={max_model_len})...")
    t_llm = time.perf_counter()
    tokenizer = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
    llm_kwargs: Dict[str, Any] = {
        "model": model_id,
        "gpu_memory_utilization": gpu_mem_util,
        "max_model_len": max_model_len,
        "trust_remote_code": True,
        "enable_prefix_caching": True,
    }
    used_quant = quantization
    if quantization and quantization.lower() != "none":
        llm_kwargs["quantization"] = quantization
        llm_kwargs["dtype"] = "bfloat16" if "fp8" in quantization.lower() else "float16"
    else:
        llm_kwargs["dtype"] = "bfloat16"
    llm = LLM(**llm_kwargs)
    llm_load_sec = time.perf_counter() - t_llm
    print(f"[GPU Engine] vLLM loaded in {llm_load_sec:.1f}s (quant={used_quant}).")

    target_decls = [
        u for u in ordered_decls
        if records[u]["best_metrics"]["proof_tokens"] >= 6
        and records[u]["best_metrics"]["proof_lines"] >= min_target_lines
    ]
    short_decls = [
        u for u in target_decls
        if route_declaration(
            records[u]["best_metrics"]["proof_lines"],
            records[u]["best_metrics"]["proof_tokens"],
            short_line_threshold=short_line_threshold,
        ) == "stage1_whole_and_stage2"
    ]
    long_routed_decls = [
        u for u in target_decls
        if route_declaration(
            records[u]["best_metrics"]["proof_lines"],
            records[u]["best_metrics"]["proof_tokens"],
            short_line_threshold=short_line_threshold,
        ) == "stage2_subgoal_only"
    ]
    print(
        f"[GPU Engine v2] Dynamic routing (threshold={short_line_threshold}L): "
        f"{len(short_decls)} short decls -> Stage 1A+2, "
        f"{len(long_routed_decls)} medium/long decls -> Stage 2 subgoal-only "
        f"(skipping wasteful whole-proof sampling)."
    )

    ctx_cache = {u: build_file_context(paper_dir, records[u]["file_path"], records[u]["start_byte"], file_bytes) for u in target_decls}
    ret_cache = {u: retriever.query(records[u]["header"] + "\n" + records[u]["best_proof"], top_k=12) for u in target_decls}

    v2_tel: Dict[str, Any] = {
        "short_line_threshold": short_line_threshold,
        "trivial_skipped_decls": len(ordered_decls) - len(target_decls),
        "short_routed_decls": len(short_decls),
        "long_routed_decls": len(long_routed_decls),
        "indexed_mathlib_lemmas": n_mathlib,
        "indexed_paper_lemmas": n_idx - n_mathlib,
        "style_gate_checked": 0,
        "style_gate_wrapped": 0,
        "style_gate_rejected": 0,
        "retriever_queries": len(ret_cache),
        "retriever_hits": sum(1 for v in ret_cache.values() if v),
        "retriever_lemmas_injected": sum(len(v) for v in ret_cache.values()),
        "retriever_valid_with_new_lemma": 0,
        "subgoal_blocks_sliced": 0,
    }

    gpu_gen_tokens_total = 0
    gpu_gen_sec_total = 0.0
    near_misses: Dict[str, List[Dict[str, Any]]] = {u: [] for u in target_decls}
    tried_hashes: Dict[str, set[str]] = {u: {records[u]["best_proof"].strip()} for u in target_decls}

    def save_checkpoint(tag: str) -> None:
        cp_path = os.path.join(out_dir, f"checkpoint_{tag}.json")
        with open(cp_path, "w", encoding="utf-8") as f:
            json.dump({"ordered_decls": ordered_decls, "records": records}, f, indent=2, ensure_ascii=False)

    def evaluate_whole_candidates(cand_list: List[Tuple[str, str, str]], stage_label: str) -> int:
        verify_items: List[Tuple[str, str, str]] = []
        meta: Dict[str, Tuple[str, str, str, str]] = {}
        for idx, (uname, pbody, tag) in enumerate(cand_list):
            rec = records[uname]
            # Engine v2 built-in <=100-char line wrapping + mathlibStandardSet style gate BEFORE verification
            raw_full = rec["header"] + pbody
            full_code = wrap_decl_proof_lines(raw_full, max_len=max_line_len)
            v2_tel["style_gate_checked"] += 1
            if full_code != raw_full:
                v2_tel["style_gate_wrapped"] += 1
            _, wrapped_proof = split_decl_header_proof(full_code)
            norm = wrapped_proof.strip()
            if norm in tried_hashes[uname]:
                continue
            tried_hashes[uname].add(norm)
            if static_anticheat_check(wrapped_proof) is not None:
                continue
            if check_mathlib_style(full_code, max_line_len=max_line_len) is not None:
                v2_tel["style_gate_rejected"] += 1
                continue
            best_m = ProofMetrics(**rec["best_metrics"])
            ctok = count_lean_tokens(wrapped_proof)
            cln = count_non_comment_lines(wrapped_proof)
            if not (ctok < best_m.proof_tokens or (cln < best_m.proof_lines and ctok <= best_m.proof_tokens)):
                continue
            rid = f"{stage_label}|{idx}"
            verify_items.append((rid, uname, full_code))
            meta[rid] = (uname, full_code, wrapped_proof, tag)

        if not verify_items:
            return 0
        print(f"  [{stage_label}] Verifying {len(verify_items)} unique shorter candidates across {len(pool.all_workers)} persistent Lean workers...")
        t_v = time.perf_counter()
        vrs = pool.verify_batch(verify_items, timeout=18.0)
        dt_v = time.perf_counter() - t_v
        n_ok = sum(1 for vr in vrs if vr.ok)
        print(f"  [{stage_label}] Verified {len(vrs)} in {dt_v:.2f}s ({len(vrs)/max(dt_v,1e-6):.1f} checks/s), {n_ok} kernel-valid.")

        # Instant zero-GPU repair for `No goals to be solved` early-finish proofs!
        trim_items: List[Tuple[str, str, str]] = []
        trim_meta: Dict[str, Tuple[str, str, str, str]] = {}
        by_decl_ok: Dict[str, List[Tuple[ProofMetrics, str, str, str]]] = {}

        for vr in vrs:
            uname, full_code, pbody, tag = meta[vr.req_id]
            cm = compute_metrics(full_code, vr.heartbeats, vr.elapsed_ms)
            if vr.ok:
                if count_retrieved_lemma_hits(pbody, records[uname]["best_proof"], ret_cache.get(uname, [])) > 0:
                    v2_tel["retriever_valid_with_new_lemma"] += 1
                by_decl_ok.setdefault(uname, []).append((cm, full_code, pbody, tag))
            else:
                trimmed = try_early_stop_trim(full_code, records[uname]["header"], vr.errors)
                if trimmed and trimmed.strip() not in tried_hashes[uname]:
                    tried_hashes[uname].add(trimmed.strip())
                    if static_anticheat_check(trimmed) is None:
                        t_full = records[uname]["header"] + trimmed
                        trid = f"{stage_label}_trim|{len(trim_items)}"
                        trim_items.append((trid, uname, t_full))
                        trim_meta[trid] = (uname, t_full, trimmed, f"{tag}+trim")
                if vr.single_cmd and (vr.errors or vr.warnings) and len(vr.errors) <= 4:
                    near_misses[uname].append({
                        "code": full_code,
                        "proof": pbody,
                        "tokens": cm.proof_tokens,
                        "lines": cm.proof_lines,
                        "errors": vr.errors,
                        "warnings": vr.warnings,
                        "tag": tag,
                    })

        if trim_items:
            tvrs = pool.verify_batch(trim_items, timeout=15.0)
            for vr in tvrs:
                if vr.ok:
                    uname, full_code, pbody, tag = trim_meta[vr.req_id]
                    cm = compute_metrics(full_code, vr.heartbeats, vr.elapsed_ms)
                    by_decl_ok.setdefault(uname, []).append((cm, full_code, pbody, tag))

        wins = 0
        for uname, ok_list in by_decl_ok.items():
            rec = records[uname]
            base_m = ProofMetrics(**rec["baseline_metrics"])
            best_m = ProofMetrics(**rec["best_metrics"])
            ok_list.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
            for cm, full_code, pbody, tag in ok_list:
                ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                if ok_g:
                    vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, full_code, repeats=hb_repeats)
                    if vr_m.ok:
                        cm2 = compute_metrics(full_code, med_hb, med_ms)
                        ok_g2, _ = passes_pareto_gate(cm2, best_m, base_m)
                        if ok_g2:
                            old_tok, old_ln = best_m.proof_tokens, best_m.proof_lines
                            rec["best_code"] = full_code
                            rec["best_proof"] = pbody
                            rec["best_metrics"] = cm2.__dict__
                            rec["best_stage"] = stage_label
                            rec["best_notes"].append(f"{stage_label}:{tag}")
                            wins += 1
                            print(
                                f"    [WIN {stage_label}] {uname.split('.')[-1]}: "
                                f"tok {old_tok}->{cm2.proof_tokens} (base {base_m.proof_tokens}, -{100*(1-cm2.proof_tokens/base_m.proof_tokens):.1f}%), "
                                f"L {old_ln}->{cm2.proof_lines}, "
                                f"hb {base_m.heartbeats}->{cm2.heartbeats} ({100*(cm2.heartbeats/max(1,base_m.heartbeats)-1):+.1f}%) [{tag}]"
                            )
                            break
        return wins

    # =========================================================================
    # PHASE 1A (Engine v2): Lightweight Whole-Theorem Sampling ONLY on Short Proofs (<= threshold)
    # =========================================================================
    if short_decls and (samples_refactor > 0 or samples_structural > 0):
        print(f"\n=== {stage_prefix.upper()}A (v2): Whole-Theorem Sampling on {len(short_decls)} short proofs (<={short_line_threshold}L) ===")
        prompts_ref: List[str] = []
        meta_ref: List[Tuple[str, str]] = []
        for uname in short_decls:
            rec = records[uname]
            bm = rec["best_metrics"]
            pr = make_refactor_prompt(ctx_cache[uname], ret_cache[uname], rec["best_code"], bm["proof_lines"], bm["proof_tokens"])
            prompts_ref.append(format_chat(tokenizer, pr, enable_thinking=False))
            meta_ref.append((uname, "refactor"))

        prompts_str: List[str] = []
        meta_str: List[Tuple[str, str]] = []
        for uname in short_decls:
            rec = records[uname]
            bm = rec["best_metrics"]
            pr = make_structural_prompt(ctx_cache[uname], ret_cache[uname], rec["best_code"], bm["proof_lines"], bm["proof_tokens"])
            prompts_str.append(format_chat(tokenizer, pr, enable_thinking=False))
            meta_str.append((uname, "structural"))

        t_g = time.perf_counter()
        outs_ref = llm.generate(prompts_ref, SamplingParams(n=samples_refactor, temperature=0.70, top_p=0.95, max_tokens=768)) if samples_refactor > 0 else []
        outs_str = llm.generate(prompts_str, SamplingParams(n=samples_structural, temperature=0.80, top_p=0.95, max_tokens=768)) if samples_structural > 0 else []
        dt_g = time.perf_counter() - t_g
        toks_g = sum(len(o.token_ids) for req in (list(outs_ref) + list(outs_str)) for o in req.outputs)
        gpu_gen_tokens_total += toks_g
        gpu_gen_sec_total += dt_g
        print(f"[{stage_prefix}A] Generated {sum(len(r.outputs) for r in (list(outs_ref)+list(outs_str)))} proofs ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

        cands_1a: List[Tuple[str, str, str]] = []
        for req, (uname, tag) in list(zip(outs_ref, meta_ref)) + list(zip(outs_str, meta_str)):
            short = short_decl_name(uname)
            for o in req.outputs:
                pb = extract_proof_body(o.text, short)
                if pb:
                    cands_1a.append((uname, pb, tag))
        evaluate_whole_candidates(cands_1a, f"{stage_prefix}_whole")
        save_checkpoint(f"{stage_prefix}_1a")

    # =========================================================================
    # PHASE 1B (Engine v2): Retrieval-Augmented InfoTree Subgoal Slicing + Greedy Reassembly (2 Passes!)
    # =========================================================================
    for sg_pass in range(1, 3):
        long_decls = [u for u in target_decls if records[u]["best_metrics"]["proof_lines"] >= 8]
        print(f"\n=== {stage_prefix.upper()}B (Pass {sg_pass}/2): Retrieval-Augmented InfoTree Subgoal Slicing on {len(long_decls)} proofs ===")
        sg_prompts: List[str] = []
        sg_meta: List[Tuple[str, Dict[str, Any], List[Tuple[str, str]]]] = []
        for uname in long_decls:
            rec = records[uname]
            blocks = extract_subblocks_for_slicing(rec)
            for blk in blocks:
                sg_lemmas = retriever.query_for_subgoal(
                    rec["header"],
                    blk["goal_before"],
                    blk["source"],
                    top_k=8,
                    exclude_names={uname, short_decl_name(uname)},
                )
                v2_tel["retriever_queries"] += 1
                if sg_lemmas:
                    v2_tel["retriever_hits"] += 1
                    v2_tel["retriever_lemmas_injected"] += len(sg_lemmas)
                v2_tel["subgoal_blocks_sliced"] += 1
                pr = make_subgoal_prompt(
                    rec["header"],
                    blk["goal_before"],
                    blk["source"],
                    blk["lines"],
                    blk["tokens"],
                    blk["kind"],
                    retrieved_lemmas=sg_lemmas,
                )
                sg_prompts.append(format_chat(tokenizer, pr, enable_thinking=False))
                sg_meta.append((uname, blk, sg_lemmas))

        if not sg_prompts:
            break
        print(f"[{stage_prefix}B P{sg_pass}] Slicing {len(sg_prompts)} sub-blocks across {len(long_decls)} proofs...")
        sp_sg = SamplingParams(n=samples_subgoal if sg_pass == 1 else max(8, samples_subgoal // 2), temperature=0.72, top_p=0.95, max_tokens=384)
        t_g = time.perf_counter()
        outs_sg = llm.generate(sg_prompts, sp_sg)
        dt_g = time.perf_counter() - t_g
        toks_g = sum(len(o.token_ids) for req in outs_sg for o in req.outputs)
        gpu_gen_tokens_total += toks_g
        gpu_gen_sec_total += dt_g
        print(f"[{stage_prefix}B P{sg_pass}] Generated {sum(len(r.outputs) for r in outs_sg)} subgoal compressions ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

        splice_items: List[Tuple[str, str, str]] = []
        splice_meta: Dict[str, Tuple[str, Dict[str, Any], str, str, int, List[Tuple[str, str]]]] = {}
        seen_splices: set[Tuple[str, int, int, str]] = set()
        for req, (uname, blk, sg_lemmas) in zip(outs_sg, sg_meta):
            rec = records[uname]
            plines = rec["best_proof"].splitlines()
            s_i, e_i = blk["start_line"], blk["end_line"]
            for o in req.outputs:
                repl = extract_subblock_replacement(o.text, blk["indent"])
                if not repl or static_anticheat_check(repl) is not None:
                    continue
                rtoks = count_lean_tokens(repl)
                if rtoks >= blk["tokens"]:
                    continue
                key = (uname, s_i, e_i, repl.strip())
                if key in seen_splices:
                    continue
                seen_splices.add(key)
                spliced_proof = "\n".join(plines[:s_i] + repl.splitlines() + plines[e_i:])
                raw_full = rec["header"] + spliced_proof
                full_code = wrap_decl_proof_lines(raw_full, max_len=max_line_len)
                v2_tel["style_gate_checked"] += 1
                if full_code != raw_full:
                    v2_tel["style_gate_wrapped"] += 1
                if check_mathlib_style(full_code, max_line_len=max_line_len) is not None:
                    v2_tel["style_gate_rejected"] += 1
                    continue
                _, wrapped_spliced = split_decl_header_proof(full_code)
                rid = f"sg{sg_pass}|{len(splice_items)}"
                splice_items.append((rid, uname, full_code))
                splice_meta[rid] = (uname, blk, repl, wrapped_spliced, blk["tokens"] - rtoks, sg_lemmas)

        if not splice_items:
            continue
        print(f"  [{stage_prefix}B P{sg_pass}] Verifying {len(splice_items)} spliced subgoal candidates across {len(pool.all_workers)} persistent workers...")
        t_v = time.perf_counter()
        vrs_sg = pool.verify_batch(splice_items, timeout=18.0)
        dt_v = time.perf_counter() - t_v
        n_ok = sum(1 for vr in vrs_sg if vr.ok)
        print(f"  [{stage_prefix}B P{sg_pass}] Verified {len(vrs_sg)} in {dt_v:.2f}s ({len(vrs_sg)/max(dt_v,1e-6):.1f} checks/s), {n_ok} kernel-valid!")

        best_per_block: Dict[Tuple[str, int, int], Tuple[int, int, Dict[str, Any], str]] = {}
        for vr in vrs_sg:
            uname, blk, repl, spliced_proof, saved, sg_lemmas = splice_meta[vr.req_id]
            if vr.ok:
                if count_retrieved_lemma_hits(repl, blk["source"], sg_lemmas) > 0:
                    v2_tel["retriever_valid_with_new_lemma"] += 1
                bkey = (uname, blk["start_line"], blk["end_line"])
                prev = best_per_block.get(bkey)
                if prev is None or saved > prev[0] or (saved == prev[0] and vr.heartbeats < prev[1]):
                    best_per_block[bkey] = (saved, vr.heartbeats, blk, repl)
            elif vr.single_cmd and vr.errors and len(vr.errors) <= 3:
                # Also feed high-savings spliced near-misses to Stage 2 feedback!
                full_c = records[uname]["header"] + spliced_proof
                near_misses[uname].append({
                    "code": full_c,
                    "proof": spliced_proof,
                    "tokens": count_lean_tokens(spliced_proof),
                    "lines": count_non_comment_lines(spliced_proof),
                    "errors": vr.errors,
                    "warnings": vr.warnings,
                    "tag": f"sg_p{sg_pass}_splice",
                })

        wins_by_decl: Dict[str, List[Tuple[int, Dict[str, Any], str]]] = {}
        for (uname, _si, _ei), (saved, _hb, blk, repl) in best_per_block.items():
            wins_by_decl.setdefault(uname, []).append((saved, blk, repl))

        reasm_wins = 0
        for uname, wlist in wins_by_decl.items():
            rec = records[uname]
            base_m = ProofMetrics(**rec["baseline_metrics"])
            wlist.sort(key=lambda x: -x[0])
            chosen: List[Tuple[Dict[str, Any], str]] = []
            occupied: List[Tuple[int, int]] = []
            for saved, blk, repl in wlist:
                s_i, e_i = blk["start_line"], blk["end_line"]
                if any(not (e_i <= os_i or s_i >= oe_i) for os_i, oe_i in occupied):
                    continue
                occupied.append((s_i, e_i))
                chosen.append((blk, repl))
            chosen.sort(key=lambda x: -x[0]["start_line"])
            cur_lines_arr = rec["best_proof"].splitlines()
            applied_count = 0
            for blk, repl in chosen:
                s_i, e_i = blk["start_line"], blk["end_line"]
                trial_arr = cur_lines_arr[:s_i] + repl.splitlines() + cur_lines_arr[e_i:]
                trial_proof = "\n".join(trial_arr)
                trial_code = rec["header"] + trial_proof
                vr = pool.verify_one(uname, trial_code, req_id="reasm", timeout=18.0)
                if vr.ok:
                    cm = compute_metrics(trial_code, vr.heartbeats, vr.elapsed_ms)
                    best_m = ProofMetrics(**rec["best_metrics"])
                    ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                    if ok_g:
                        cur_lines_arr = trial_arr
                        applied_count += 1
            if applied_count > 0:
                final_code = wrap_decl_proof_lines(rec["header"] + "\n".join(cur_lines_arr), max_len=max_line_len)
                _, final_proof = split_decl_header_proof(final_code)
                if check_mathlib_style(final_code, max_line_len=max_line_len) is not None:
                    continue
                vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, final_code, repeats=hb_repeats)
                if vr_m.ok:
                    cm2 = compute_metrics(final_code, med_hb, med_ms)
                    best_m = ProofMetrics(**rec["best_metrics"])
                    ok_g2, _ = passes_pareto_gate(cm2, best_m, base_m)
                    if ok_g2:
                        old_tok, old_ln = best_m.proof_tokens, best_m.proof_lines
                        rec["best_code"] = final_code
                        rec["best_proof"] = final_proof
                        rec["best_metrics"] = cm2.__dict__
                        rec["best_stage"] = f"{stage_prefix}_subgoal"
                        rec["best_notes"].append(f"subgoal_p{sg_pass}:{applied_count}_blocks")
                        reasm_wins += 1
                        print(
                            f"    [WIN {stage_prefix}_subgoal] {uname.split('.')[-1]} ({applied_count} blocks): "
                            f"tok {old_tok}->{cm2.proof_tokens} (base {base_m.proof_tokens}, -{100*(1-cm2.proof_tokens/base_m.proof_tokens):.1f}%), "
                            f"L {old_ln}->{cm2.proof_lines}, "
                            f"hb {base_m.heartbeats}->{cm2.heartbeats} ({100*(cm2.heartbeats/max(1,base_m.heartbeats)-1):+.1f}%)"
                        )
        save_checkpoint(f"{stage_prefix}_1b_p{sg_pass}")
        if reasm_wins == 0:
            break

    # =========================================================================
    # PHASE 2 (Engine v2): Whole-Proof Feedback ONLY on Short Proofs (long proofs use Stage 2 subgoal feedback)
    # =========================================================================
    for rnd in range(1, feedback_rounds + 1):
        print(f"\n=== STAGE 2 (Round {rnd}/{feedback_rounds}): Short-Proof Compiler-Error Feedback ({len(short_decls)} short decls) ===")
        fb_prompts: List[str] = []
        fb_meta: List[Tuple[str, str]] = []
        for uname in short_decls:
            rec = records[uname]
            best_tok = rec["best_metrics"]["proof_tokens"]
            elig = [nm for nm in near_misses[uname] if nm["tokens"] < best_tok]
            # Prefer fewest errors first, then highest token reduction
            elig.sort(key=lambda x: (len(x["errors"]), x["tokens"]))
            picked = []
            seen_p = set()
            for nm in elig:
                k = nm["proof"].strip()
                if k not in seen_p:
                    seen_p.add(k)
                    picked.append(nm)
                if len(picked) >= 3:
                    break
            for p_idx, nm in enumerate(picked):
                pr = make_feedback_prompt(
                    ctx_cache[uname],
                    nm["code"],
                    nm["errors"],
                    nm["warnings"],
                    target_max_tokens=best_tok,
                )
                fb_prompts.append(format_chat(tokenizer, pr, enable_thinking=False))
                fb_meta.append((uname, f"fb_r{rnd}_nm{p_idx}"))

            # On final round, also run a second-order golf pass on proofs that improved in Stage 1B!
            if rnd == feedback_rounds and rec["best_metrics"]["proof_lines"] >= 8:
                bm = rec["best_metrics"]
                pr2 = make_refactor_prompt(ctx_cache[uname], ret_cache[uname], rec["best_code"], bm["proof_lines"], bm["proof_tokens"])
                fb_prompts.append(format_chat(tokenizer, pr2, enable_thinking=False))
                fb_meta.append((uname, f"second_order_r{rnd}"))

        if not fb_prompts:
            break
        t_g = time.perf_counter()
        outs_fb = llm.generate(fb_prompts, SamplingParams(n=samples_feedback, temperature=0.68, top_p=0.95, max_tokens=768))
        dt_g = time.perf_counter() - t_g
        toks_g = sum(len(o.token_ids) for req in outs_fb for o in req.outputs)
        gpu_gen_tokens_total += toks_g
        gpu_gen_sec_total += dt_g
        print(f"[Stage 2 R{rnd}] Generated {sum(len(r.outputs) for r in outs_fb)} repaired proofs ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

        cands_fb: List[Tuple[str, str, str]] = []
        for req, (uname, tag) in zip(outs_fb, fb_meta):
            short = short_decl_name(uname)
            for o in req.outputs:
                pb = extract_proof_body(o.text, short)
                if pb:
                    cands_fb.append((uname, pb, tag))
        evaluate_whole_candidates(cands_fb, f"stage2_fb_r{rnd}")
        save_checkpoint(f"{stage_prefix}_fb_r{rnd}")

    # =========================================================================
    # Post-Neural Deterministic Polish + Final Median-of-3 Heartbeat Pareto Lock
    # =========================================================================
    print("\n=== Post-Neural Deterministic Polish & Final Median-of-3 Heartbeat Lock ===")
    for uname in ordered_decls:
        rec = records[uname]
        if rec["best_stage"] == "baseline":
            rec["final_axioms"] = rec["baseline_axioms"]
            continue
        base_m = ProofMetrics(**rec["baseline_metrics"])
        if rec["best_stage"] != "stage0":
            quick_deterministic_polish(pool, uname, rec, base_m)
        vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, rec["best_code"], repeats=hb_repeats)
        cm_final = compute_metrics(rec["best_code"], med_hb, med_ms)
        ok_g, reason = passes_pareto_gate(cm_final, base_m, base_m)
        if vr_m.ok and ok_g:
            rec["best_metrics"] = cm_final.__dict__
            rec["final_axioms"] = vr_m.axioms
        else:
            print(f"  [REVERT] {uname.split('.')[-1]} failed final median-3 gate ({reason}); reverting.")
            rec["best_code"] = rec["baseline_code"]
            rec["best_proof"] = rec["baseline_proof"]
            rec["best_metrics"] = rec["baseline_metrics"]
            rec["best_stage"] = "baseline"
            rec["best_notes"] = []
            rec["final_axioms"] = rec["baseline_axioms"]

    tot_base_lines = sum(records[u]["baseline_metrics"]["proof_lines"] for u in ordered_decls)
    tot_base_toks = sum(records[u]["baseline_metrics"]["proof_tokens"] for u in ordered_decls)
    tot_final_lines = sum(records[u]["best_metrics"]["proof_lines"] for u in ordered_decls)
    tot_final_toks = sum(records[u]["best_metrics"]["proof_tokens"] for u in ordered_decls)

    stage_counts: Dict[str, int] = {}
    stage_tok_saved: Dict[str, int] = {}
    for u in ordered_decls:
        st = records[u]["best_stage"]
        stage_counts[st] = stage_counts.get(st, 0) + 1
        saved = records[u]["baseline_metrics"]["proof_tokens"] - records[u]["best_metrics"]["proof_tokens"]
        stage_tok_saved[st] = stage_tok_saved.get(st, 0) + saved

    pstats = pool.stats()
    pool.close()
    total_elapsed = time.perf_counter() - t_all

    # Accumulate GPU telemetry if chaining passes
    cum_gpu_toks = gpu_gen_tokens_total + int(prev_summary.get("gpu_gen_tokens_total", 0))
    cum_gpu_sec = gpu_gen_sec_total + float(prev_summary.get("gpu_gen_sec_total", 0.0))
    pass_toks_saved = start_tokens_total - tot_final_toks
    pass_lines_saved = start_lines_total - tot_final_lines
    v2_tel["tokens_saved_this_pass"] = pass_toks_saved
    v2_tel["lines_saved_this_pass"] = pass_lines_saved
    v2_tel["valid_tokens_saved_per_hour"] = round(pass_toks_saved * 3600.0 / max(total_elapsed, 1e-6), 1)
    v2_tel["valid_lines_saved_per_hour"] = round(pass_lines_saved * 3600.0 / max(total_elapsed, 1e-6), 1)
    v2_tel["retriever_hit_rate_pct"] = round(
        100.0 * v2_tel["retriever_hits"] / max(1, v2_tel["retriever_queries"]), 2
    )
    v2_tel["style_gate_reject_rate_pct"] = round(
        100.0 * v2_tel["style_gate_rejected"] / max(1, v2_tel["style_gate_checked"]), 2
    )

    summary = {
        "engine_version": "v2",
        "model": model_id if not prev_summary.get("model") else f"{prev_summary['model']} + {model_id}",
        "quantization": used_quant,
        "pass_elapsed_sec": round(total_elapsed, 2),
        "llm_load_sec": round(llm_load_sec, 2),
        "gpu_gen_tokens_total": cum_gpu_toks,
        "gpu_gen_sec_total": round(cum_gpu_sec, 2),
        "gpu_decode_tok_per_sec": round(cum_gpu_toks / max(cum_gpu_sec, 1e-6), 1),
        "total_declarations": len(ordered_decls),
        "compressed_count": sum(1 for u in ordered_decls if records[u]["best_stage"] != "baseline"),
        "baseline_proof_lines": tot_base_lines,
        "final_proof_lines": tot_final_lines,
        "line_reduction_pct": round(100.0 * (1.0 - tot_final_lines / max(1, tot_base_lines)), 2),
        "baseline_proof_tokens": tot_base_toks,
        "final_proof_tokens": tot_final_toks,
        "token_reduction_pct": round(100.0 * (1.0 - tot_final_toks / max(1, tot_base_toks)), 2),
        "stage_win_counts": stage_counts,
        "stage_tokens_saved": stage_tok_saved,
        "v2_telemetry": v2_tel,
        "pool_stats": pstats,
    }
    print("\n=== STAGE 1–2 FINAL SUMMARY ===")
    print(json.dumps(summary, indent=2))

    out_json = os.path.join(out_dir, out_name)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(
            {
                "summary": summary,
                "ordered_decls": ordered_decls,
                "records": records,
            },
            f,
            indent=2,
            ensure_ascii=False,
        )
    return summary


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--worker-bin", required=True)
    ap.add_argument("--input-json", "--stage0-json", dest="input_json", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--out-name", default="final_compressed.json")
    ap.add_argument("--model", default="Qwen/Qwen2.5-Coder-14B-Instruct-AWQ")
    ap.add_argument("--quantization", default="awq_marlin")
    ap.add_argument("--workers-per-file", type=int, default=4)
    ap.add_argument("--samples-refactor", type=int, default=16)
    ap.add_argument("--samples-structural", type=int, default=8)
    ap.add_argument("--samples-subgoal", type=int, default=16)
    ap.add_argument("--feedback-rounds", type=int, default=3)
    ap.add_argument("--samples-feedback", type=int, default=8)
    ap.add_argument("--min-target-lines", type=int, default=1)
    ap.add_argument("--hb-repeats", type=int, default=3)
    ap.add_argument("--gpu-mem-util", type=float, default=0.88)
    ap.add_argument("--max-model-len", type=int, default=6144)
    ap.add_argument("--stage-prefix", default="stage1")
    ap.add_argument("--short-line-threshold", type=int, default=20,
                    help="Engine v2 router: proofs > threshold skip whole-proof sampling -> Stage 2 subgoal-only")
    ap.add_argument("--max-line-len", type=int, default=100,
                    help="Built-in Mathlib linter.style.longLine limit enforced before acceptance")
    args = ap.parse_args()
    run_gpu_compression(
        paper_dir=args.paper_dir,
        worker_bin=args.worker_bin,
        input_json=args.input_json,
        out_dir=args.out_dir,
        out_name=args.out_name,
        model_id=args.model,
        quantization=args.quantization,
        workers_per_file=args.workers_per_file,
        samples_refactor=args.samples_refactor,
        samples_structural=args.samples_structural,
        samples_subgoal=args.samples_subgoal,
        feedback_rounds=args.feedback_rounds,
        samples_feedback=args.samples_feedback,
        min_target_lines=args.min_target_lines,
        hb_repeats=args.hb_repeats,
        gpu_mem_util=args.gpu_mem_util,
        max_model_len=args.max_model_len,
        stage_prefix=args.stage_prefix,
        short_line_threshold=args.short_line_threshold,
        max_line_len=args.max_line_len,
    )


if __name__ == "__main__":
    main()
