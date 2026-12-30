"""Stage 0: Zero-GPU baseline profiling, InfoTree subgoal extraction, and deterministic compression."""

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
    split_decl_header_proof,
    static_anticheat_check,
)
from stage3_style_wrap import wrap_decl_proof_lines
from worker_pool import MultiFileVerifierPool

FILE_SPECS_DEFAULT = [
    ("Papers/arxiv_2610_35990/Vandermonde.lean", "Papers.arxiv_2610_35990.Vandermonde"),
    ("Papers/arxiv_2610_35990/Zolotarev.lean", "Papers.arxiv_2610_35990.Zolotarev"),
    ("Papers/arxiv_2610_35990/QuadraticReciprocity.lean", "Papers.arxiv_2610_35990.QuadraticReciprocity"),
]

WHOLE_PROOF_TACTICS = [
    " rfl",
    " by rfl",
    " by simp",
    " by simp_all",
    " by omega",
    " by ring",
    " by linarith",
    " by nlinarith",
    " by positivity",
    " by norm_num",
    " by grind",
    " by aesop",
    " by simpa",
    " by field_simp",
    " by ring_nf",
    " by ext; simp",
    " by ext <;> simp",
    " by ext i j; simp",
    " by tauto",
    " by trivial",
    " by decide",
]

SUBBLOCK_TACTICS = [
    "by omega",
    "by ring",
    "by linarith",
    "by nlinarith",
    "by simp",
    "by simp_all",
    "by grind",
    "by norm_num",
    "by aesop",
    "by positivity",
    "by simpa",
    "by ring_nf",
    "by rfl",
    "by assumption",
    "by simp [*]",
    "by grind [Fin.ext_iff]",
    "by exact_mod_cast rfl",
    "by push_cast; ring",
    "by ext; simp",
    "by ext <;> omega",
]


def _indent_of(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def find_subblocks(proof_lines: List[str]) -> List[Tuple[int, int, str, str]]:
    """
    Find multi-line `have ... := by` / `suffices ... by` blocks inside a tactic proof.
    Returns list of `(start_idx, end_idx_exclusive, header_prefix_before_by, indent_str)`.
    """
    blocks: List[Tuple[int, int, str, str]] = []
    n = len(proof_lines)
    i = 0
    while i < n:
        line = proof_lines[i]
        stripped = line.strip()
        if not stripped or stripped.startswith("--"):
            i += 1
            continue
        if re.match(r"^(?:have|suffices)\b", stripped):
            base_indent = _indent_of(line)
            # Find where `:= by` or `by` ends (may span multiple lines for the type)
            j = i
            found_by = False
            while j < n:
                if re.search(r"(?::=\s*by|\bby)\s*$", proof_lines[j]):
                    found_by = True
                    break
                if j > i and _indent_of(proof_lines[j]) <= base_indent and proof_lines[j].strip():
                    break
                j += 1
            if found_by:
                # Find extent of body indented strictly more than base_indent
                k = j + 1
                while k < n:
                    if not proof_lines[k].strip():
                        k += 1
                        continue
                    if _indent_of(proof_lines[k]) > base_indent:
                        k += 1
                    else:
                        break
                # Trim trailing blank lines
                while k > j + 1 and not proof_lines[k - 1].strip():
                    k -= 1
                body_len = k - (j + 1)
                if body_len >= 1:
                    # Header up to and including `:= ` (or before `by`)
                    prefix_lines = proof_lines[i : j + 1]
                    last_no_by = re.sub(r"\bby\s*$", "", prefix_lines[-1])
                    prefix_lines[-1] = last_no_by
                    header_prefix = "\n".join(prefix_lines)
                    blocks.append((i, k, header_prefix, " " * base_indent))
        i += 1
    # Sort innermost (smallest span) first so inner collapses happen cleanly before outer
    blocks.sort(key=lambda b: (b[1] - b[0], -b[0]))
    return blocks


def find_deletable_spans(proof_lines: List[str]) -> List[Tuple[int, int, str]]:
    """
    Find candidate `have` / `let` blocks and single tactic steps for delta-debugging deletion.
    Returns `(start_idx, end_idx_exclusive, label)` ordered bottom-up.
    """
    spans: List[Tuple[int, int, str]] = []
    n = len(proof_lines)
    for i in range(n):
        line = proof_lines[i]
        stripped = line.strip()
        if not stripped or stripped.startswith("--") or stripped == "by":
            continue
        base_indent = _indent_of(line)
        if re.match(r"^(?:have|let|set)\b", stripped):
            k = i + 1
            while k < n:
                if not proof_lines[k].strip():
                    k += 1
                    continue
                if _indent_of(proof_lines[k]) > base_indent:
                    k += 1
                else:
                    break
            while k > i + 1 and not proof_lines[k - 1].strip():
                k -= 1
            spans.append((i, k, f"del_block:{stripped[:32]}"))
        elif re.match(r"^(?:dsimp|push_cast|simp only|congr|subst|norm_num|clear|rename_i)\b", stripped):
            # Single-line tactic step (ensure next line is not more indented)
            if i + 1 >= n or not proof_lines[i + 1].strip() or _indent_of(proof_lines[i + 1]) <= base_indent:
                spans.append((i, i + 1, f"del_step:{stripped[:32]}"))
    spans.reverse()
    return spans


def generate_rw_merges(proof_lines: List[str]) -> List[Tuple[str, str]]:
    """Merge adjacent `rw [...]` lines at identical indentation (no `at` clause)."""
    cands: List[Tuple[str, str]] = []
    n = len(proof_lines)
    for i in range(n - 1):
        m1 = re.match(r"^(\s*)rw\s+\[([^\]]+)\]\s*$", proof_lines[i])
        m2 = re.match(r"^(\s*)rw\s+\[([^\]]+)\]\s*$", proof_lines[i + 1])
        if m1 and m2 and m1.group(1) == m2.group(1):
            merged = f"{m1.group(1)}rw [{m1.group(2)}, {m2.group(2)}]"
            new_lines = proof_lines[:i] + [merged] + proof_lines[i + 2 :]
            cands.append((f"rw_merge@{i}", "\n".join(new_lines)))
    return cands


def generate_calc_collapses(proof_lines: List[str]) -> List[Tuple[str, str]]:
    """Try collapsing `calc` blocks into direct automation tactics."""
    cands: List[Tuple[str, str]] = []
    n = len(proof_lines)
    for i, line in enumerate(proof_lines):
        if re.match(r"^\s*calc\s*$", line):
            base_indent = _indent_of(line)
            k = i + 1
            while k < n:
                if not proof_lines[k].strip() or _indent_of(proof_lines[k]) > base_indent:
                    k += 1
                else:
                    break
            indent = " " * base_indent
            for tac in ["ring", "grind", "simp_all", "omega", "linarith", "nlinarith", "simp [*]"]:
                new_lines = proof_lines[:i] + [f"{indent}{tac}"] + proof_lines[k:]
                cands.append((f"calc->{tac}", "\n".join(new_lines)))
    return cands


def generate_inline_single_have(proof_lines: List[str]) -> List[Tuple[str, str]]:
    """
    Inline simple 1-line `have h : ... := expr` followed immediately by `exact h` or `rw [h]`.
    """
    cands: List[Tuple[str, str]] = []
    n = len(proof_lines)
    for i in range(n - 1):
        m = re.match(r"^(\s*)have\s+(\w+)\s*(?::[^:=]+)?\s*:=\s*(.+)$", proof_lines[i])
        if not m:
            continue
        indent, hname, expr = m.group(1), m.group(2), m.group(3).strip()
        if expr.startswith("by"):
            continue
        nxt = proof_lines[i + 1]
        if re.match(rf"^{re.escape(indent)}exact\s+{re.escape(hname)}\s*$", nxt):
            new_lines = proof_lines[:i] + [f"{indent}exact {expr}"] + proof_lines[i + 2 :]
            cands.append((f"inline_exact:{hname}", "\n".join(new_lines)))
        elif re.match(rf"^{re.escape(indent)}rw\s+\[{re.escape(hname)}\]\s*$", nxt):
            # Only if hname isn't mentioned later in the proof
            rest_text = "\n".join(proof_lines[i + 2 :])
            if not re.search(rf"\b{re.escape(hname)}\b", rest_text):
                new_lines = proof_lines[:i] + [f"{indent}rw [{expr}]"] + proof_lines[i + 2 :]
                cands.append((f"inline_rw:{hname}", "\n".join(new_lines)))
    return cands


def run_stage0(
    paper_dir: str,
    worker_bin: str,
    out_dir: str,
    workers_per_file: int = 3,
    hb_repeats: int = 3,
    decl_cap_sec: float = 25.0,
    max_line_len: int = 100,
) -> Dict[str, Any]:
    os.makedirs(out_dir, exist_ok=True)
    t_start = time.perf_counter()

    discovered_files = discover_paper_files(paper_dir)
    file_specs = [(fp, mod, workers_per_file) for fp, mod in discovered_files]
    print(f"[Stage 0] Starting persistent Lean 4.36.0 worker pool ({workers_per_file} workers x {len(file_specs)} files = {workers_per_file * len(file_specs)} workers)...")
    pool = MultiFileVerifierPool(paper_dir, worker_bin, file_specs, extract_subgoals_first=True)
    print(f"[Stage 0] Pool ready in {pool.startup_sec:.2f}s with {len(pool.declarations)} declarations.")

    # Export imported Mathlib lemmas once from the final topologically sorted module
    lemmas_path = os.path.join(out_dir, "mathlib_lemmas.jsonl")
    n_lemmas = pool.export_lemmas(discovered_files[-1][0], lemmas_path)
    print(f"[Stage 0] Exported {n_lemmas} Mathlib/Paper lemma signatures to {lemmas_path}")

    # Load exact raw source bytes for each file
    file_bytes: Dict[str, bytes] = {}
    for fp, _ in discovered_files:
        with open(os.path.join(paper_dir, fp), "rb") as f:
            file_bytes[fp] = f.read()

    # Step 1: Establish exact baseline metrics (parallel median-of-3 heartbeats on persistent workers!)
    records: Dict[str, Dict[str, Any]] = {}
    ordered_decls: List[str] = []
    raw_by_key: Dict[str, Tuple[str, str, Dict[str, Any], str]] = {}
    for fp, mod in discovered_files:
        for d in pool.file_startup[fp]["declarations"]:
            dkey = d.get("decl_key", d["user_name"])
            ordered_decls.append(dkey)
            raw_src = file_bytes[fp][d["start_byte"] : d["end_byte"]].decode("utf-8")
            raw_by_key[dkey] = (fp, mod, d, raw_src)

    print(f"[Stage 0] Measuring baseline median-of-{hb_repeats} heartbeats across {len(ordered_decls)} declarations in parallel...")
    t_base = time.perf_counter()
    base_meds = pool.measure_median_batch(
        [(dkey, raw_by_key[dkey][3]) for dkey in ordered_decls],
        repeats=hb_repeats,
        timeout=35.0,
    )
    print(f"[Stage 0] Baseline profiling completed in {time.perf_counter() - t_base:.2f}s.")

    for dkey in ordered_decls:
        fp, mod, d, raw_src = raw_by_key[dkey]
        header, proof = split_decl_header_proof(raw_src)
        vr, med_hb, med_ms = base_meds[dkey]
        if not vr.ok:
            raise RuntimeError(f"Baseline verification failed on {dkey}: {vr.errors} {vr.warnings}")
        base_m = compute_metrics(raw_src, heartbeats=med_hb, elapsed_ms=med_ms)
        # Enrich InfoTree subgoals with exact source text
        enriched_sgs = []
        for sg in d.get("subgoals", []):
            sg_src = file_bytes[fp][sg["start_byte"] : sg["end_byte"]].decode("utf-8", errors="replace")
            if count_non_comment_lines(sg_src) >= 3:
                enriched_sgs.append({
                    "start_byte": sg["start_byte"],
                    "end_byte": sg["end_byte"],
                    "rel_start": sg["start_byte"] - d["start_byte"],
                    "rel_end": sg["end_byte"] - d["start_byte"],
                    "kind": sg["kind"],
                    "source": sg_src,
                    "lines": count_non_comment_lines(sg_src),
                    "tokens": count_lean_tokens(sg_src),
                    "goal_before": sg.get("goal_before", ""),
                    "goal_after": sg.get("goal_after", ""),
                })
        records[dkey] = {
            "decl_key": dkey,
            "user_name": d["user_name"],
            "full_name": d["full_name"],
            "file_path": fp,
            "module_name": mod,
            "is_private": d["is_private"],
            "start_byte": d["start_byte"],
            "end_byte": d["end_byte"],
            "header": header,
            "baseline_code": raw_src,
            "baseline_proof": proof,
            "baseline_axioms": vr.axioms,
            "baseline_metrics": base_m.__dict__,
            "best_code": raw_src,
            "best_proof": proof,
            "best_metrics": base_m.__dict__,
            "best_stage": "baseline",
            "best_notes": [],
            "subgoals": enriched_sgs,
        }

    # Save baseline snapshot
    baseline_path = os.path.join(out_dir, "stage0_baseline.json")
    with open(baseline_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "ordered_decls": ordered_decls,
                "records": records,
                "pool_stats_after_baseline": pool.stats(),
            },
            f,
            indent=2,
            ensure_ascii=False,
        )

    tot_base_lines = sum(records[u]["baseline_metrics"]["proof_lines"] for u in ordered_decls)
    tot_base_toks = sum(records[u]["baseline_metrics"]["proof_tokens"] for u in ordered_decls)
    print(f"[Stage 0] Baseline measured for {len(ordered_decls)} declarations: {tot_base_lines} proof lines, {tot_base_toks} proof tokens.")

    # Step 2: Pass 0a — Batched whole-proof standard automation sweep across all non-trivial proofs
    batch_items: List[Tuple[str, str, str]] = []
    batch_meta: Dict[str, Tuple[str, str, str]] = {}  # req_id -> (uname, code, label)
    for uname in ordered_decls:
        rec = records[uname]
        if rec["baseline_metrics"]["proof_tokens"] <= 2:
            continue
        header = rec["header"]
        for idx, tac in enumerate(WHOLE_PROOF_TACTICS):
            cand_code = wrap_decl_proof_lines(header + tac, max_len=max_line_len)
            _, cand_proof = split_decl_header_proof(cand_code)
            if static_anticheat_check(cand_proof) is not None:
                continue
            if check_mathlib_style(cand_code, max_line_len=max_line_len) is not None:
                continue
            rid = f"p0a|{uname}|{idx}"
            batch_items.append((rid, uname, cand_code))
            batch_meta[rid] = (uname, cand_code, f"whole:{tac.strip()}")

    print(f"[Stage 0a] Testing {len(batch_items)} whole-proof automation candidates in parallel...")
    res_0a = pool.verify_batch(batch_items, timeout=15.0)
    # Group passing candidates by theorem and pick best Pareto-valid
    by_decl: Dict[str, List[Tuple[ProofMetrics, str, str]]] = {}
    for vr in res_0a:
        if not vr.ok:
            continue
        uname, cand_code, label = batch_meta[vr.req_id]
        cm = compute_metrics(cand_code, heartbeats=vr.heartbeats, elapsed_ms=vr.elapsed_ms)
        by_decl.setdefault(uname, []).append((cm, cand_code, label))

    p0a_wins = 0
    for uname, cands in by_decl.items():
        rec = records[uname]
        base_m = ProofMetrics(**rec["baseline_metrics"])
        best_m = ProofMetrics(**rec["best_metrics"])
        cands.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
        for cm, cand_code, label in cands:
            ok_gate, _ = passes_pareto_gate(cm, best_m, base_m)
            if ok_gate:
                vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, cand_code, repeats=hb_repeats)
                if vr_m.ok:
                    cm2 = compute_metrics(cand_code, heartbeats=med_hb, elapsed_ms=med_ms)
                    ok_gate2, _ = passes_pareto_gate(cm2, best_m, base_m)
                    if ok_gate2:
                        rec["best_code"] = cand_code
                        rec["best_proof"] = split_decl_header_proof(cand_code)[1]
                        rec["best_metrics"] = cm2.__dict__
                        rec["best_stage"] = "stage0"
                        rec["best_notes"].append(label)
                        p0a_wins += 1
                        print(f"  [0a WIN] {uname.split('.')[-1]}: {base_m.proof_tokens} -> {cm2.proof_tokens} tok, {base_m.proof_lines} -> {cm2.proof_lines} L, hb {base_m.heartbeats} -> {cm2.heartbeats} ({label})")
                        break

    # Step 3: Pass 0b/0c/0d — Iterative local block automation, dead-code pruning, rw/calc/inline fusion
    # Run per-file concurrently (all 3 files active in parallel!) with per-theorem time cap to avoid stalls.
    print(f"[Stage 0b-d] Running local block collapse, dead-have/step pruning, and rw/calc fusion ({len(discovered_files)} files in parallel, cap={decl_cap_sec:.0f}s/decl)...")
    from concurrent.futures import ThreadPoolExecutor

    def _optimize_file_decls(file_decls: List[str]) -> None:
        for uname in file_decls:
            rec = records[uname]
            base_m = ProofMetrics(**rec["baseline_metrics"])
            if ProofMetrics(**rec["best_metrics"]).proof_lines <= 2:
                continue
            t_decl0 = time.perf_counter()
            req_timeout = max(12.0, min(25.0, (base_m.elapsed_ms / 1000.0) * 2.5 + 6.0))
            fast_tacs = SUBBLOCK_TACTICS if base_m.heartbeats < 15_000_000 else [
                "by omega", "by ring", "by linarith", "by simp", "by simp_all",
                "by norm_num", "by simpa", "by rfl", "by assumption", "by push_cast; ring",
            ]

            for sweep in range(10):
                if time.perf_counter() - t_decl0 > decl_cap_sec:
                    break
                changed = False
                best_m = ProofMetrics(**rec["best_metrics"])
                header = rec["header"]
                cur_proof = rec["best_proof"]
                plines = cur_proof.splitlines()

                # 0b: Collapse multi-line `have`/`suffices` blocks
                blocks = find_subblocks(plines)
                for b_idx, (s_i, e_i, h_prefix, _ind) in enumerate(blocks):
                    if time.perf_counter() - t_decl0 > decl_cap_sec:
                        break
                    if e_i > len(plines):
                        continue
                    sub_items = []
                    sub_meta = {}
                    for t_idx, tac in enumerate(fast_tacs):
                        new_proof = "\n".join(plines[:s_i] + [f"{h_prefix}{tac}"] + plines[e_i:])
                        cand_code = wrap_decl_proof_lines(header + new_proof, max_len=max_line_len)
                        _, wrapped_proof = split_decl_header_proof(cand_code)
                        if count_lean_tokens(wrapped_proof) >= best_m.proof_tokens:
                            continue
                        if check_mathlib_style(cand_code, max_line_len=max_line_len) is not None:
                            continue
                        rid = f"p0b|{b_idx}|{t_idx}"
                        sub_items.append((rid, uname, cand_code))
                        sub_meta[rid] = (cand_code, wrapped_proof, f"subblock->{tac}")
                    if not sub_items:
                        continue
                    vrs = pool.verify_batch(sub_items, timeout=req_timeout)
                    passing = []
                    for vr in vrs:
                        if vr.ok:
                            cand_code, new_proof, lbl = sub_meta[vr.req_id]
                            cm = compute_metrics(cand_code, vr.heartbeats, vr.elapsed_ms)
                            ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                            if ok_g:
                                passing.append((cm, cand_code, new_proof, lbl))
                    if passing:
                        passing.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
                        cm, cand_code, new_proof, lbl = passing[0]
                        rec["best_code"] = cand_code
                        rec["best_proof"] = new_proof
                        rec["best_metrics"] = cm.__dict__
                        rec["best_stage"] = "stage0"
                        rec["best_notes"].append(lbl)
                        best_m = cm
                        plines = new_proof.splitlines()
                        changed = True
                        break

                if changed:
                    continue
                if time.perf_counter() - t_decl0 > decl_cap_sec:
                    break

                # 0c: Dead have/let/step pruning (delta debugging, bounded for huge proofs)
                spans = find_deletable_spans(plines)[:24]
                if spans:
                    del_items = []
                    del_meta = {}
                    for sp_idx, (s_i, e_i, lbl) in enumerate(spans):
                        new_proof = "\n".join(plines[:s_i] + plines[e_i:])
                        cand_code = header + new_proof
                        rid = f"p0c|{sp_idx}"
                        del_items.append((rid, uname, cand_code))
                        del_meta[rid] = (cand_code, new_proof, lbl)
                    vrs = pool.verify_batch(del_items, timeout=req_timeout)
                    passing = []
                    for vr in vrs:
                        if vr.ok:
                            cand_code, new_proof, lbl = del_meta[vr.req_id]
                            cm = compute_metrics(cand_code, vr.heartbeats, vr.elapsed_ms)
                            ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                            if ok_g:
                                passing.append((cm, cand_code, new_proof, lbl))
                    if passing:
                        passing.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
                        cm, cand_code, new_proof, lbl = passing[0]
                        rec["best_code"] = cand_code
                        rec["best_proof"] = new_proof
                        rec["best_metrics"] = cm.__dict__
                        rec["best_stage"] = "stage0"
                        rec["best_notes"].append(lbl)
                        changed = True
                        continue

                if time.perf_counter() - t_decl0 > decl_cap_sec:
                    break

                # 0d: rw merges, calc collapses, single-use have inlining
                fusions = (
                    generate_calc_collapses(plines)
                    + generate_inline_single_have(plines)
                    + generate_rw_merges(plines)
                )[:20]
                if fusions:
                    f_items = []
                    f_meta = {}
                    for f_idx, (lbl, new_proof) in enumerate(fusions):
                        cand_code = wrap_decl_proof_lines(header + new_proof, max_len=max_line_len)
                        _, wrapped_proof = split_decl_header_proof(cand_code)
                        if check_mathlib_style(cand_code, max_line_len=max_line_len) is not None:
                            continue
                        rid = f"p0d|{f_idx}"
                        f_items.append((rid, uname, cand_code))
                        f_meta[rid] = (cand_code, wrapped_proof, lbl)
                    if not f_items:
                        break
                    vrs = pool.verify_batch(f_items, timeout=req_timeout)
                    passing = []
                    for vr in vrs:
                        if vr.ok:
                            cand_code, new_proof, lbl = f_meta[vr.req_id]
                            cm = compute_metrics(cand_code, vr.heartbeats, vr.elapsed_ms)
                            ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                            if ok_g:
                                passing.append((cm, cand_code, new_proof, lbl))
                    if passing:
                        passing.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
                        cm, cand_code, new_proof, lbl = passing[0]
                        rec["best_code"] = cand_code
                        rec["best_proof"] = new_proof
                        rec["best_metrics"] = cm.__dict__
                        rec["best_stage"] = "stage0"
                        rec["best_notes"].append(lbl)
                        changed = True
                        continue

                if not changed:
                    break

            # Final median-of-3 heartbeat gate check on Stage 0 winner for this declaration
            if rec["best_stage"] == "stage0":
                wrapped_final = wrap_decl_proof_lines(rec["best_code"], max_len=max_line_len)
                if check_mathlib_style(wrapped_final, max_line_len=max_line_len) is None:
                    rec["best_code"] = wrapped_final
                    rec["best_proof"] = split_decl_header_proof(wrapped_final)[1]
                vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, rec["best_code"], repeats=hb_repeats, timeout=req_timeout)
                cm_final = compute_metrics(rec["best_code"], med_hb, med_ms)
                ok_final, reason = passes_pareto_gate(cm_final, base_m, base_m)
                if vr_m.ok and ok_final:
                    rec["best_metrics"] = cm_final.__dict__
                    print(
                        f"  [Stage0 FINAL] {uname.split('.')[-1]}: "
                        f"lines {base_m.proof_lines}->{cm_final.proof_lines}, "
                        f"tok {base_m.proof_tokens}->{cm_final.proof_tokens} "
                        f"({100*(1 - cm_final.proof_tokens/max(1, base_m.proof_tokens)):.1f}%), "
                        f"hb {base_m.heartbeats}->{cm_final.heartbeats} "
                        f"({100*(cm_final.heartbeats/max(1, base_m.heartbeats) - 1):+.1f}%)"
                    )
                else:
                    print(f"  [Stage0 REVERT] {uname.split('.')[-1]} failed median-3 gate: {reason}")
                    rec["best_code"] = rec["baseline_code"]
                    rec["best_proof"] = rec["baseline_proof"]
                    rec["best_metrics"] = rec["baseline_metrics"]
                    rec["best_stage"] = "baseline"
                    rec["best_notes"] = []

    by_file_decls: Dict[str, List[str]] = {}
    for u in ordered_decls:
        by_file_decls.setdefault(records[u]["file_path"], []).append(u)
    with ThreadPoolExecutor(max_workers=len(by_file_decls)) as ex:
        futs = [ex.submit(_optimize_file_decls, ds) for ds in by_file_decls.values()]
        for fut in futs:
            fut.result()

    tot_s0_lines = sum(records[u]["best_metrics"]["proof_lines"] for u in ordered_decls)
    tot_s0_toks = sum(records[u]["best_metrics"]["proof_tokens"] for u in ordered_decls)
    s0_wins = sum(1 for u in ordered_decls if records[u]["best_stage"] == "stage0")
    elapsed = time.perf_counter() - t_start
    pstats = pool.stats()
    pool.close()

    summary = {
        "stage": "stage0",
        "elapsed_sec": round(elapsed, 2),
        "total_declarations": len(ordered_decls),
        "compressed_count": s0_wins,
        "baseline_proof_lines": tot_base_lines,
        "stage0_proof_lines": tot_s0_lines,
        "line_reduction_pct": round(100.0 * (1.0 - tot_s0_lines / max(1, tot_base_lines)), 2),
        "baseline_proof_tokens": tot_base_toks,
        "stage0_proof_tokens": tot_s0_toks,
        "token_reduction_pct": round(100.0 * (1.0 - tot_s0_toks / max(1, tot_base_toks)), 2),
        "pool_stats": pstats,
    }
    print("\n=== STAGE 0 SUMMARY ===")
    print(json.dumps(summary, indent=2))

    out_path = os.path.join(out_dir, "stage0_compressed.json")
    with open(out_path, "w", encoding="utf-8") as f:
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
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--workers-per-file", type=int, default=3)
    ap.add_argument("--hb-repeats", type=int, default=3)
    ap.add_argument("--decl-cap-sec", type=float, default=25.0)
    ap.add_argument("--max-line-len", type=int, default=100)
    args = ap.parse_args()
    run_stage0(
        paper_dir=args.paper_dir,
        worker_bin=args.worker_bin,
        out_dir=args.out_dir,
        workers_per_file=args.workers_per_file,
        hb_repeats=args.hb_repeats,
        decl_cap_sec=args.decl_cap_sec,
        max_line_len=args.max_line_len,
    )


if __name__ == "__main__":
    main()
