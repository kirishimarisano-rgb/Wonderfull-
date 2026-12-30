"""Stage 2 (Engine v2): Retrieval-augmented InfoTree subgoal slicing + multi-round localized
subgoal compiler-error feedback + dynamic short-proof routing + pre-acceptance Mathlib <=100c
style gating with persistent Lean 4.36.0 CPU verification pool."""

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
from retriever import LocalLemmaRetriever
from stage1_2_gpu_prover import (
    build_file_context,
    count_retrieved_lemma_hits,
    extract_proof_body,
    extract_subblock_replacement,
    extract_subblocks_for_slicing,
    format_chat,
    make_feedback_prompt,
    make_subgoal_prompt,
    quick_deterministic_polish,
    short_decl_name,
    try_early_stop_trim,
)
from stage3_style_wrap import wrap_decl_proof_lines
from worker_pool import MultiFileVerifierPool


def make_subgoal_feedback_prompt(
    decl_header: str,
    orig_subblock: str,
    failed_subblock: str,
    errors: List[str],
    warnings: List[str],
    retrieved_lemmas: Optional[List[Tuple[str, str]]] = None,
) -> str:
    diag = "\n".join((errors + [f"WARNING: {w}" for w in warnings])[:4])[:1200]
    lemma_part = ""
    if retrieved_lemmas:
        lemma_txt = "\n".join(f"  {sig}" for _, sig in retrieved_lemmas[:8])
        lemma_part = f"-- Relevant Lean 4.36.0 Mathlib & paper-local lemmas:\n{lemma_txt}\n\n"
    return (
        "You tried to compress a single sub-block inside a Lean 4.36.0 proof, and Lean reported a localized error.\n"
        "Fix ONLY this sub-block so it compiles with ZERO errors and ZERO warnings while remaining STRICTLY SHORTER "
        "than the original sub-block (keep any `have <name>` binding name unchanged; every line MUST stay <= 100 chars; "
        "avoid non-terminal `simp` and unused simp arguments).\n"
        "Output ONLY the fixed replacement sub-block inside a single ```lean4 ... ``` block (no explanation).\n\n"
        f"-- Enclosing theorem:\n```lean4\n{decl_header} by ...\n```\n\n"
        f"{lemma_part}"
        f"-- Original working sub-block:\n```lean4\n{orig_subblock}\n```\n\n"
        f"-- Your shorter attempt that failed:\n```lean4\n{failed_subblock}\n```\n\n"
        f"-- Exact Lean 4.36.0 error/warning:\n```\n{diag}\n```"
    )


def make_deep_golf_prompt(
    file_ctx: str,
    retrieved_lemmas: List[Tuple[str, str]],
    current_code: str,
    cur_lines: int,
    cur_tokens: int,
) -> str:
    lemma_txt = "\n".join(f"  {sig}" for _, sig in retrieved_lemmas[:10])
    return (
        "Compress this Lean 4.36.0 proof substantially (target ≥25% fewer Lean lexical tokens AND fewer lines, "
        "without increasing compilation heartbeats by more than 10%).\n"
        "Think concisely, then output ONLY the rewritten theorem/lemma inside a single ```lean4 ... ``` block.\n"
        "Hard rules:\n"
        "- Exact same declaration signature before `:=`\n"
        "- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO warnings (`warningAsError = true`, `linter.flexible`)\n"
        "- Use real Lean 4.36.0 / Mathlib lemmas (e.g., `grind`, `omega`, `ring`, `simpa`, `linear_combination`, `Finset.prod_congr`, `rwa`, direct `exact`, or existing Mathlib theorems in scope)\n"
        "- Merge intermediate `have` blocks and collapse verbose `calc`/`cases`/`split_ifs` chains.\n\n"
        f"{file_ctx}\n\n"
        f"-- Relevant Mathlib 4.36.0 lemmas:\n{lemma_txt}\n\n"
        f"-- Current valid proof ({cur_lines} lines, {cur_tokens} tokens):\n"
        f"```lean4\n{current_code}\n```"
    )


def run_pass2(
    paper_dir: str,
    worker_bin: str,
    input_json: str,
    out_dir: str,
    out_name: str = "final_compressed.json",
    model_id: str = "Qwen/Qwen3-14B-AWQ",
    quantization: str = "awq_marlin",
    workers_per_file: int = 4,
    hb_repeats: int = 3,
    short_line_threshold: int = 20,
    subgoal_fb_rounds: int = 2,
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
    retriever = LocalLemmaRetriever()
    n_mathlib = retriever.index_mathlib_imports(paper_dir, [fp for fp, _ in discovered_files])
    n_total = retriever.index_paper_modules(paper_dir, [fp for fp, _ in discovered_files])
    print(f"[Pass 2 v2] Indexed {n_mathlib} Mathlib + {n_total - n_mathlib} paper-local Lean 4.36.0 lemmas.")

    file_specs = [(fp, mod, workers_per_file) for fp, mod in discovered_files]
    pool = MultiFileVerifierPool(paper_dir, worker_bin, file_specs, extract_subgoals_first=False)
    print(f"[Pass 2] Pool ready in {pool.startup_sec:.2f}s ({len(pool.all_workers)} persistent workers).")

    start_tokens_total = sum(records[u]["best_metrics"]["proof_tokens"] for u in ordered_decls)
    start_lines_total = sum(records[u]["best_metrics"]["proof_lines"] for u in ordered_decls)

    from transformers import AutoTokenizer
    from vllm import LLM, SamplingParams

    t_llm = time.perf_counter()
    tokenizer = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
    llm = LLM(
        model=model_id,
        quantization=quantization,
        dtype="float16",
        gpu_memory_utilization=0.88,
        max_model_len=6144,
        trust_remote_code=True,
        enable_prefix_caching=True,
    )
    llm_load_sec = time.perf_counter() - t_llm
    print(f"[Pass 2] Loaded {model_id} in {llm_load_sec:.1f}s.")

    gpu_gen_tokens = 0
    gpu_gen_sec = 0.0

    # Target all declarations still >= 5 proof lines (high leverage)
    long_decls = [u for u in ordered_decls if records[u]["best_metrics"]["proof_lines"] >= 8]
    ctx_cache = {u: build_file_context(paper_dir, records[u]["file_path"], records[u]["start_byte"], file_bytes) for u in ordered_decls}
    ret_cache = {u: retriever.query(records[u]["header"] + "\n" + records[u]["best_proof"], top_k=12) for u in ordered_decls}

    v2_tel: Dict[str, Any] = {
        "short_line_threshold": short_line_threshold,
        "indexed_mathlib_lemmas": n_mathlib,
        "indexed_paper_lemmas": n_total - n_mathlib,
        "style_gate_checked": 0,
        "style_gate_wrapped": 0,
        "style_gate_rejected": 0,
        "retriever_queries": len(ret_cache),
        "retriever_hits": sum(1 for v in ret_cache.values() if v),
        "retriever_lemmas_injected": sum(len(v) for v in ret_cache.values()),
        "retriever_valid_with_new_lemma": 0,
        "subgoal_blocks_sliced": 0,
        "subgoal_fb_prompts": 0,
    }

    # =========================================================================
    # STEP A (Engine v2): Retrieval-Augmented Subgoal Slicing + Multi-Round Localized Feedback
    # =========================================================================
    print(f"\n=== PASS 2A (v2): Retrieval-Augmented Subgoal Slicing on {len(long_decls)} proofs ===")
    sg_prompts: List[str] = []
    sg_meta: List[Tuple[str, Dict[str, Any], List[Tuple[str, str]]]] = []
    sg_lemma_cache: Dict[Tuple[str, int, int], List[Tuple[str, str]]] = {}
    for uname in long_decls:
        rec = records[uname]
        for blk in extract_subblocks_for_slicing(rec):
            bkey = (uname, blk["start_line"], blk["end_line"])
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
            sg_lemma_cache[bkey] = sg_lemmas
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

    print(f"[Pass 2A] Generating 12x compressions for {len(sg_prompts)} sub-blocks...")
    t_g = time.perf_counter()
    outs_sg = llm.generate(sg_prompts, SamplingParams(n=12, temperature=0.72, top_p=0.95, max_tokens=384)) if sg_prompts else []
    dt_g = time.perf_counter() - t_g
    toks_g = sum(len(o.token_ids) for r in outs_sg for o in r.outputs)
    gpu_gen_tokens += toks_g
    gpu_gen_sec += dt_g
    print(f"[Pass 2A] Generated {sum(len(r.outputs) for r in outs_sg)} subgoals ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

    splice_items: List[Tuple[str, str, str]] = []
    splice_meta: Dict[str, Tuple[str, Dict[str, Any], str, int, List[Tuple[str, str]]]] = {}
    seen_splices = set()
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
            spliced = "\n".join(plines[:s_i] + repl.splitlines() + plines[e_i:])
            raw_full = rec["header"] + spliced
            full_code = wrap_decl_proof_lines(raw_full, max_len=max_line_len)
            v2_tel["style_gate_checked"] += 1
            if full_code != raw_full:
                v2_tel["style_gate_wrapped"] += 1
            if check_mathlib_style(full_code, max_line_len=max_line_len) is not None:
                v2_tel["style_gate_rejected"] += 1
                continue
            rid = f"p2sg|{len(splice_items)}"
            splice_items.append((rid, uname, full_code))
            splice_meta[rid] = (uname, blk, repl, blk["tokens"] - rtoks, sg_lemmas)

    best_per_block: Dict[Tuple[str, int, int], Tuple[int, int, Dict[str, Any], str, str]] = {}
    subgoal_near_misses: Dict[Tuple[str, int, int], List[Tuple[int, str, List[str], List[str], Dict[str, Any]]]] = {}

    if splice_items:
        t_v = time.perf_counter()
        vrs = pool.verify_batch(splice_items, timeout=18.0)
        dt_v = time.perf_counter() - t_v
        n_ok = sum(1 for v in vrs if v.ok)
        print(f"  [Pass 2A] Verified {len(vrs)} spliced subgoals in {dt_v:.2f}s ({len(vrs)/max(dt_v,1e-6):.1f} checks/s), {n_ok} kernel-valid.")
        for vr in vrs:
            uname, blk, repl, saved, sg_lemmas = splice_meta[vr.req_id]
            bkey = (uname, blk["start_line"], blk["end_line"])
            if vr.ok:
                if count_retrieved_lemma_hits(repl, blk["source"], sg_lemmas) > 0:
                    v2_tel["retriever_valid_with_new_lemma"] += 1
                prev = best_per_block.get(bkey)
                if prev is None or saved > prev[0] or (saved == prev[0] and vr.heartbeats < prev[1]):
                    best_per_block[bkey] = (saved, vr.heartbeats, blk, repl, "stage1_qwen3_subgoal")
            elif vr.single_cmd and (vr.errors or vr.warnings) and len(vr.errors) <= 3:
                # Realistic shorter subgoal near-miss (at least 35% of original block or >= 5 tokens)
                if count_lean_tokens(repl) >= 4:
                    subgoal_near_misses.setdefault(bkey, []).append((saved, repl, vr.errors, vr.warnings, blk))

    # =========================================================================
    # STEP B (Engine v2): Multi-Round Localized Subgoal Compiler-Error Feedback + Lemma Retrieval
    # =========================================================================
    for sfb_round in range(1, max(1, subgoal_fb_rounds) + 1):
        fb_sg_prompts: List[str] = []
        fb_sg_meta: List[Tuple[str, Dict[str, Any], List[Tuple[str, str]]]] = []
        for bkey, nms in subgoal_near_misses.items():
            if bkey in best_per_block:
                continue  # Already won!
            uname = bkey[0]
            rec = records[uname]
            nms.sort(key=lambda x: (len(x[2]), -x[0]))
            for saved, repl, errs, warns, blk in nms[:2]:
                # Retrieve lemmas conditioned on BOTH subgoal and compiler error message!
                err_lemmas = retriever.query_for_subgoal(
                    rec["header"],
                    blk["goal_before"] + "\n" + "\n".join(errs[:2]),
                    repl,
                    top_k=8,
                    exclude_names={uname, short_decl_name(uname)},
                ) or sg_lemma_cache.get(bkey, [])
                v2_tel["retriever_queries"] += 1
                if err_lemmas:
                    v2_tel["retriever_hits"] += 1
                    v2_tel["retriever_lemmas_injected"] += len(err_lemmas)
                v2_tel["subgoal_fb_prompts"] += 1
                pr = make_subgoal_feedback_prompt(
                    rec["header"],
                    blk["source"],
                    repl,
                    errs,
                    warns,
                    retrieved_lemmas=err_lemmas,
                )
                fb_sg_prompts.append(format_chat(tokenizer, pr, enable_thinking=False))
                fb_sg_meta.append((uname, blk, err_lemmas))

        if not fb_sg_prompts:
            break

        print(f"\n=== PASS 2B (Stage 2 Subgoal Feedback Round {sfb_round}/{subgoal_fb_rounds}): Repairing {len(fb_sg_prompts)} localized near-misses ===")
        t_g = time.perf_counter()
        outs_sfb = llm.generate(fb_sg_prompts, SamplingParams(n=8, temperature=0.65, top_p=0.95, max_tokens=384))
        dt_g = time.perf_counter() - t_g
        toks_g = sum(len(o.token_ids) for r in outs_sfb for o in r.outputs)
        gpu_gen_tokens += toks_g
        gpu_gen_sec += dt_g
        print(f"[Pass 2B R{sfb_round}] Generated {sum(len(r.outputs) for r in outs_sfb)} repaired subgoals ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

        sfb_items: List[Tuple[str, str, str]] = []
        sfb_meta: Dict[str, Tuple[str, Dict[str, Any], str, int, List[Tuple[str, str]]]] = {}
        for req, (uname, blk, err_lemmas) in zip(outs_sfb, fb_sg_meta):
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
                spliced = "\n".join(plines[:s_i] + repl.splitlines() + plines[e_i:])
                raw_full = rec["header"] + spliced
                full_code = wrap_decl_proof_lines(raw_full, max_len=max_line_len)
                v2_tel["style_gate_checked"] += 1
                if full_code != raw_full:
                    v2_tel["style_gate_wrapped"] += 1
                if check_mathlib_style(full_code, max_line_len=max_line_len) is not None:
                    v2_tel["style_gate_rejected"] += 1
                    continue
                rid = f"p2sfb{sfb_round}|{len(sfb_items)}"
                sfb_items.append((rid, uname, full_code))
                sfb_meta[rid] = (uname, blk, repl, blk["tokens"] - rtoks, err_lemmas)

        if sfb_items:
            t_v = time.perf_counter()
            vrs_sfb = pool.verify_batch(sfb_items, timeout=18.0)
            dt_v = time.perf_counter() - t_v
            n_ok = sum(1 for v in vrs_sfb if v.ok)
            print(f"  [Pass 2B R{sfb_round}] Verified {len(vrs_sfb)} repaired subgoals in {dt_v:.2f}s ({len(vrs_sfb)/max(dt_v,1e-6):.1f} checks/s), {n_ok} kernel-valid!")
            for vr in vrs_sfb:
                uname, blk, repl, saved, err_lemmas = sfb_meta[vr.req_id]
                bkey = (uname, blk["start_line"], blk["end_line"])
                if vr.ok:
                    if count_retrieved_lemma_hits(repl, blk["source"], err_lemmas) > 0:
                        v2_tel["retriever_valid_with_new_lemma"] += 1
                    prev = best_per_block.get(bkey)
                    if prev is None or saved > prev[0] or (saved == prev[0] and vr.heartbeats < prev[1]):
                        best_per_block[bkey] = (saved, vr.heartbeats, blk, repl, "stage2_subgoal_fb")
                elif vr.single_cmd and (vr.errors or vr.warnings) and len(vr.errors) <= 2 and count_lean_tokens(repl) >= 4:
                    subgoal_near_misses.setdefault(bkey, []).append((saved, repl, vr.errors, vr.warnings, blk))

    # Reassemble ALL winning Pass 2A + Pass 2B subgoal compressions!
    wins_by_decl: Dict[str, List[Tuple[int, Dict[str, Any], str, str]]] = {}
    for (uname, _si, _ei), (saved, _hb, blk, repl, st_tag) in best_per_block.items():
        wins_by_decl.setdefault(uname, []).append((saved, blk, repl, st_tag))

    for uname, wlist in wins_by_decl.items():
        rec = records[uname]
        base_m = ProofMetrics(**rec["baseline_metrics"])
        wlist.sort(key=lambda x: -x[0])
        chosen = []
        occupied: List[Tuple[int, int]] = []
        for saved, blk, repl, st_tag in wlist:
            s_i, e_i = blk["start_line"], blk["end_line"]
            if any(not (e_i <= os_i or s_i >= oe_i) for os_i, oe_i in occupied):
                continue
            occupied.append((s_i, e_i))
            chosen.append((blk, repl, st_tag))
        chosen.sort(key=lambda x: -x[0]["start_line"])
        cur_arr = rec["best_proof"].splitlines()
        applied = 0
        used_fb = False
        for blk, repl, st_tag in chosen:
            s_i, e_i = blk["start_line"], blk["end_line"]
            trial_arr = cur_arr[:s_i] + repl.splitlines() + cur_arr[e_i:]
            trial_proof = "\n".join(trial_arr)
            trial_code = rec["header"] + trial_proof
            vr = pool.verify_one(uname, trial_code, req_id="p2_reasm", timeout=18.0)
            if vr.ok:
                cm = compute_metrics(trial_code, vr.heartbeats, vr.elapsed_ms)
                best_m = ProofMetrics(**rec["best_metrics"])
                ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                if ok_g:
                    cur_arr = trial_arr
                    applied += 1
                    if st_tag == "stage2_subgoal_fb":
                        used_fb = True
        if applied > 0:
            final_code = wrap_decl_proof_lines(rec["header"] + "\n".join(cur_arr), max_len=max_line_len)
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
                    rec["best_stage"] = "stage2_subgoal_fb" if used_fb else "stage1_qwen3_subgoal"
                    rec["best_notes"].append(f"{rec['best_stage']}:{applied}_blocks")
                    print(
                        f"    [WIN {rec['best_stage']}] {uname.split('.')[-1]} ({applied} blocks): "
                        f"tok {old_tok}->{cm2.proof_tokens} (base {base_m.proof_tokens}, -{100*(1-cm2.proof_tokens/base_m.proof_tokens):.1f}%), "
                        f"L {old_ln}->{cm2.proof_lines}, "
                        f"hb {base_m.heartbeats}->{cm2.heartbeats} ({100*(cm2.heartbeats/max(1,base_m.heartbeats)-1):+.1f}%)"
                    )

    # =========================================================================
    # STEP C (Engine v2): Dynamic-Routed Whole-Theorem Golf ONLY on Short Proofs (<= threshold)
    # =========================================================================
    whole_targets = [
        u for u in ordered_decls
        if records[u]["best_metrics"]["proof_tokens"] >= 15
        and route_declaration(
            records[u]["best_metrics"]["proof_lines"],
            records[u]["best_metrics"]["proof_tokens"],
            short_line_threshold=short_line_threshold,
        ) == "stage1_whole_and_stage2"
    ]
    print(f"\n=== PASS 2C (v2): Short-Proof Whole-Theorem Golf on {len(whole_targets)} declarations (<={short_line_threshold}L) ===")
    w_prompts = []
    w_meta = []
    for uname in whole_targets:
        rec = records[uname]
        bm = rec["best_metrics"]
        pr = make_deep_golf_prompt(ctx_cache[uname], ret_cache[uname], rec["best_code"], bm["proof_lines"], bm["proof_tokens"])
        w_prompts.append(format_chat(tokenizer, pr, enable_thinking=False))
        w_meta.append((uname, "qwen3_golf"))

    t_g = time.perf_counter()
    outs_w = llm.generate(w_prompts, SamplingParams(n=12, temperature=0.72, top_p=0.95, max_tokens=768))
    dt_g = time.perf_counter() - t_g
    toks_g = sum(len(o.token_ids) for r in outs_w for o in r.outputs)
    gpu_gen_tokens += toks_g
    gpu_gen_sec += dt_g
    print(f"[Pass 2C] Generated {sum(len(r.outputs) for r in outs_w)} proofs ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

    # Verify whole candidates + collect realistic near-misses (0.45*best <= tok < best) for Step D feedback!
    w_items: List[Tuple[str, str, str]] = []
    w_item_meta: Dict[str, Tuple[str, str, str, str]] = {}
    seen_w: Dict[str, set[str]] = {u: {records[u]["best_proof"].strip()} for u in whole_targets}
    for req, (uname, tag) in zip(outs_w, w_meta):
        rec = records[uname]
        short = short_decl_name(uname)
        best_m = ProofMetrics(**rec["best_metrics"])
        for o in req.outputs:
            pb = extract_proof_body(o.text, short)
            if not pb:
                continue
            raw_fc = rec["header"] + pb
            fc = wrap_decl_proof_lines(raw_fc, max_len=max_line_len)
            v2_tel["style_gate_checked"] += 1
            if fc != raw_fc:
                v2_tel["style_gate_wrapped"] += 1
            _, pb = split_decl_header_proof(fc)
            if static_anticheat_check(pb) is not None:
                continue
            if check_mathlib_style(fc, max_line_len=max_line_len) is not None:
                v2_tel["style_gate_rejected"] += 1
                continue
            if pb.strip() in seen_w[uname]:
                continue
            seen_w[uname].add(pb.strip())
            ctok = count_lean_tokens(pb)
            cln = count_non_comment_lines(pb)
            if not (ctok < best_m.proof_tokens or (cln < best_m.proof_lines and ctok <= best_m.proof_tokens)):
                continue
            rid = f"p2w|{len(w_items)}"
            w_items.append((rid, uname, fc))
            w_item_meta[rid] = (uname, fc, pb, tag)

    whole_nms: Dict[str, List[Dict[str, Any]]] = {u: [] for u in whole_targets}
    if w_items:
        t_v = time.perf_counter()
        vrs_w = pool.verify_batch(w_items, timeout=18.0)
        dt_v = time.perf_counter() - t_v
        print(f"  [Pass 2C] Verified {len(vrs_w)} in {dt_v:.2f}s ({len(vrs_w)/max(dt_v,1e-6):.1f} checks/s), {sum(1 for v in vrs_w if v.ok)} kernel-valid.")
        ok_by_u: Dict[str, List[Tuple[ProofMetrics, str, str, str]]] = {}
        trim_items = []
        trim_meta = {}
        for vr in vrs_w:
            uname, fc, pb, tag = w_item_meta[vr.req_id]
            cm = compute_metrics(fc, vr.heartbeats, vr.elapsed_ms)
            if vr.ok:
                ok_by_u.setdefault(uname, []).append((cm, fc, pb, tag))
            else:
                trimmed = try_early_stop_trim(fc, records[uname]["header"], vr.errors)
                if trimmed and trimmed.strip() not in seen_w[uname] and static_anticheat_check(trimmed) is None:
                    seen_w[uname].add(trimmed.strip())
                    tfc = records[uname]["header"] + trimmed
                    trid = f"p2wt|{len(trim_items)}"
                    trim_items.append((trid, uname, tfc))
                    trim_meta[trid] = (uname, tfc, trimmed, tag + "+trim")
                best_tok = records[uname]["best_metrics"]["proof_tokens"]
                if vr.single_cmd and (vr.errors or vr.warnings) and len(vr.errors) <= 3 and cm.proof_tokens >= int(0.45 * best_tok):
                    whole_nms[uname].append({
                        "code": fc, "proof": pb, "tokens": cm.proof_tokens,
                        "errors": vr.errors, "warnings": vr.warnings,
                    })
        if trim_items:
            for vr in pool.verify_batch(trim_items, timeout=15.0):
                if vr.ok:
                    uname, fc, pb, tag = trim_meta[vr.req_id]
                    ok_by_u.setdefault(uname, []).append((compute_metrics(fc, vr.heartbeats, vr.elapsed_ms), fc, pb, tag))

        for uname, okl in ok_by_u.items():
            rec = records[uname]
            base_m = ProofMetrics(**rec["baseline_metrics"])
            best_m = ProofMetrics(**rec["best_metrics"])
            okl.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
            for cm, fc, pb, tag in okl:
                ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                if ok_g:
                    vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, fc, repeats=hb_repeats)
                    if vr_m.ok:
                        cm2 = compute_metrics(fc, med_hb, med_ms)
                        ok_g2, _ = passes_pareto_gate(cm2, best_m, base_m)
                        if ok_g2:
                            old_tok, old_ln = best_m.proof_tokens, best_m.proof_lines
                            rec["best_code"] = fc
                            rec["best_proof"] = pb
                            rec["best_metrics"] = cm2.__dict__
                            rec["best_stage"] = "stage1_qwen3_whole"
                            rec["best_notes"].append(f"qwen3:{tag}")
                            print(
                                f"    [WIN stage1_qwen3_whole] {uname.split('.')[-1]}: "
                                f"tok {old_tok}->{cm2.proof_tokens} (base {base_m.proof_tokens}, -{100*(1-cm2.proof_tokens/base_m.proof_tokens):.1f}%), "
                                f"L {old_ln}->{cm2.proof_lines}, "
                                f"hb {base_m.heartbeats}->{cm2.heartbeats} ({100*(cm2.heartbeats/max(1,base_m.heartbeats)-1):+.1f}%)"
                            )
                            break

    # =========================================================================
    # STEP D: Realistic Whole-Proof Compiler-Error Feedback (Stage 2 Fixed Selection!)
    # =========================================================================
    fb_prompts = []
    fb_meta = []
    for uname in whole_targets:
        rec = records[uname]
        best_tok = rec["best_metrics"]["proof_tokens"]
        elig = [nm for nm in whole_nms[uname] if int(0.45 * best_tok) <= nm["tokens"] < best_tok]
        # Prefer 1-error realistic candidates closest to compiling (warning-only first, then 1 error, then best savings!)
        elig.sort(key=lambda x: (len(x["errors"]), -(best_tok - x["tokens"])))
        for idx, nm in enumerate(elig[:2]):
            pr = make_feedback_prompt(ctx_cache[uname], nm["code"], nm["errors"], nm["warnings"], target_max_tokens=best_tok)
            fb_prompts.append(format_chat(tokenizer, pr, enable_thinking=False))
            fb_meta.append((uname, f"qwen3_fb_{idx}"))

    if fb_prompts:
        print(f"\n=== PASS 2D (Stage 2 Whole Feedback): Repairing {len(fb_prompts)} realistic near-misses ===")
        t_g = time.perf_counter()
        outs_fb = llm.generate(fb_prompts, SamplingParams(n=8, temperature=0.65, top_p=0.95, max_tokens=768))
        dt_g = time.perf_counter() - t_g
        toks_g = sum(len(o.token_ids) for r in outs_fb for o in r.outputs)
        gpu_gen_tokens += toks_g
        gpu_gen_sec += dt_g
        print(f"[Pass 2D] Generated {sum(len(r.outputs) for r in outs_fb)} repaired proofs ({toks_g} tok) in {dt_g:.1f}s ({toks_g/max(dt_g,1e-6):.0f} tok/s).")

        fb_items = []
        fb_item_meta = {}
        for req, (uname, tag) in zip(outs_fb, fb_meta):
            rec = records[uname]
            short = short_decl_name(uname)
            best_m = ProofMetrics(**rec["best_metrics"])
            for o in req.outputs:
                pb = extract_proof_body(o.text, short)
                if not pb:
                    continue
                raw_fc = rec["header"] + pb
                fc = wrap_decl_proof_lines(raw_fc, max_len=max_line_len)
                v2_tel["style_gate_checked"] += 1
                if fc != raw_fc:
                    v2_tel["style_gate_wrapped"] += 1
                _, pb = split_decl_header_proof(fc)
                if static_anticheat_check(pb) is not None or pb.strip() in seen_w[uname]:
                    continue
                if check_mathlib_style(fc, max_line_len=max_line_len) is not None:
                    v2_tel["style_gate_rejected"] += 1
                    continue
                seen_w[uname].add(pb.strip())
                ctok = count_lean_tokens(pb)
                cln = count_non_comment_lines(pb)
                if not (ctok < best_m.proof_tokens or (cln < best_m.proof_lines and ctok <= best_m.proof_tokens)):
                    continue
                rid = f"p2fb|{len(fb_items)}"
                fb_items.append((rid, uname, fc))
                fb_item_meta[rid] = (uname, fc, pb, tag)

        if fb_items:
            t_v = time.perf_counter()
            vrs_fb = pool.verify_batch(fb_items, timeout=18.0)
            dt_v = time.perf_counter() - t_v
            print(f"  [Pass 2D] Verified {len(vrs_fb)} in {dt_v:.2f}s ({len(vrs_fb)/max(dt_v,1e-6):.1f} checks/s), {sum(1 for v in vrs_fb if v.ok)} kernel-valid!")
            ok_by_u: Dict[str, List[Tuple[ProofMetrics, str, str, str]]] = {}
            for vr in vrs_fb:
                if vr.ok:
                    uname, fc, pb, tag = fb_item_meta[vr.req_id]
                    ok_by_u.setdefault(uname, []).append((compute_metrics(fc, vr.heartbeats, vr.elapsed_ms), fc, pb, tag))
            for uname, okl in ok_by_u.items():
                rec = records[uname]
                base_m = ProofMetrics(**rec["baseline_metrics"])
                best_m = ProofMetrics(**rec["best_metrics"])
                okl.sort(key=lambda x: (x[0].proof_tokens, x[0].proof_lines, x[0].heartbeats))
                for cm, fc, pb, tag in okl:
                    ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
                    if ok_g:
                        vr_m, med_hb, med_ms = pool.measure_median_heartbeats(uname, fc, repeats=hb_repeats)
                        if vr_m.ok:
                            cm2 = compute_metrics(fc, med_hb, med_ms)
                            ok_g2, _ = passes_pareto_gate(cm2, best_m, base_m)
                            if ok_g2:
                                old_tok, old_ln = best_m.proof_tokens, best_m.proof_lines
                                rec["best_code"] = fc
                                rec["best_proof"] = pb
                                rec["best_metrics"] = cm2.__dict__
                                rec["best_stage"] = "stage2_qwen3_fb"
                                rec["best_notes"].append(f"stage2_fb:{tag}")
                                print(
                                    f"    [WIN stage2_qwen3_fb] {uname.split('.')[-1]}: "
                                    f"tok {old_tok}->{cm2.proof_tokens} (base {base_m.proof_tokens}, -{100*(1-cm2.proof_tokens/base_m.proof_tokens):.1f}%), "
                                    f"L {old_ln}->{cm2.proof_lines}, "
                                    f"hb {base_m.heartbeats}->{cm2.heartbeats} ({100*(cm2.heartbeats/max(1,base_m.heartbeats)-1):+.1f}%)"
                                )
                                break

    # Final deterministic polish & median-of-3 heartbeat Pareto lock
    print("\n=== Final Post-Neural Polish & Median-of-3 Heartbeat Lock ===")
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
            print(f"  [REVERT] {uname.split('.')[-1]} failed final gate ({reason}); reverting.")
            rec["best_code"] = rec["baseline_code"]
            rec["best_proof"] = rec["baseline_proof"]
            rec["best_metrics"] = rec["baseline_metrics"]
            rec["best_stage"] = "baseline"
            rec["best_notes"] = []
            rec["final_axioms"] = rec["baseline_axioms"]

    # Merge cumulative telemetry cleanly
    pstats = pool.stats()
    pool.close()
    prev_ps = prev_summary.get("pool_stats", {})
    tot_ver = pstats["total_verifications"] + int(prev_ps.get("total_verifications", 0))
    tot_pass = pstats["total_passed"] + int(prev_ps.get("total_passed", 0))
    tot_bwall = pstats["batch_wall_sec"] + float(prev_ps.get("batch_wall_sec", 0.0))

    cum_gpu_toks = gpu_gen_tokens + int(prev_summary.get("gpu_gen_tokens_total", 0))
    cum_gpu_sec = gpu_gen_sec + float(prev_summary.get("gpu_gen_sec_total", 0.0))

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

    pass2_elapsed = time.perf_counter() - t_all
    prev_v2 = prev_summary.get("v2_telemetry", {})
    prev_elapsed = float(prev_summary.get("pass_elapsed_sec", 0.0))
    total_v2_elapsed = pass2_elapsed + prev_elapsed
    pass2_toks_saved = start_tokens_total - tot_final_toks
    pass2_lines_saved = start_lines_total - tot_final_lines
    cum_v2_toks_saved = pass2_toks_saved + int(prev_v2.get("tokens_saved_this_pass", 0))
    cum_v2_lines_saved = pass2_lines_saved + int(prev_v2.get("lines_saved_this_pass", 0))

    combined_v2_tel = {
        "short_line_threshold": short_line_threshold,
        "trivial_skipped_decls": int(prev_v2.get("trivial_skipped_decls", 0)),
        "short_routed_decls": int(prev_v2.get("short_routed_decls", len(whole_targets))),
        "long_routed_decls": int(prev_v2.get("long_routed_decls", len(long_decls))),
        "indexed_mathlib_lemmas": n_mathlib,
        "indexed_paper_lemmas": n_total - n_mathlib,
        "style_gate_checked": v2_tel["style_gate_checked"] + int(prev_v2.get("style_gate_checked", 0)),
        "style_gate_wrapped": v2_tel["style_gate_wrapped"] + int(prev_v2.get("style_gate_wrapped", 0)),
        "style_gate_rejected": v2_tel["style_gate_rejected"] + int(prev_v2.get("style_gate_rejected", 0)),
        "retriever_queries": v2_tel["retriever_queries"] + int(prev_v2.get("retriever_queries", 0)),
        "retriever_hits": v2_tel["retriever_hits"] + int(prev_v2.get("retriever_hits", 0)),
        "retriever_lemmas_injected": v2_tel["retriever_lemmas_injected"] + int(prev_v2.get("retriever_lemmas_injected", 0)),
        "retriever_valid_with_new_lemma": v2_tel["retriever_valid_with_new_lemma"] + int(prev_v2.get("retriever_valid_with_new_lemma", 0)),
        "subgoal_blocks_sliced": v2_tel["subgoal_blocks_sliced"] + int(prev_v2.get("subgoal_blocks_sliced", 0)),
        "subgoal_fb_prompts": v2_tel["subgoal_fb_prompts"],
        "pass2_tokens_saved": pass2_toks_saved,
        "pass2_lines_saved": pass2_lines_saved,
        "cumulative_v2_tokens_saved": cum_v2_toks_saved,
        "cumulative_v2_lines_saved": cum_v2_lines_saved,
        "cumulative_v2_elapsed_sec": round(total_v2_elapsed, 2),
        "valid_tokens_saved_per_hour": round(cum_v2_toks_saved * 3600.0 / max(total_v2_elapsed, 1e-6), 1),
        "valid_lines_saved_per_hour": round(cum_v2_lines_saved * 3600.0 / max(total_v2_elapsed, 1e-6), 1),
    }
    combined_v2_tel["retriever_hit_rate_pct"] = round(
        100.0 * combined_v2_tel["retriever_hits"] / max(1, combined_v2_tel["retriever_queries"]), 2
    )
    combined_v2_tel["style_gate_reject_rate_pct"] = round(
        100.0 * combined_v2_tel["style_gate_rejected"] / max(1, combined_v2_tel["style_gate_checked"]), 2
    )

    summary = {
        "engine_version": "v2",
        "model": f"{prev_summary.get('model', '')} + {model_id}".strip(" +"),
        "quantization": quantization,
        "pass1_elapsed_sec": round(prev_elapsed, 2),
        "pass2_elapsed_sec": round(pass2_elapsed, 2),
        "total_gpu_pipeline_sec": round(total_v2_elapsed, 2),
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
        "v2_telemetry": combined_v2_tel,
        "pool_stats": {
            "num_workers": pstats["num_workers"],
            "total_verifications": tot_ver,
            "total_passed": tot_pass,
            "batch_wall_sec": round(tot_bwall, 3),
            "effective_verifications_per_sec": round(tot_ver / max(tot_bwall, 1e-6), 2),
        },
    }
    print("\n=== COMBINED PASS 1 + PASS 2 FINAL SUMMARY ===")
    print(json.dumps(summary, indent=2))

    out_path = os.path.join(out_dir, out_name)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"summary": summary, "ordered_decls": ordered_decls, "records": records}, f, indent=2, ensure_ascii=False)
    return summary


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--worker-bin", required=True)
    ap.add_argument("--input-json", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--out-name", default="final_compressed.json")
    ap.add_argument("--model", default="Qwen/Qwen3-14B-AWQ")
    ap.add_argument("--quantization", default="awq_marlin")
    ap.add_argument("--workers-per-file", type=int, default=4)
    ap.add_argument("--hb-repeats", type=int, default=3)
    ap.add_argument("--short-line-threshold", type=int, default=20)
    ap.add_argument("--subgoal-fb-rounds", type=int, default=2)
    ap.add_argument("--max-line-len", type=int, default=100)
    args = ap.parse_args()
    run_pass2(
        paper_dir=args.paper_dir,
        worker_bin=args.worker_bin,
        input_json=args.input_json,
        out_dir=args.out_dir,
        out_name=args.out_name,
        model_id=args.model,
        quantization=args.quantization,
        workers_per_file=args.workers_per_file,
        hb_repeats=args.hb_repeats,
        short_line_threshold=args.short_line_threshold,
        subgoal_fb_rounds=args.subgoal_fb_rounds,
        max_line_len=args.max_line_len,
    )


if __name__ == "__main__":
    main()
