"""Generic Stage 4 runner: validates flagship refactored proof candidates via persistent
Lean 4.36.0 worker pool (median-of-3 heartbeats <= +10%, Mathlib <=100c style gate,
anti-cheat, exact kernel signature & axioms) and writes final_compressed.json."""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import time
from typing import Any, Dict, List

from metrics import (
    ProofMetrics,
    check_mathlib_style,
    compute_metrics,
    compute_net_accounting,
    discover_paper_files,
    passes_pareto_gate,
    split_decl_header_proof,
    static_anticheat_check,
)
from stage3_style_wrap import wrap_decl_proof_lines
from worker_pool import MultiFileVerifierPool


def load_candidates(module_path: str) -> tuple[Dict[str, str], List[str]]:
    spec = importlib.util.spec_from_file_location("stage4_cands", module_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    cands: Dict[str, str] = getattr(mod, "CANDIDATES", {})
    helpers: List[str] = getattr(mod, "HELPERS", [])
    return cands, helpers


def run_stage4(
    paper_dir: str,
    worker_bin: str,
    input_json: str,
    candidates_py: str,
    out_json: str,
    workers_per_file: int = 2,
    hb_repeats: int = 3,
    max_line_len: int = 100,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    with open(input_json, "r", encoding="utf-8") as f:
        data = json.load(f)
    ordered_decls: List[str] = data["ordered_decls"]
    records: Dict[str, Dict[str, Any]] = data["records"]
    prev_summary = data.get("summary", {})

    cands, helpers = load_candidates(candidates_py)
    discovered = discover_paper_files(paper_dir)
    file_specs = [(fp, mod, workers_per_file) for fp, mod in discovered]
    pool = MultiFileVerifierPool(paper_dir, worker_bin, file_specs, extract_subgoals_first=False)
    print(f"[Stage 4] Pool ready in {pool.startup_sec:.2f}s ({len(pool.all_workers)} workers); testing {len(cands)} candidates...")

    # Match candidate keys (exact decl_key OR unique suffix match)
    resolved: List[tuple[str, str]] = []
    for ck, proof_body in cands.items():
        if ck in records:
            resolved.append((ck, proof_body))
        else:
            matches = [k for k in ordered_decls if k.endswith("." + ck) or k == ck]
            if len(matches) == 1:
                resolved.append((matches[0], proof_body))
            else:
                raise KeyError(f"Candidate key {ck!r} matched {len(matches)} decls: {matches}")

    # Refresh header split from baseline_code (handles theorems with `let ... :=` in type)
    for dkey in ordered_decls:
        rec = records[dkey]
        hdr, base_proof = split_decl_header_proof(rec["baseline_code"])
        if hdr != rec["header"]:
            rec["header"] = hdr
            rec["baseline_proof"] = base_proof
            bm = compute_metrics(
                rec["baseline_code"],
                heartbeats=rec["baseline_metrics"]["heartbeats"],
                elapsed_ms=rec["baseline_metrics"]["elapsed_ms"],
            )
            rec["baseline_metrics"] = bm.__dict__
            _, bp = split_decl_header_proof(rec["best_code"])
            rec["best_proof"] = bp
            cm = compute_metrics(
                rec["best_code"],
                heartbeats=rec["best_metrics"]["heartbeats"],
                elapsed_ms=rec["best_metrics"]["elapsed_ms"],
            )
            rec["best_metrics"] = cm.__dict__

    # Verify all candidates in parallel first for instant diagnostics, then median-of-3 on winners
    pre_items = []
    pre_meta = {}
    failed_style = []
    for dkey, proof_body in resolved:
        rec = records[dkey]
        body = proof_body if proof_body.startswith((" ", "\n")) else " " + proof_body
        full_code = wrap_decl_proof_lines(rec["header"] + body, max_len=max_line_len)
        _, wrapped_body = split_decl_header_proof(full_code)
        ac = static_anticheat_check(wrapped_body)
        st = check_mathlib_style(full_code, max_line_len=max_line_len)
        if ac or st:
            failed_style.append((dkey, ac or st))
            print(f"  [STYLE/ANTICHEAT FAIL] {dkey.split('.')[-1]}: {ac or st}")
            continue
        pre_items.append((f"s4|{dkey}", dkey, full_code))
        pre_meta[f"s4|{dkey}"] = (dkey, full_code, wrapped_body)

    vrs = pool.verify_batch(pre_items, timeout=35.0)
    ok_for_med = []
    failures = []
    for vr in vrs:
        dkey, full_code, wrapped_body = pre_meta[vr.req_id]
        if vr.ok:
            ok_for_med.append((dkey, full_code, wrapped_body))
        else:
            failures.append((dkey, vr.errors, vr.warnings))
            print(f"  [KERNEL FAIL] {dkey.split('.')[-1]}:")
            for e in (vr.errors + [f"WARN: {w}" for w in vr.warnings])[:4]:
                print(f"    {e[:300]}")

    med_res = pool.measure_median_batch([(dk, fc) for dk, fc, _ in ok_for_med], repeats=hb_repeats, timeout=35.0)

    accepted = 0
    stage4_tok_saved = 0
    stage4_line_saved = 0
    stage4_hb_delta = 0
    for dkey, full_code, wrapped_body in ok_for_med:
        rec = records[dkey]
        base_m = ProofMetrics(**rec["baseline_metrics"])
        best_m = ProofMetrics(**rec["best_metrics"])
        vr_m, med_hb, med_ms = med_res[dkey]
        cm = compute_metrics(full_code, heartbeats=med_hb, elapsed_ms=med_ms)
        ok_g, reason = passes_pareto_gate(cm, best_m, base_m)
        if vr_m.ok and ok_g:
            old_tok, old_ln, old_hb = best_m.proof_tokens, best_m.proof_lines, best_m.heartbeats
            rec["best_code"] = full_code
            rec["best_proof"] = wrapped_body
            rec["best_metrics"] = cm.__dict__
            rec["best_stage"] = "stage4_flagship_refactor"
            rec["best_notes"].append("stage4_structural")
            rec["final_axioms"] = vr_m.axioms
            accepted += 1
            stage4_tok_saved += old_tok - cm.proof_tokens
            stage4_line_saved += old_ln - cm.proof_lines
            stage4_hb_delta += cm.heartbeats - old_hb
            print(
                f"  [STAGE4 ACCEPT] {dkey.split('.')[-1]:40s} "
                f"L {old_ln:3d}->{cm.proof_lines:2d} | "
                f"T {old_tok:4d}->{cm.proof_tokens:4d} (-{100*(1-cm.proof_tokens/max(1,base_m.proof_tokens)):4.1f}% vs base) | "
                f"HB {base_m.heartbeats:10,d}->{cm.heartbeats:10,d} ({100*(cm.heartbeats/max(1,base_m.heartbeats)-1):+5.1f}%)"
            )
        else:
            print(
                f"  [STAGE4 REJECT] {dkey.split('.')[-1]}: {reason} "
                f"(L {best_m.proof_lines}->{cm.proof_lines}, T {best_m.proof_tokens}->{cm.proof_tokens}, "
                f"HB {base_m.heartbeats}->{cm.heartbeats})"
            )

    pstats = pool.stats()
    pool.close()

    net_acc = compute_net_accounting(records, helper_codes=helpers)
    base_hb_sum = sum(records[u]["baseline_metrics"]["heartbeats"] for u in ordered_decls)
    final_hb_sum = sum(records[u]["best_metrics"]["heartbeats"] for u in ordered_decls)

    stage_counts: Dict[str, int] = {}
    stage_tok_saved: Dict[str, int] = {}
    for u in ordered_decls:
        st = records[u]["best_stage"]
        stage_counts[st] = stage_counts.get(st, 0) + 1
        stage_tok_saved[st] = stage_tok_saved.get(st, 0) + (
            records[u]["baseline_metrics"]["proof_tokens"] - records[u]["best_metrics"]["proof_tokens"]
        )

    summary = {
        "stage": "stage4_final",
        "prev_summary": prev_summary,
        "stage4_elapsed_sec": round(time.perf_counter() - t0, 2),
        "stage4_candidates_tested": len(resolved),
        "stage4_accepted": accepted,
        "stage4_failed_kernel": len(failures),
        "stage4_failed_style": len(failed_style),
        "stage4_incremental_lines_saved": stage4_line_saved,
        "stage4_incremental_tokens_saved": stage4_tok_saved,
        "stage4_incremental_hb_delta": stage4_hb_delta,
        "total_declarations": len(ordered_decls),
        "compressed_count": sum(1 for u in ordered_decls if records[u]["best_stage"] != "baseline"),
        "baseline_proof_lines": net_acc["baseline_proof_lines"],
        "final_proof_lines": net_acc["net_final_lines"],
        "line_reduction_pct": net_acc["net_line_reduction_pct"],
        "baseline_proof_tokens": net_acc["baseline_proof_tokens"],
        "final_proof_tokens": net_acc["net_final_tokens"],
        "token_reduction_pct": net_acc["net_token_reduction_pct"],
        "helper_count": len(helpers),
        "net_accounting": net_acc,
        "baseline_total_heartbeats": base_hb_sum,
        "final_total_heartbeats": final_hb_sum,
        "total_heartbeats_delta_pct": round(100.0 * (final_hb_sum - base_hb_sum) / max(1, base_hb_sum), 2),
        "stage_win_counts": stage_counts,
        "stage_tokens_saved": stage_tok_saved,
        "pool_stats": pstats,
    }
    print("\n=== STAGE 4 SUMMARY ===")
    print(json.dumps({k: v for k, v in summary.items() if k != "prev_summary"}, indent=2))

    os.makedirs(os.path.dirname(os.path.abspath(out_json)), exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(
            {"summary": summary, "ordered_decls": ordered_decls, "records": records},
            f,
            indent=2,
            ensure_ascii=False,
        )
    return summary


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--worker-bin", required=True)
    ap.add_argument("--input-json", required=True)
    ap.add_argument("--candidates-py", required=True)
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--workers-per-file", type=int, default=2)
    ap.add_argument("--hb-repeats", type=int, default=3)
    ap.add_argument("--max-line-len", type=int, default=100)
    args = ap.parse_args()
    run_stage4(
        paper_dir=args.paper_dir,
        worker_bin=args.worker_bin,
        input_json=args.input_json,
        candidates_py=args.candidates_py,
        out_json=args.out_json,
        workers_per_file=args.workers_per_file,
        hb_repeats=args.hb_repeats,
        max_line_len=args.max_line_len,
    )


if __name__ == "__main__":
    main()
