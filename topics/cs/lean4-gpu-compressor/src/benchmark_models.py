"""Fast empirical A/B benchmark of candidate open-source models on L4 GPU for Lean 4.36.0 proof compression."""

from __future__ import annotations

import argparse
import json
import os
import time
from typing import Any, Dict, List, Tuple

from metrics import ProofMetrics, compute_metrics, count_lean_tokens, passes_pareto_gate, static_anticheat_check
from retriever import LocalLemmaRetriever
from stage0_deterministic import FILE_SPECS_DEFAULT
from stage1_2_gpu_prover import (
    build_file_context,
    extract_proof_body,
    extract_subblock_replacement,
    extract_subblocks_for_slicing,
    format_chat,
    make_refactor_prompt,
    make_subgoal_prompt,
)
from worker_pool import MultiFileVerifierPool

BENCH_DECLS = [
    "Papers.arxiv_2610_35990.sum_Ico_one_sub",
    "Papers.arxiv_2610_35990.transpose_mul_vandermondeRoots_apply",
    "Papers.arxiv_2610_35990.sign_mulZModPerm_eq_sign_mulUnitsPerm",
    "Papers.arxiv_2610_35990.det_vandermondeRoots_pow",
    "Papers.arxiv_2610_35990.coe_detVPowInAdjoin",
    "Papers.arxiv_2610_35990.det_vandermondeRoots_sq",
]


def bench_one_model(
    paper_dir: str,
    worker_bin: str,
    stage0_json: str,
    model_id: str,
    quantization: str,
    out_path: str,
    n_samples: int = 8,
) -> Dict[str, Any]:
    with open(stage0_json, "r", encoding="utf-8") as f:
        s0 = json.load(f)
    records = s0["records"]
    file_bytes = {fp: open(os.path.join(paper_dir, fp), "rb").read() for fp, _ in FILE_SPECS_DEFAULT}

    retriever = LocalLemmaRetriever()
    retriever.index_mathlib_imports(paper_dir, [fp for fp, _ in FILE_SPECS_DEFAULT])

    file_specs = [(fp, mod, 3) for fp, mod in FILE_SPECS_DEFAULT]
    pool = MultiFileVerifierPool(paper_dir, worker_bin, file_specs, extract_subgoals_first=False)

    # Calibrate benchmark decls
    for u in BENCH_DECLS:
        rec = records[u]
        vr, hb, ms = pool.measure_median_heartbeats(u, rec["best_code"], repeats=2)
        rec["best_metrics"]["heartbeats"] = hb
        rec["best_metrics"]["elapsed_ms"] = ms
        vr_b, bhb, bms = pool.measure_median_heartbeats(u, rec["baseline_code"], repeats=2)
        rec["baseline_metrics"]["heartbeats"] = bhb
        rec["baseline_metrics"]["elapsed_ms"] = bms

    from transformers import AutoTokenizer
    from vllm import LLM, SamplingParams

    t0 = time.perf_counter()
    tok = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
    kwargs: Dict[str, Any] = {
        "model": model_id,
        "gpu_memory_utilization": 0.88,
        "max_model_len": 6144,
        "trust_remote_code": True,
        "enable_prefix_caching": True,
    }
    if quantization and quantization != "none":
        kwargs["quantization"] = quantization
        if quantization in ("fp8", "fp8_per_tensor"):
            kwargs["dtype"] = "bfloat16"
        else:
            kwargs["dtype"] = "float16"
    else:
        kwargs["dtype"] = "bfloat16"

    llm = LLM(**kwargs)
    load_sec = time.perf_counter() - t0

    # Build 6 whole-proof prompts + up to 6 subgoal prompts
    whole_prompts = []
    for u in BENCH_DECLS:
        rec = records[u]
        ctx = build_file_context(paper_dir, rec["file_path"], rec["start_byte"], file_bytes)
        lems = retriever.query(rec["header"] + "\n" + rec["best_proof"], top_k=10)
        bm = rec["best_metrics"]
        pr = make_refactor_prompt(ctx, lems, rec["best_code"], bm["proof_lines"], bm["proof_tokens"])
        whole_prompts.append(format_chat(tok, pr, enable_thinking=False))

    t_g = time.perf_counter()
    outs = llm.generate(whole_prompts, SamplingParams(n=n_samples, temperature=0.7, top_p=0.95, max_tokens=768))
    dt_g = time.perf_counter() - t_g
    gen_toks = sum(len(o.token_ids) for r in outs for o in r.outputs)

    # Verify all shorter unique whole-proof candidates
    items = []
    meta = {}
    seen = set()
    for req, u in zip(outs, BENCH_DECLS):
        rec = records[u]
        short = u.split(".")[-1]
        best_tok = rec["best_metrics"]["proof_tokens"]
        for o in req.outputs:
            pb = extract_proof_body(o.text, short)
            if not pb or static_anticheat_check(pb) is not None:
                continue
            if count_lean_tokens(pb) >= best_tok:
                continue
            k = (u, pb.strip())
            if k in seen:
                continue
            seen.add(k)
            code = rec["header"] + pb
            rid = f"b|{len(items)}"
            items.append((rid, u, code))
            meta[rid] = (u, code, pb)

    t_v = time.perf_counter()
    vrs = pool.verify_batch(items, timeout=15.0)
    dt_v = time.perf_counter() - t_v

    best_saved: Dict[str, int] = {}
    valid_cnt = 0
    pareto_cnt = 0
    sample_errors: List[str] = []
    for vr in vrs:
        u, code, pb = meta[vr.req_id]
        rec = records[u]
        if vr.ok:
            valid_cnt += 1
            cm = compute_metrics(code, vr.heartbeats, vr.elapsed_ms)
            base_m = ProofMetrics(**rec["baseline_metrics"])
            best_m = ProofMetrics(**rec["best_metrics"])
            ok_g, _ = passes_pareto_gate(cm, best_m, base_m)
            if ok_g:
                pareto_cnt += 1
                saved = best_m.proof_tokens - cm.proof_tokens
                if saved > best_saved.get(u, 0):
                    best_saved[u] = saved
        elif vr.errors and len(sample_errors) < 5:
            sample_errors.append(f"{u.split('.')[-1]}: {vr.errors[0][:140]}")

    pool.close()
    res = {
        "model": model_id,
        "quantization": quantization,
        "load_sec": round(load_sec, 1),
        "gen_sec": round(dt_g, 1),
        "gen_tokens": gen_toks,
        "decode_tok_per_sec": round(gen_toks / max(dt_g, 1e-6), 1),
        "total_samples": len(BENCH_DECLS) * n_samples,
        "unique_shorter": len(items),
        "kernel_valid": valid_cnt,
        "pareto_valid": pareto_cnt,
        "decls_compressed": len(best_saved),
        "total_tokens_saved": sum(best_saved.values()),
        "per_decl_saved": {k.split(".")[-1]: v for k, v in best_saved.items()},
        "verify_sec": round(dt_v, 2),
        "sample_errors": sample_errors,
    }
    print(json.dumps(res, indent=2))
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--worker-bin", required=True)
    ap.add_argument("--stage0-json", required=True)
    ap.add_argument("--model", required=True)
    ap.add_argument("--quantization", default="none")
    ap.add_argument("--out", required=True)
    ap.add_argument("--n", type=int, default=8)
    args = ap.parse_args()
    bench_one_model(args.paper_dir, args.worker_bin, args.stage0_json, args.model, args.quantization, args.out, args.n)


if __name__ == "__main__":
    main()
