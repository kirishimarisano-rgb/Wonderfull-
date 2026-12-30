"""Stage 3 Mathlib style normalizer (<= 100-char line linter compliance) with kernel re-verification.

Because Mathlib's `linter.style.longLine` runs at end-of-file during full `lake build`
(`warningAsError = true`), single-declaration elaboration can accept compressed proofs that
join tactics onto lines > 100 characters. This pass wraps any proof line > `max_len` (default 100)
at Lean-layout-safe boundaries (never altering declaration headers and never adding tokens),
re-verifies every modified declaration with median-of-3 heartbeats via the persistent Lean 4.36.0
worker pool, and reverts any declaration that fails strict Pareto improvement after wrapping.
"""

from __future__ import annotations

import argparse
import json
import statistics
import time
from pathlib import Path
from typing import List, Tuple

from metrics import (
    ProofMetrics,
    compute_metrics,
    passes_pareto_gate,
    split_decl_header_proof,
    static_anticheat_check,
)
from worker_pool import MultiFileVerifierPool


def _leading_spaces(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def _tactic_continuation_indent(line: str) -> str:
    """Return proper Lean 4 tactic continuation indentation (handling `· ` bullets)."""
    lead = _leading_spaces(line)
    rest = line[lead:]
    if rest.startswith("· "):
        return " " * (lead + 2)
    return " " * lead


def _split_top_level_semicolons(line: str) -> List[str]:
    """Split a tactic line on `;` outside brackets/strings, preserving indentation."""
    parts: List[str] = []
    cur: List[str] = []
    paren = brack = brace = angle = 0
    in_str = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_str:
            cur.append(ch)
            if ch == "\\" and i + 1 < n:
                cur.append(line[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            cur.append(ch)
        elif ch == "(":
            paren += 1
            cur.append(ch)
        elif ch == ")":
            paren = max(0, paren - 1)
            cur.append(ch)
        elif ch == "[":
            brack += 1
            cur.append(ch)
        elif ch == "]":
            brack = max(0, brack - 1)
            cur.append(ch)
        elif ch == "{":
            brace += 1
            cur.append(ch)
        elif ch == "}":
            brace = max(0, brace - 1)
            cur.append(ch)
        elif ch == "⟨":
            angle += 1
            cur.append(ch)
        elif ch == "⟩":
            angle = max(0, angle - 1)
            cur.append(ch)
        elif ch == ";" and paren == 0 and brack == 0 and brace == 0 and angle == 0:
            # Avoid splitting `<;>`
            prev_ch = line[i - 1] if i > 0 else ""
            next_ch = line[i + 1] if i + 1 < n else ""
            if prev_ch == "<" and next_ch == ">":
                cur.append(ch)
            else:
                parts.append("".join(cur).rstrip())
                cur = []
        else:
            cur.append(ch)
        i += 1
    tail = "".join(cur).rstrip()
    if tail:
        parts.append(tail)
    return parts


def _wrap_single_line(line: str, max_len: int = 100) -> List[str]:
    """Deterministically wrap one Lean proof line to <= max_len characters without adding tokens."""
    if len(line) <= max_len:
        return [line]

    lead = _leading_spaces(line)
    # Normalize extreme accidental indentation on standalone tactic lines (e.g. > 16 spaces)
    body = line.lstrip(" ")

    # Rule 1: `:= by <rest>` -> break after `:= by`
    if ":= by " in line:
        idx = line.find(":= by ")
        prefix = line[: idx + 5].rstrip()
        suffix = line[idx + 6 :].lstrip()
        sub_indent = " " * (lead + 2)
        out: List[str] = []
        out.extend(_wrap_single_line(prefix, max_len))
        out.extend(_wrap_single_line(sub_indent + suffix, max_len))
        return out

    # Rule 2: Leading `by <rest>` -> break after `by`
    if body.startswith("by "):
        prefix = " " * lead + "by"
        suffix = body[3:].lstrip()
        sub_indent = " " * (lead + 2)
        return [prefix] + _wrap_single_line(sub_indent + suffix, max_len)

    # Rule 3: Top-level `;` tactic chaining -> separate lines (also saves `;` tokens!)
    semi_parts = _split_top_level_semicolons(line)
    if len(semi_parts) > 1:
        cont_indent = _tactic_continuation_indent(line)
        out = []
        for idx, p in enumerate(semi_parts):
            seg = p if idx == 0 else (cont_indent + p.lstrip())
            out.extend(_wrap_single_line(seg, max_len))
        return out

    # Rule 4: Break at safe Lean delimiters before max_len (choosing rightmost <= max_len,
    # or leftmost > lead + 10 if none fits before max_len).
    # Order of preference: ` := `, ` = `, ` ∣ `, ` ↦ `, ` + `, `, `, ` (`
    cont_spaces = lead + 4 if body.startswith("_ =") or body.startswith("= ") else lead + 2
    cont_indent = " " * cont_spaces

    # Scan candidate split positions (break_after: bool)
    def find_splits(delims: List[Tuple[str, bool, bool]]) -> List[int]:
        """Return split indices where `line[:pos]` is first line and `line[pos:]` is remainder.
        delims: (token, keep_on_left, require_top_level)
        """
        cands: List[int] = []
        paren = brack = brace = angle = 0
        in_str = False
        i = 0
        n = len(line)
        while i < n:
            ch = line[i]
            if in_str:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
                i += 1
                continue
            top = paren == 0 and brack == 0 and brace == 0 and angle == 0
            for tok, keep_left, req_top in delims:
                if line.startswith(tok, i) and (not req_top or top):
                    split_pos = i + len(tok) if keep_left else i
                    if split_pos > lead + 6 and split_pos < n - 1:
                        cands.append(split_pos)
            if ch == "(":
                paren += 1
            elif ch == ")":
                paren = max(0, paren - 1)
            elif ch == "[":
                brack += 1
            elif ch == "]":
                brack = max(0, brack - 1)
            elif ch == "{":
                brace += 1
            elif ch == "}":
                brace = max(0, brace - 1)
            elif ch == "⟨":
                angle += 1
            elif ch == "⟩":
                angle = max(0, angle - 1)
            i += 1
        return cands

    tier_delims = [
        # Tier A: top-level assignment / relation / lambda / addition
        [(" := ", True, True), (" = ", True, True), (" ∣ ", True, True), (" + ", True, True)],
        # Tier B: lambda arrow or comma (at any depth, e.g. inside `rw [...]`, `simp only [...]`, `∀ i ∈ ...,`)
        [(" ↦ ", True, False), (", ", True, False)],
        # Tier C: relation/plus/assignment inside parens or function application before ` (`
        [(" := ", True, False), (" = ", True, False), (" + ", True, False), (" - ", True, False), (" (", False, False)],
    ]

    for delims in tier_delims:
        cands = find_splits(delims)
        fitting = [c for c in cands if len(line[:c].rstrip()) <= max_len]
        if fitting:
            pos = max(fitting)
            left = line[:pos].rstrip()
            right = line[pos:].lstrip()
            if left and right and len(left) < len(line):
                return [left] + _wrap_single_line(cont_indent + right, max_len)

    # Fallback: pick earliest valid split across all tiers so recursion terminates
    for delims in tier_delims:
        cands = find_splits(delims)
        if cands:
            pos = min(cands)
            left = line[:pos].rstrip()
            right = line[pos:].lstrip()
            if left and right and len(left) < len(line):
                return _wrap_single_line(left, max_len) + _wrap_single_line(cont_indent + right, max_len)

    return [line]


def wrap_decl_proof_lines(decl_src: str, max_len: int = 100) -> str:
    """Wrap lines > `max_len` strictly inside the proof body (never modifying the header)."""
    header, proof = split_decl_header_proof(decl_src)
    # Split proof preserving whether proof starts on same line as `:=`
    proof_lines = proof.split("\n")
    header_last_len = len(header.split("\n")[-1])
    out_lines: List[str] = []
    for idx, line in enumerate(proof_lines):
        if idx == 0:
            # First fragment shares the last line of header
            if header_last_len + len(line) <= max_len:
                out_lines.append(line)
            else:
                # Move proof start onto next line with 2-space indent
                wrapped = _wrap_single_line("  " + line.lstrip(), max_len)
                out_lines.append("")
                out_lines.extend(wrapped)
        else:
            if len(line) <= max_len:
                out_lines.append(line)
            else:
                # If a tactic line has excessive indentation (e.g., 18 spaces from subgoal paste),
                # keep original indent unless wrapping fails; normal wrapping handles it cleanly.
                out_lines.extend(_wrap_single_line(line, max_len))
    return header + "\n".join(out_lines)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--worker-bin", required=True)
    ap.add_argument("--in-json", required=True)
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--max-len", type=int, default=100)
    ap.add_argument("--workers-per-file", type=int, default=2)
    args = ap.parse_args()

    t0 = time.monotonic()
    data = json.load(open(args.in_json, encoding="utf-8"))
    ordered = data["ordered_decls"]
    records = data["records"]

    # Identify declarations that have lines > max_len in best_code
    targets = []
    for name in ordered:
        rec = records[name]
        long_lines = [l for l in rec["best_code"].splitlines() if len(l) > args.max_len]
        if long_lines:
            targets.append(name)

    print(f"[StyleWrap] Found {len(targets)} declarations with lines > {args.max_len} chars.")
    if not targets:
        Path(args.out_json).write_text(json.dumps(data, indent=2), encoding="utf-8")
        return

    seen_files = {}
    for n in targets:
        r = records[n]
        seen_files[r["file_path"]] = r["module_name"]
    file_specs = [(fp, mod, args.workers_per_file) for fp, mod in sorted(seen_files.items())]
    pool = MultiFileVerifierPool(
        workdir=args.paper_dir,
        worker_bin=args.worker_bin,
        file_specs=file_specs,
        extract_subgoals_first=False,
    )

    wrapped_ok = 0
    reverted = 0
    extra_verifs = 0

    try:
        for name in targets:
            rec = records[name]
            uname = rec["user_name"]
            short = name.split(".")[-1]
            orig_code = rec["best_code"]
            cand_code = wrap_decl_proof_lines(orig_code, max_len=args.max_len)

            # Verify header byte-identity
            hdr_base, _ = split_decl_header_proof(rec["baseline_code"])
            hdr_cand, body_cand = split_decl_header_proof(cand_code)
            assert hdr_base == hdr_cand, f"Header mismatch on {name}!"

            still_long = [l for l in cand_code.splitlines() if len(l) > args.max_len]
            cheat = static_anticheat_check(body_cand)

            bm = ProofMetrics(**rec["baseline_metrics"])
            cm_pre = compute_metrics(cand_code)

            # Check whether post-wrap size still strictly beats baseline
            strict_size = (cm_pre.proof_tokens < bm.proof_tokens) or (
                cm_pre.proof_lines < bm.proof_lines and cm_pre.proof_tokens <= bm.proof_tokens
            )

            if still_long or cheat or not strict_size:
                reason = (
                    f"still_long={len(still_long)}"
                    if still_long
                    else (f"cheat={cheat}" if cheat else f"no_size_gain_after_wrap (L:{bm.proof_lines}->{cm_pre.proof_lines}, T:{bm.proof_tokens}->{cm_pre.proof_tokens})")
                )
                print(f"  [REVERT] {short}: {reason}")
                rec["best_code"] = rec["baseline_code"]
                rec["best_proof"] = rec["baseline_proof"]
                rec["best_metrics"] = dict(rec["baseline_metrics"])
                rec["best_stage"] = "baseline"
                rec["best_notes"] = list(rec.get("best_notes") or []) + [f"Reverted in Stage 3 style wrap ({reason})"]
                reverted += 1
                continue

            # Re-verify median-of-3 heartbeats in kernel worker
            vr, med_hb, med_ms = pool.measure_median_heartbeats(uname, cand_code, repeats=3)
            extra_verifs += 3 if vr.ok else 1

            if not vr.ok:
                err_msg = "; ".join(vr.errors[:2])
                print(f"  [WRAP-VERIFY-FAIL -> REVERT] {short}: {err_msg[:180]}")
                rec["best_code"] = rec["baseline_code"]
                rec["best_proof"] = rec["baseline_proof"]
                rec["best_metrics"] = dict(rec["baseline_metrics"])
                rec["best_stage"] = "baseline"
                rec["best_notes"] = list(rec.get("best_notes") or []) + [f"Reverted in Stage 3 style wrap (verify failed: {err_msg[:100]})"]
                reverted += 1
                continue

            cm = compute_metrics(cand_code, heartbeats=med_hb, elapsed_ms=med_ms)
            ok_pareto, p_reason = passes_pareto_gate(cm, bm, bm)
            if not ok_pareto:
                print(f"  [PARETO-FAIL -> REVERT] {short}: {p_reason}")
                rec["best_code"] = rec["baseline_code"]
                rec["best_proof"] = rec["baseline_proof"]
                rec["best_metrics"] = dict(rec["baseline_metrics"])
                rec["best_stage"] = "baseline"
                rec["best_notes"] = list(rec.get("best_notes") or []) + [f"Reverted in Stage 3 style wrap ({p_reason})"]
                reverted += 1
                continue

            rec["best_code"] = cand_code
            rec["best_proof"] = body_cand
            rec["best_metrics"] = cm.__dict__
            rec["final_axioms"] = vr.axioms
            rec["best_notes"] = list(rec.get("best_notes") or []) + ["style-wrapped <=100c"]
            wrapped_ok += 1
            print(
                f"  [WRAPPED OK] {short}: L:{bm.proof_lines}->{cm.proof_lines} "
                f"T:{bm.proof_tokens}->{cm.proof_tokens} HB:{bm.heartbeats}->{cm.heartbeats} "
                f"max_line={max(len(l) for l in cand_code.splitlines())}"
            )
    finally:
        pool.close()

    # Recompute summary totals accurately
    base_lines = sum(records[n]["baseline_metrics"]["proof_lines"] for n in ordered)
    final_lines = sum(records[n]["best_metrics"]["proof_lines"] for n in ordered)
    base_toks = sum(records[n]["baseline_metrics"]["proof_tokens"] for n in ordered)
    final_toks = sum(records[n]["best_metrics"]["proof_tokens"] for n in ordered)
    compressed_count = sum(1 for n in ordered if records[n]["best_stage"] != "baseline")

    stage_counts = {}
    for n in ordered:
        st = records[n]["best_stage"]
        stage_counts[st] = stage_counts.get(st, 0) + 1

    summ = data["summary"]
    summ["compressed_count"] = compressed_count
    summ["baseline_proof_lines"] = base_lines
    summ["final_proof_lines"] = final_lines
    summ["line_reduction_pct"] = round(100.0 * (base_lines - final_lines) / base_lines, 2)
    summ["baseline_proof_tokens"] = base_toks
    summ["final_proof_tokens"] = final_toks
    summ["token_reduction_pct"] = round(100.0 * (base_toks - final_toks) / base_toks, 2)
    summ["stage_counts"] = stage_counts
    summ["style_wrap_elapsed_sec"] = round(time.monotonic() - t0, 2)
    summ["style_wrap_verifs"] = extra_verifs
    summ["style_wrapped_count"] = wrapped_ok
    summ["style_reverted_count"] = reverted
    if "total_verifications" in summ:
        summ["total_verifications"] += extra_verifs

    Path(args.out_json).write_text(json.dumps(data, indent=2), encoding="utf-8")
    print(
        f"\n[StyleWrap DONE] wrapped={wrapped_ok}, reverted={reverted}, extra_verifs={extra_verifs} | "
        f"compressed={compressed_count}/{len(ordered)} | "
        f"lines {base_lines}->{final_lines} (-{summ['line_reduction_pct']}%) | "
        f"tokens {base_toks}->{final_toks} (-{summ['token_reduction_pct']}%)"
    )


if __name__ == "__main__":
    main()
