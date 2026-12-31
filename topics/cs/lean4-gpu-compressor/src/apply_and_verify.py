"""Stage 3: Apply compressed proofs, generate unified patches, and run independent end-to-end verification."""

from __future__ import annotations

import argparse
import difflib
import json
import os
import subprocess
import time
from typing import Any, Dict, List, Tuple

from metrics import (
    compute_metrics,
    discover_paper_files,
    passes_pareto_gate,
    split_decl_header_proof,
    static_anticheat_check,
)


def apply_compressed_to_files(
    paper_dir: str,
    final_json_path: str,
    patch_out_dir: str,
    compressed_files_out_dir: str,
    write_in_place: bool = True,
) -> Dict[str, Any]:
    os.makedirs(patch_out_dir, exist_ok=True)
    os.makedirs(compressed_files_out_dir, exist_ok=True)

    with open(final_json_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    ordered_decls: List[str] = data["ordered_decls"]
    records: Dict[str, Dict[str, Any]] = data["records"]

    # Group declarations by file_path
    by_file: Dict[str, List[Dict[str, Any]]] = {}
    for u in ordered_decls:
        rec = records[u]
        by_file.setdefault(rec["file_path"], []).append(rec)

    signature_audit: List[Dict[str, Any]] = []
    patch_files: List[str] = []

    for fp, recs in by_file.items():
        abs_fp = os.path.join(paper_dir, fp)
        orig_bytes = open(abs_fp, "rb").read()
        orig_text = orig_bytes.decode("utf-8")

        # Sort bottom-to-top by byte offset so replacements never shift earlier offsets
        recs_sorted = sorted(recs, key=lambda r: -r["start_byte"])
        patched_bytes = bytearray(orig_bytes)

        for rec in recs_sorted:
            uname = rec["user_name"]
            sb, eb = rec["start_byte"], rec["end_byte"]
            orig_slice = orig_bytes[sb:eb].decode("utf-8")
            orig_hdr, _ = split_decl_header_proof(orig_slice)
            best_code = rec["best_code"]
            best_hdr, best_proof = split_decl_header_proof(best_code)

            # RED LINE 1: Byte-identical declaration header check
            if orig_hdr != best_hdr:
                raise AssertionError(f"HEADER MISMATCH on {uname}!\nORIG: {orig_hdr}\nBEST: {best_hdr}")
            # RED LINE 2: Static zero-sorry/admit/native_decide check
            cheat = static_anticheat_check(best_proof)
            if cheat is not None:
                raise AssertionError(f"ANTI-CHEAT FAILED on {uname}: {cheat}")

            signature_audit.append({
                "user_name": uname,
                "file_path": fp,
                "header_byte_identical": True,
                "modified": best_code != orig_slice,
                "stage": rec["best_stage"],
            })
            if best_code != orig_slice:
                patched_bytes[sb:eb] = best_code.encode("utf-8")

        new_text = bytes(patched_bytes).decode("utf-8")
        # Save compressed file snapshot
        base_fn = os.path.basename(fp)
        with open(os.path.join(compressed_files_out_dir, base_fn), "w", encoding="utf-8", newline="\n") as f:
            f.write(new_text)

        # Save unified diff patch
        diff_lines = list(
            difflib.unified_diff(
                orig_text.splitlines(keepends=True),
                new_text.splitlines(keepends=True),
                fromfile=f"a/{fp}",
                tofile=f"b/{fp}",
            )
        )
        patch_path = os.path.join(patch_out_dir, base_fn.replace(".lean", ".patch"))
        with open(patch_path, "w", encoding="utf-8", newline="\n") as f:
            f.writelines(diff_lines)
        patch_files.append(patch_path)

        if write_in_place:
            with open(abs_fp, "wb") as f:
                f.write(bytes(patched_bytes))

    # Also write a single combined git-compatible patch
    paper_slug = os.path.basename(os.path.normpath(paper_dir)).replace(".", "_")
    combined_patch = os.path.join(patch_out_dir, f"arxiv_{paper_slug}_compressed.patch")
    with open(combined_patch, "w", encoding="utf-8", newline="\n") as out_f:
        for pf in patch_files:
            out_f.write(open(pf, "r", encoding="utf-8").read())

    return {
        "files_patched": list(by_file.keys()),
        "declarations_checked": len(signature_audit),
        "declarations_modified": sum(1 for x in signature_audit if x["modified"]),
        "all_headers_byte_identical": all(x["header_byte_identical"] for x in signature_audit),
        "combined_patch": combined_patch,
        "ordered_decls": ordered_decls,
        "records": records,
    }


def run_cmd(cmd: List[str], cwd: str) -> Tuple[int, str, str, float]:
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt


def run_independent_audit(
    paper_dir: str,
    final_json_path: str,
    patch_out_dir: str,
    compressed_files_out_dir: str,
    audit_out_json: str,
) -> Dict[str, Any]:
    print("[Stage 3] Applying compressed proofs and verifying byte-identical headers...")
    apply_res = apply_compressed_to_files(
        paper_dir=paper_dir,
        final_json_path=final_json_path,
        patch_out_dir=patch_out_dir,
        compressed_files_out_dir=compressed_files_out_dir,
        write_in_place=True,
    )
    print(f"[Stage 3] Patched {apply_res['declarations_modified']}/{apply_res['declarations_checked']} declarations; all headers byte-identical={apply_res['all_headers_byte_identical']}.")

    ordered_decls = apply_res.pop("ordered_decls", [])
    records = apply_res.pop("records", {})
    discovered = discover_paper_files(paper_dir)
    mod_names = [mod for _, mod in discovered]

    # Ensure no `def` or non-theorem lines were touched by verifying full lake build
    checks: Dict[str, Any] = {"apply": apply_res, "modules": mod_names, "commands": {}}

    # 1. Clean rebuild of all discovered local paper modules via `lake build`
    for rel_fp, _ in discovered:
        stem = rel_fp[: -len(".lean")]
        for ext in [".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".c", ".trace"]:
            p = os.path.join(paper_dir, ".lake", "build", "lib", "lean", stem + ext)
            if os.path.exists(p):
                os.remove(p)

    cmds = [
        ("lake_build", ["lake", "build"]),
        ("lake_axioms", ["lake", "exe", "axioms", "--root", "Papers"]),
        ("lake_module_system", ["lake", "exe", "module-system"] + mod_names),
        ("lake_runLinter", ["lake", "exe", "runLinter", "--no-build"] + mod_names),
    ]

    allowed_foundational = {"propext", "Classical.choice", "Quot.sound"}
    all_passed = True
    for name, cmd in cmds:
        print(f"[Stage 3] Running {name}: {' '.join(cmd)}")
        rc, out, err, dt = run_cmd(cmd, cwd=paper_dir)
        ok = (rc == 0)
        if name == "lake_axioms" and ok:
            # Verify all reported axioms are strictly subset of standard foundational axioms (zero sorryAx/ofReduceBool)
            import re as _re
            m_ax = _re.search(r"axioms-used:\s*(\[[^\]]*\])", out)
            if m_ax:
                used_ax = set(json.loads(m_ax.group(1)))
                ok = used_ax.issubset(allowed_foundational) and ("sorryAx" not in used_ax)
            else:
                ok = False
        checks["commands"][name] = {
            "cmd": " ".join(cmd),
            "returncode": rc,
            "ok": ok,
            "elapsed_sec": round(dt, 2),
            "stdout": out.strip(),
            "stderr": err.strip(),
        }
        print(f"  -> {name}: ok={ok} (rc={rc}, {dt:.2f}s)")
        if out.strip():
            print("     " + out.strip().replace("\n", "\n     ")[:600])
        if not ok:
            all_passed = False
            if err.strip():
                print("     STDERR: " + err.strip()[:600])

    # 2. Verify via explicit `#print axioms` on top-10 longest public theorems in the paper
    print("[Stage 3] Running explicit `#print axioms` check on key public theorems...")
    pub_decls = [
        u for u in ordered_decls
        if not records[u].get("is_private", False)
    ]
    pub_decls.sort(key=lambda u: -records[u]["baseline_metrics"]["proof_tokens"])
    probe_decls = pub_decls[:10]
    probe_lines = [f"import {m}" for m in mod_names] + [f"#print axioms {u}" for u in probe_decls]
    probe_lean = "\n".join(probe_lines) + "\n"
    probe_path = os.path.join(paper_dir, "_audit_axioms_probe.lean")
    with open(probe_path, "w", encoding="utf-8") as f:
        f.write(probe_lean)
    try:
        rc, out, err, dt = run_cmd(["lake", "env", "lean", probe_path], cwd=paper_dir)
    finally:
        if os.path.exists(probe_path):
            os.remove(probe_path)
    ax_ok = (rc == 0) and ("sorryAx" not in out) and ("ofReduceBool" not in out) and ("trustCompiler" not in out)
    checks["commands"]["print_axioms"] = {
        "cmd": "lake env lean <print_axioms_probe>",
        "returncode": rc,
        "ok": ax_ok,
        "elapsed_sec": round(dt, 2),
        "stdout": out.strip(),
        "stderr": err.strip(),
    }
    if not ax_ok:
        all_passed = False
    print(f"  -> print_axioms: ok={ax_ok} ({dt:.2f}s)\n{out.strip()}")

    checks["all_passed"] = all_passed
    with open(audit_out_json, "w", encoding="utf-8") as f:
        json.dump(checks, f, indent=2, ensure_ascii=False)
    if not all_passed:
        raise RuntimeError("Stage 3 independent verification FAILED! See audit JSON for details.")
    print("[Stage 3] ALL INDEPENDENT END-TO-END VERIFICATION CHECKS PASSED!")
    return checks


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--final-json", required=True)
    ap.add_argument("--patch-dir", required=True)
    ap.add_argument("--compressed-dir", required=True)
    ap.add_argument("--audit-json", required=True)
    args = ap.parse_args()
    run_independent_audit(
        paper_dir=args.paper_dir,
        final_json_path=args.final_json,
        patch_out_dir=args.patch_dir,
        compressed_files_out_dir=args.compressed_dir,
        audit_out_json=args.audit_json,
    )


if __name__ == "__main__":
    main()
