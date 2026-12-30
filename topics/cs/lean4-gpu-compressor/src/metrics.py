"""Lean 4 lexical metrics, declaration header/proof splitting, anti-cheat checks, and Pareto judge."""

from __future__ import annotations

import os
import re
from dataclasses import dataclass
from typing import List, Optional, Tuple

FORBIDDEN_TOKENS = {
    "sorry",
    "admit",
    "native_decide",
    "sorryAx",
    "unsafe",
    "implemented_by",
    "axiom",
    "opaque",
    "set_option",
    "local_instance",
}

# Lean 4 multi-char operators & punctuation (longest first)
_MULTI_OPS = (
    ":=", "=>", "->", "<-", "↦", "↔", "≤", "≥", "≠", "∣", "⧸", "×ˢ", "∈", "∉",
    "⊆", "∪", "∩", "∑", "∏", "∀", "∃", "¬", "∧", "∨", "⟨", "⟩", "«", "»", "✝",
    "·", "⊢", "⁻¹", "ᵀ", "ˣ", "→*", "→+*", "→+*", "→ₐ", "→ₗ", "≃", "≡", "⋆",
    "<;>", "::", "..", "||", "&&", "==", "!=", "<=", ">=", "++", "**",
)


def strip_lean_comments(code: str) -> str:
    """Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments while preserving strings & newlines."""
    out = []
    i = 0
    n = len(code)
    block_depth = 0
    in_str = False
    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            # Line comment until newline
            while i < n and code[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def tokenize_lean(code: str) -> list[str]:
    """Tokenize Lean 4 source (comments stripped) into lexical tokens."""
    stripped = strip_lean_comments(code)
    tokens: list[str] = []
    i = 0
    n = len(stripped)
    while i < n:
        ch = stripped[i]
        if ch.isspace():
            i += 1
            continue
        # String literal
        if ch == '"':
            j = i + 1
            while j < n:
                if stripped[j] == "\\" and j + 1 < n:
                    j += 2
                elif stripped[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            tokens.append(stripped[i:j])
            i = j
            continue
        # Guillemet identifier «...»
        if ch == "«":
            j = stripped.find("»", i + 1)
            if j != -1:
                tokens.append(stripped[i : j + 1])
                i = j + 1
                continue
        # Multi-character operators
        matched_op = None
        for op in _MULTI_OPS:
            if stripped.startswith(op, i):
                matched_op = op
                break
        if matched_op is not None:
            tokens.append(matched_op)
            i += len(matched_op)
            continue
        # Numeric literal
        if ch.isdigit():
            j = i + 1
            while j < n and (stripped[j].isalnum() or stripped[j] == "_"):
                j += 1
            tokens.append(stripped[i:j])
            i = j
            continue
        # Identifier / keyword (incl. prime ', underscore, Unicode Greek/math letters like ζ, Φ, φ, ℕ, ℤ, ℂ, ℝ)
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (stripped[j].isalnum() or stripped[j] in "_'!?"):
                j += 1
            tokens.append(stripped[i:j])
            i = j
            continue
        # Single punctuation / symbol
        tokens.append(ch)
        i += 1
    return tokens


def count_non_comment_lines(code: str) -> int:
    """Count lines that contain at least one non-whitespace non-comment character."""
    stripped = strip_lean_comments(code)
    return sum(1 for line in stripped.splitlines() if line.strip())


def count_lean_tokens(code: str) -> int:
    """Count Lean 4 lexical tokens (comments and whitespace excluded)."""
    return len(tokenize_lean(code))


def split_decl_header_proof(decl_src: str) -> Tuple[str, str]:
    """
    Split a Lean 4 theorem/lemma declaration into `(header_with_assign, proof_body)`
    at the top-level `:=` token (outside comments, strings, and bracketed binders).
    """
    n = len(decl_src)
    i = 0
    block_depth = 0
    in_str = False
    paren = 0
    brack = 0
    brace = 0
    while i < n:
        ch = decl_src[i]
        nxt = decl_src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and decl_src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "(":
            paren += 1
            i += 1
        elif ch == ")":
            paren = max(0, paren - 1)
            i += 1
        elif ch == "[":
            brack += 1
            i += 1
        elif ch == "]":
            brack = max(0, brack - 1)
            i += 1
        elif ch == "{":
            brace += 1
            i += 1
        elif ch == "}":
            brace = max(0, brace - 1)
            i += 1
        elif ch == ":" and nxt == "=" and paren == 0 and brack == 0 and brace == 0:
            # Skip `let ... := ...` bindings appearing inside a theorem's type signature
            if re.search(r"(?:^|\n|;)\s*(?:let|set)\b[^\n;]*$", decl_src[:i]):
                i += 2
                continue
            return decl_src[: i + 2], decl_src[i + 2 :]
        else:
            i += 1
    raise ValueError(f"Could not find top-level `:=` in declaration:\n{decl_src[:200]}")


def static_anticheat_check(proof_body: str, max_line_len: Optional[int] = None) -> Optional[str]:
    """Return an error string if the candidate proof body uses forbidden cheat constructs."""
    toks = tokenize_lean(proof_body)
    for t in toks:
        if t in FORBIDDEN_TOKENS:
            return f"Forbidden token `{t}` detected in candidate proof"
    # Also guard against `Decidable.decide` smuggling via native_decide or `by_contra` + sorry
    stripped = strip_lean_comments(proof_body)
    if re.search(r"\b(sorry|admit|native_decide|sorryAx)\b", stripped):
        return "Forbidden keyword matched by regex"
    if max_line_len is not None:
        line_err = check_max_line_length(proof_body, max_len=max_line_len)
        if line_err is not None:
            return line_err
    return None


def check_max_line_length(code: str, max_len: int = 100) -> Optional[str]:
    """Enforce Mathlib's `linter.style.longLine` limit (default 100 chars per line)."""
    for idx, line in enumerate(code.splitlines(), 1):
        if len(line) > max_len:
            return f"Line {idx} exceeds {max_len}-character Mathlib limit ({len(line)} chars)"
    return None


def check_mathlib_style(full_decl_code: str, max_line_len: int = 100) -> Optional[str]:
    """
    Built-in v2 pre-acceptance style & `mathlibStandardSet` linter gate.
    Catches file-level / style issues BEFORE kernel verification or Pareto scoring:
    1. `linter.style.longLine`: every proof line (including the `:=` line) <= `max_line_len` (default 100 chars).
       Lines strictly inside the immutable upstream header are skipped so valid compressions
       aren't rejected over upstream header lines.
    2. Trailing whitespace in proof lines.
    3. Common `linter.unusedSimpArgs` / syntax traps (`iff_true` inside `simp [...]`, empty `;`).
    4. Non-terminal bare `simp` (heuristic guard for `linter.flexible`).
    """
    try:
        header, proof = split_decl_header_proof(full_decl_code)
        hdr_prefix_lines = max(0, header.count("\n"))
    except ValueError:
        hdr_prefix_lines = 0
        proof = full_decl_code

    raw_lines = full_decl_code.splitlines()
    for idx, raw_line in enumerate(raw_lines, 1):
        if idx <= hdr_prefix_lines:
            continue
        if len(raw_line) > max_line_len:
            return f"Line {idx} exceeds {max_line_len}-character Mathlib limit ({len(raw_line)} chars)"
        if raw_line.endswith(" ") or raw_line.endswith("\t"):
            return f"Line {idx} has trailing whitespace"

    stripped = strip_lean_comments(proof)
    lines = stripped.splitlines()
    for idx, line in enumerate(lines, 1):
        if re.search(r"\bsimp\s*\[[^\]]*\biff_true\b", line):
            return f"Line {idx}: redundant `iff_true` inside `simp [...]` (`linter.unusedSimpArgs`)"
        if re.search(r"\bby\s*;", line):
            return f"Line {idx}: stray semicolon immediately after `by`"
        # Heuristic non-terminal bare `simp` check (a bare `simp` followed by another tactic at same indent)
        m_simp = re.match(r"^(\s*)simp(?:\s+\[[^\]]*\])?\s*$", line)
        if m_simp and idx < len(lines):
            ind = len(m_simp.group(1))
            for nxt in lines[idx:]:
                if not nxt.strip():
                    continue
                nxt_ind = len(nxt) - len(nxt.lstrip(" "))
                nxt_s = nxt.strip()
                if nxt_ind == ind and not nxt_s.startswith(("·", "|", "case ")):
                    return f"Line {idx}: non-terminal `simp` (violates `linter.flexible`; use `simp only [...]`)"
                break
    return None


def route_declaration(
    proof_lines: int,
    proof_tokens: int,
    short_line_threshold: int = 20,
    min_nontrivial_tokens: int = 6,
) -> str:
    """
    Engine v2 dynamic proof router (grounded in L4 empirical findings):
    - Trivial term/`rfl` proofs (< 6 tokens): skip neural GPU sampling.
    - Short proofs (<= `short_line_threshold`, default 20 lines): eligible for lightweight
      Stage 1 whole-theorem sampling + Stage 2 subgoal slicing/feedback.
    - Medium/long proofs (> `short_line_threshold`): skip whole-theorem neural sampling
      and focus 100% of GPU budget on Stage 2 InfoTree subgoal slicing + error feedback.
    """
    if proof_tokens < min_nontrivial_tokens:
        return "skip_trivial"
    if proof_lines <= short_line_threshold:
        return "stage1_whole_and_stage2"
    return "stage2_subgoal_only"


def compute_net_accounting(
    records: dict,
    helper_codes: Optional[list[str]] = None,
) -> dict:
    """
    Honest whole-paper net accounting including ALL lines and Lean lexical tokens of any
    newly added `private lemma` helper declarations (prevents metric gaming by moving code
    out of target theorems into uncounted helpers).
    """
    helper_codes = helper_codes or []
    base_lines = sum(r["baseline_metrics"]["proof_lines"] for r in records.values())
    final_proof_lines = sum(r["best_metrics"]["proof_lines"] for r in records.values())
    base_tokens = sum(r["baseline_metrics"]["proof_tokens"] for r in records.values())
    final_proof_tokens = sum(r["best_metrics"]["proof_tokens"] for r in records.values())

    helper_lines = sum(count_non_comment_lines(h) for h in helper_codes)
    helper_tokens = sum(count_lean_tokens(h) for h in helper_codes)

    net_final_lines = final_proof_lines + helper_lines
    net_final_tokens = final_proof_tokens + helper_tokens
    net_lines_delta = net_final_lines - base_lines
    net_tokens_delta = net_final_tokens - base_tokens
    strict_net_improvement = (net_tokens_delta < 0) or (
        net_lines_delta < 0 and net_tokens_delta <= 0
    )
    return {
        "baseline_proof_lines": base_lines,
        "final_proof_lines": final_proof_lines,
        "helper_lines": helper_lines,
        "net_final_lines": net_final_lines,
        "net_lines_delta": net_lines_delta,
        "net_line_reduction_pct": round(-100.0 * net_lines_delta / max(1, base_lines), 2),
        "baseline_proof_tokens": base_tokens,
        "final_proof_tokens": final_proof_tokens,
        "helper_tokens": helper_tokens,
        "net_final_tokens": net_final_tokens,
        "net_tokens_delta": net_tokens_delta,
        "net_token_reduction_pct": round(-100.0 * net_tokens_delta / max(1, base_tokens), 2),
        "strict_net_improvement": strict_net_improvement,
    }


def discover_paper_files(paper_dir: str) -> List[Tuple[str, str]]:
    """
    Auto-discover all Lean modules under `<paper_dir>/Papers/**/*.lean` and return
    `[(rel_posix_path, module_name), ...]` in topological import order (dependencies first).
    """
    papers_root = os.path.join(paper_dir, "Papers")
    if not os.path.isdir(papers_root):
        raise FileNotFoundError(f"Expected `Papers/` directory under {paper_dir}")

    mod_to_rel: dict[str, str] = {}
    deps: dict[str, set[str]] = {}
    for root, _, files in os.walk(papers_root):
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            abs_p = os.path.join(root, fn)
            rel_p = os.path.relpath(abs_p, paper_dir).replace("\\", "/")
            mod = rel_p[: -len(".lean")].replace("/", ".")
            mod_to_rel[mod] = rel_p
            deps[mod] = set()
            with open(abs_p, "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    m = re.match(r"^(?:public\s+)?import\s+(Papers\.[A-Za-z0-9_.]+)", line.strip())
                    if m:
                        deps[mod].add(m.group(1))

    # Topological sort (Kahn's algorithm, alphabetical tie-break)
    ordered: List[str] = []
    remaining = set(mod_to_rel.keys())
    while remaining:
        ready = sorted(m for m in remaining if not (deps[m] & remaining))
        if not ready:
            # Fallback alphabetical if any cycle/unusual import
            ready = sorted(remaining)
        for m in ready:
            ordered.append(m)
            remaining.remove(m)
    return [(mod_to_rel[m], m) for m in ordered]


@dataclass
class ProofMetrics:
    decl_lines: int
    decl_tokens: int
    proof_lines: int
    proof_tokens: int
    heartbeats: int
    elapsed_ms: int


def compute_metrics(decl_src: str, heartbeats: int = 0, elapsed_ms: int = 0) -> ProofMetrics:
    _, proof = split_decl_header_proof(decl_src)
    return ProofMetrics(
        decl_lines=count_non_comment_lines(decl_src),
        decl_tokens=count_lean_tokens(decl_src),
        proof_lines=count_non_comment_lines(proof),
        proof_tokens=count_lean_tokens(proof),
        heartbeats=heartbeats,
        elapsed_ms=elapsed_ms,
    )


def passes_pareto_gate(
    cand: ProofMetrics,
    best: ProofMetrics,
    baseline: ProofMetrics,
    max_hb_ratio: float = 1.10,
) -> Tuple[bool, str]:
    """
    Stage 3 Dual-Objective Pareto Judge:
    - Heartbeats must not exceed `baseline.heartbeats * max_hb_ratio` (default +10%).
    - Size must strictly improve over `best` without token bloat:
      either `cand.proof_tokens < best.proof_tokens`,
      or (`cand.proof_lines < best.proof_lines` and `cand.proof_tokens <= best.proof_tokens`).
      (Prevents fake semicolon-cramming that increases token count.)
    """
    hb_limit = int(baseline.heartbeats * max_hb_ratio)
    strict_size = (cand.proof_tokens < best.proof_tokens) or (
        cand.proof_lines < best.proof_lines and cand.proof_tokens <= best.proof_tokens
    )
    if not strict_size:
        return False, f"no strict size reduction (tok {cand.proof_tokens} vs {best.proof_tokens}, lines {cand.proof_lines} vs {best.proof_lines})"
    # Also ensure strictly better than baseline on size
    strict_vs_base = (cand.proof_tokens < baseline.proof_tokens) or (
        cand.proof_lines < baseline.proof_lines and cand.proof_tokens <= baseline.proof_tokens
    )
    if not strict_vs_base:
        return False, "not strictly smaller than baseline"
    if cand.heartbeats > hb_limit:
        return False, f"heartbeats regression ({cand.heartbeats} > {hb_limit} = 1.10x {baseline.heartbeats})"
    return True, "accepted"
