"""Lightweight local TF-IDF/BM25 retriever for Mathlib 4.36.0 & paper-local declarations."""

from __future__ import annotations

import math
import os
import re
from collections import Counter
from typing import Dict, List, Tuple


def _tok(text: str) -> List[str]:
    return re.findall(r"[A-Za-z_][A-Za-z0-9_']*", text.lower())


def parse_lean_declarations_from_file(path: str, max_sig_chars: int = 320) -> List[Tuple[str, str]]:
    """Extract `(name, compact_signature)` pairs from a `.lean` source file."""
    if not os.path.exists(path):
        return []
    try:
        text = open(path, "r", encoding="utf-8", errors="ignore").read()
    except OSError:
        return []
    results: List[Tuple[str, str]] = []
    # Track current namespace
    ns_stack: List[str] = []
    lines = text.splitlines()
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            i += 1
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
        if m_end and ns_stack:
            ns_stack.pop()
            i += 1
            continue
        m_decl = re.match(
            r"^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s+)*(?:theorem|lemma|def)\s+([A-Za-z0-9_.']+)(.*)",
            line,
        )
        if m_decl:
            short_name = m_decl.group(1)
            full_name = ".".join(ns_stack + [short_name]) if ns_stack else short_name
            buf = [line.strip()]
            j = i + 1
            while j < n and ":=" not in buf[-1] and len(" ".join(buf)) < max_sig_chars and j - i < 8:
                s = lines[j].strip()
                if not s or s.startswith("--") or s.startswith("/-"):
                    break
                buf.append(s)
                j += 1
            sig = " ".join(buf)
            if ":=" in sig:
                sig = sig.split(":=", 1)[0].strip()
            if len(sig) > max_sig_chars:
                sig = sig[:max_sig_chars] + "..."
            results.append((full_name, sig))
            i = j
            continue
        i += 1
    return results


class LocalLemmaRetriever:
    """BM25 retriever over imported Mathlib `.lean` modules and paper-local declarations."""

    def __init__(self) -> None:
        self.docs: List[Tuple[str, str]] = []  # (name, sig)
        self.doc_tfs: List[Counter] = []
        self.doc_lens: List[int] = []
        self.df: Counter = Counter()
        self.avgdl: float = 1.0

    def index_mathlib_imports(self, paper_dir: str, lean_files: List[str]) -> int:
        mathlib_root = os.path.join(paper_dir, ".lake", "packages", "mathlib")
        import_mods = set()
        for lf in lean_files:
            full = os.path.join(paper_dir, lf)
            if not os.path.exists(full):
                continue
            for line in open(full, "r", encoding="utf-8"):
                m = re.match(r"^(?:public\s+)?import\s+(Mathlib\.[A-Za-z0-9_.]+)", line.strip())
                if m:
                    import_mods.add(m.group(1))
        # Also include sibling files in the same Mathlib directories for high recall
        candidate_paths = set()
        for mod in import_mods:
            rel = mod.replace(".", os.sep) + ".lean"
            p = os.path.join(mathlib_root, rel)
            if os.path.exists(p):
                candidate_paths.add(p)
                parent = os.path.dirname(p)
                if os.path.isdir(parent):
                    for fn in os.listdir(parent):
                        if fn.endswith(".lean"):
                            candidate_paths.add(os.path.join(parent, fn))

        seen_names = {name for name, _ in self.docs}
        for p in sorted(candidate_paths):
            for name, sig in parse_lean_declarations_from_file(p):
                if name not in seen_names:
                    seen_names.add(name)
                    self.add_doc(name, sig)
        self.finalize()
        return len(self.docs)

    def index_paper_modules(self, paper_dir: str, lean_files: List[str]) -> int:
        """Index paper-local declarations (public & private lemmas/defs) for Stage 2 subgoal retrieval."""
        seen_names = {name for name, _ in self.docs}
        for lf in lean_files:
            full = os.path.join(paper_dir, lf)
            for name, sig in parse_lean_declarations_from_file(full, max_sig_chars=280):
                if name not in seen_names:
                    seen_names.add(name)
                    self.add_doc(name, sig)
        self.finalize()
        return len(self.docs)

    def query_for_subgoal(
        self,
        decl_header: str,
        goal_before: str,
        subblock_src: str,
        top_k: int = 8,
        exclude_names: set[str] | None = None,
    ) -> List[Tuple[str, str]]:
        """Retrieve relevant Mathlib 4.36.0 & paper-local lemma signatures for a Stage 2 subgoal."""
        query_text = f"{goal_before}\n{subblock_src}\n{decl_header}"
        return self.query(query_text, top_k=top_k, exclude_names=exclude_names)

    def add_doc(self, name: str, sig: str) -> None:
        toks = _tok(name.replace(".", " ")) * 2 + _tok(sig)
        tf = Counter(toks)
        self.docs.append((name, sig))
        self.doc_tfs.append(tf)
        self.doc_lens.append(len(toks))
        for t in tf:
            self.df[t] += 1

    def finalize(self) -> None:
        if self.doc_lens:
            self.avgdl = sum(self.doc_lens) / len(self.doc_lens)

    def query(self, text: str, top_k: int = 12, exclude_names: set[str] | None = None) -> List[Tuple[str, str]]:
        if not self.docs:
            return []
        qtoks = _tok(text)
        if not qtoks:
            return []
        N = len(self.docs)
        k1, b = 1.5, 0.75
        scores: List[Tuple[float, int]] = []
        qset = set(qtoks)
        for idx, tf in enumerate(self.doc_tfs):
            if exclude_names and self.docs[idx][0] in exclude_names:
                continue
            dl = self.doc_lens[idx]
            s = 0.0
            for qt in qset:
                f = tf.get(qt, 0)
                if f == 0:
                    continue
                df = self.df[qt]
                idf = math.log(1.0 + (N - df + 0.5) / (df + 0.5))
                s += idf * (f * (k1 + 1.0)) / (f + k1 * (1.0 - b + b * dl / self.avgdl))
            if s > 0.0:
                scores.append((s, idx))
        scores.sort(key=lambda x: x[0], reverse=True)
        return [self.docs[idx] for _, idx in scores[:top_k]]
