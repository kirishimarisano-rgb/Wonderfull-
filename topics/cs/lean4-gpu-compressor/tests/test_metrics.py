"""Unit tests for Lean 4 lexical tokenizer, header/proof splitter, anti-cheat filter, and Pareto judge."""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))

from metrics import (
    ProofMetrics,
    count_lean_tokens,
    count_non_comment_lines,
    passes_pareto_gate,
    split_decl_header_proof,
    static_anticheat_check,
    strip_lean_comments,
)


class TestMetrics(unittest.TestCase):
    def test_strip_nested_comments(self):
        src = "theorem foo : True := by\n  /- outer /- nested -/ comment -/\n  -- line comment\n  trivial\n"
        stripped = strip_lean_comments(src)
        self.assertNotIn("nested", stripped)
        self.assertNotIn("line comment", stripped)
        self.assertEqual(count_non_comment_lines(src), 2)

    def test_split_decl_header_proof(self):
        src = "theorem bar (x : ℕ) (h : x = 0) : x + 0 = 0 := by\n  have : (1 : ℕ) := 1\n  omega"
        hdr, proof = split_decl_header_proof(src)
        self.assertTrue(hdr.endswith(":="))
        self.assertIn("theorem bar (x : ℕ)", hdr)
        self.assertTrue(proof.strip().startswith("by"))

    def test_anticheat(self):
        self.assertIsNotNone(static_anticheat_check(" by sorry"))
        self.assertIsNotNone(static_anticheat_check(" by admit"))
        self.assertIsNotNone(static_anticheat_check(" by native_decide"))
        self.assertIsNotNone(static_anticheat_check(" by\n  set_option maxHeartbeats 0\n  omega"))
        self.assertIsNone(static_anticheat_check(" by\n  -- sorry in comment is ignored\n  omega"))

    def test_pareto_gate_rejects_semicolon_cramming_and_hb_regression(self):
        base = ProofMetrics(decl_lines=10, decl_tokens=100, proof_lines=8, proof_tokens=80, heartbeats=1000, elapsed_ms=10)
        # Strict token & line improvement within +10% HB -> accept
        good = ProofMetrics(decl_lines=6, decl_tokens=60, proof_lines=4, proof_tokens=40, heartbeats=1090, elapsed_ms=11)
        ok, _ = passes_pareto_gate(good, base, base)
        self.assertTrue(ok)
        # Semicolon cramming: fewer lines but MORE tokens -> reject
        cram = ProofMetrics(decl_lines=3, decl_tokens=105, proof_lines=1, proof_tokens=85, heartbeats=1000, elapsed_ms=10)
        ok, _ = passes_pareto_gate(cram, base, base)
        self.assertFalse(ok)
        # Heartbeats regression > +10% -> reject
        slow = ProofMetrics(decl_lines=3, decl_tokens=40, proof_lines=1, proof_tokens=20, heartbeats=1101, elapsed_ms=12)
        ok, _ = passes_pareto_gate(slow, base, base)
        self.assertFalse(ok)

    def test_unicode_tokens(self):
        toks = count_lean_tokens("∑ k ∈ Finset.range p, w ^ (k + 1) = ∑ k ∈ Finset.range p, w ^ k")
        self.assertGreater(toks, 15)


if __name__ == "__main__":
    unittest.main()
