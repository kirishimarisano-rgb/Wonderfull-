"""Unit tests for Lean 4 lexical tokenizer, header/proof splitter, anti-cheat filter,
Pareto judge, Engine v2 dynamic routing, Mathlib style gate, and helper-lemma net accounting."""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))

from metrics import (
    ProofMetrics,
    check_mathlib_style,
    compute_net_accounting,
    count_lean_tokens,
    count_non_comment_lines,
    discover_paper_files,
    passes_pareto_gate,
    route_declaration,
    split_decl_header_proof,
    static_anticheat_check,
    strip_lean_comments,
)
from retriever import LocalLemmaRetriever
from stage3_style_wrap import wrap_decl_proof_lines


class TestMetricsAndEngineV2(unittest.TestCase):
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
        good = ProofMetrics(decl_lines=6, decl_tokens=60, proof_lines=4, proof_tokens=40, heartbeats=1090, elapsed_ms=11)
        ok, _ = passes_pareto_gate(good, base, base)
        self.assertTrue(ok)
        cram = ProofMetrics(decl_lines=3, decl_tokens=105, proof_lines=1, proof_tokens=85, heartbeats=1000, elapsed_ms=10)
        ok, _ = passes_pareto_gate(cram, base, base)
        self.assertFalse(ok)
        slow = ProofMetrics(decl_lines=3, decl_tokens=40, proof_lines=1, proof_tokens=20, heartbeats=1101, elapsed_ms=12)
        ok, _ = passes_pareto_gate(slow, base, base)
        self.assertFalse(ok)

    def test_unicode_tokens(self):
        toks = count_lean_tokens("∑ k ∈ Finset.range p, w ^ (k + 1) = ∑ k ∈ Finset.range p, w ^ k")
        self.assertGreater(toks, 15)

    def test_v2_dynamic_routing(self):
        # Trivial 1-token `rfl` lemma skipped
        self.assertEqual(route_declaration(proof_lines=1, proof_tokens=1), "skip_trivial")
        self.assertEqual(route_declaration(proof_lines=2, proof_tokens=5), "skip_trivial")
        # Short proofs <= 20 lines eligible for Stage 1 whole + Stage 2 subgoal
        self.assertEqual(route_declaration(proof_lines=8, proof_tokens=60), "stage1_whole_and_stage2")
        self.assertEqual(route_declaration(proof_lines=20, proof_tokens=200), "stage1_whole_and_stage2")
        # Medium/long proofs > 20 lines skip Stage 1 whole -> Stage 2 subgoal-only
        self.assertEqual(route_declaration(proof_lines=21, proof_tokens=210), "stage2_subgoal_only")
        self.assertEqual(route_declaration(proof_lines=75, proof_tokens=1000), "stage2_subgoal_only")

    def test_v2_mathlib_style_gate_and_wrap(self):
        long_decl = (
            "theorem demo (a b c d : ℕ) : a + b + c + d = d + c + b + a := by\n"
            "  have hlong : a + b + c + d = d + c + b + a := by rw [add_comm, add_assoc, add_left_comm, add_comm c d]; ring\n"
            "  exact hlong"
        )
        # Exceeds 100 chars -> rejected by built-in style gate
        err = check_mathlib_style(long_decl, max_line_len=100)
        self.assertIsNotNone(err)
        self.assertIn("100", err)

        # Auto-wrap brings all lines <= 100 chars with identical header and <= tokens
        wrapped = wrap_decl_proof_lines(long_decl, max_len=100)
        self.assertIsNone(check_mathlib_style(wrapped, max_line_len=100))
        self.assertEqual(split_decl_header_proof(long_decl)[0], split_decl_header_proof(wrapped)[0])
        self.assertLessEqual(count_lean_tokens(wrapped), count_lean_tokens(long_decl))

        # Unused `iff_true` inside `simp [...]` -> caught
        bad_simp = "theorem demo2 : True := by\n  simp [iff_true]"
        self.assertIsNotNone(check_mathlib_style(bad_simp))

        # Non-terminal bare `simp` -> caught
        non_term = "theorem demo3 (x : ℕ) : x = x := by\n  simp\n  rfl"
        self.assertIsNotNone(check_mathlib_style(non_term))

    def test_helper_lemma_net_accounting_prevents_gaming(self):
        # Suppose moving 30 tokens out of a theorem into a 40-token private helper lemma
        recs = {
            "t1": {
                "baseline_metrics": {"proof_lines": 20, "proof_tokens": 100},
                "best_metrics": {"proof_lines": 12, "proof_tokens": 70},
            }
        }
        fake_helper = (
            "private lemma h_helper (a b c d : ℕ) (h1 : a = b) (h2 : c = d) :\n"
            "    a + c = b + d ∧ a * c = b * d ∧ a + b + c + d = b + a + d + c := by\n"
            "  subst h1; subst h2; exact ⟨rfl, rfl, by ring⟩"
        )
        acc = compute_net_accounting(recs, helper_codes=[fake_helper])
        # Helper has > 30 tokens so net tokens actually INCREASED -> strict_net_improvement must be False!
        self.assertGreater(acc["helper_tokens"], 30)
        self.assertGreater(acc["net_tokens_delta"], 0)
        self.assertFalse(acc["strict_net_improvement"])

        # Genuine reduction across two theorems sharing a tiny 18-token helper -> strict_net_improvement True!
        recs_shared = {
            "t1": {
                "baseline_metrics": {"proof_lines": 20, "proof_tokens": 120},
                "best_metrics": {"proof_lines": 10, "proof_tokens": 60},
            },
            "t2": {
                "baseline_metrics": {"proof_lines": 20, "proof_tokens": 120},
                "best_metrics": {"proof_lines": 10, "proof_tokens": 60},
            },
        }
        small_helper = "private lemma tiny (x : ℕ) : x + 0 = x := add_zero x"
        acc_ok = compute_net_accounting(recs_shared, helper_codes=[small_helper])
        self.assertTrue(acc_ok["strict_net_improvement"])
        self.assertLess(acc_ok["net_tokens_delta"], -90)

    def test_v2_subgoal_retriever(self):
        ret = LocalLemmaRetriever()
        ret.add_doc("legendreSym.eq_pow", "theorem legendreSym.eq_pow (p : ℕ) [Fact p.Prime] (a : ℤ) : (legendreSym p a : ZMod p) = a ^ (p / 2)")
        ret.add_doc("Matrix.det_permute", "theorem Matrix.det_permute (σ : Equiv.Perm n) (M : Matrix n n R) : (M.submatrix σ id).det = σ.sign * M.det")
        ret.add_doc("Int.eq_zero_of_abs_lt_dvd", "theorem Int.eq_zero_of_abs_lt_dvd {a b : ℤ} (h : a ∣ b) (hlt : |b| < |a|) : b = 0")
        ret.finalize()
        hits = ret.query_for_subgoal(
            "private lemma legendreSym_of_generator",
            "⊢ legendreSym p (g.val.val : ℤ) = -1",
            "have hpow : g ^ (p / 2) = 1",
            top_k=2,
        )
        self.assertTrue(len(hits) >= 1)
        self.assertEqual(hits[0][0], "legendreSym.eq_pow")

    def test_discover_paper_files_topological_order(self):
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            pdir = os.path.join(td, "Papers", "arxiv_9999_00001")
            os.makedirs(pdir)
            with open(os.path.join(pdir, "Main.lean"), "w", encoding="utf-8") as f:
                f.write("import Papers.arxiv_9999_00001.Mid\n")
            with open(os.path.join(pdir, "Mid.lean"), "w", encoding="utf-8") as f:
                f.write("public import Papers.arxiv_9999_00001.Defs\n")
            with open(os.path.join(pdir, "Defs.lean"), "w", encoding="utf-8") as f:
                f.write("import Mathlib\n")
            ordered = discover_paper_files(td)
            self.assertEqual(
                [m for _, m in ordered],
                [
                    "Papers.arxiv_9999_00001.Defs",
                    "Papers.arxiv_9999_00001.Mid",
                    "Papers.arxiv_9999_00001.Main",
                ],
            )

    def test_style_gate_ignores_immutable_header_long_lines(self):
        hdr_long = "theorem t " + ("(x : ℕ) " * 14) + ":\n    True := by\n  trivial"
        self.assertIsNone(check_mathlib_style(hdr_long, max_line_len=100))

    def test_split_decl_header_with_let_in_type(self):
        src = "theorem foo (n : ℕ) :\n    let a := n + 1\n    let b := a * 2\n    b = 2 * n + 2 := by\n  omega"
        hdr, proof = split_decl_header_proof(src)
        self.assertIn("b = 2 * n + 2 :=", hdr)
        self.assertEqual(proof.strip(), "by\n  omega")


if __name__ == "__main__":
    unittest.main()
