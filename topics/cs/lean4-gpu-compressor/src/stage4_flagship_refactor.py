"""Stage 4 (Zero-GPU Flagship Structural Refactoring) for Top-6 long theorems of arxiv/2610.35990.

Applies mathematical proof-structure refactorings strictly inside the proof bodies of the 6
hardest long declarations (0 added helper lemmas, 100% byte-identical upstream declaration headers),
verifies every refactored declaration via the persistent Lean 4.36.0 CPU snapshot worker pool with
median-of-3 heartbeats, enforces `check_mathlib_style` (<=100 chars/line) and strict Pareto gating
(<= +10% heartbeats vs baseline), and records full 4-tier provenance (`stage0`, `stage1_3`, `stage4`).
"""

from __future__ import annotations

import argparse
import json
import os
import time
from pathlib import Path
from typing import Any, Dict

from metrics import (
    ProofMetrics,
    check_mathlib_style,
    compute_metrics,
    compute_net_accounting,
    passes_pareto_gate,
    split_decl_header_proof,
    static_anticheat_check,
)
from worker_pool import MultiFileVerifierPool

FILE_SPECS = [
    ("Papers/arxiv_2610_35990/Vandermonde.lean", "Papers.arxiv_2610_35990.Vandermonde", 2),
    ("Papers/arxiv_2610_35990/Zolotarev.lean", "Papers.arxiv_2610_35990.Zolotarev", 2),
    ("Papers/arxiv_2610_35990/QuadraticReciprocity.lean", "Papers.arxiv_2610_35990.QuadraticReciprocity", 2),
]

STAGE4_PROOFS: Dict[str, Dict[str, str]] = {
    "Papers.arxiv_2610_35990.sign_antiDiagReflect": {
        "note": "stage4:involution_sign_of_pow_two_eq_one",
        "proof": """ by
  have : NeZero p := ⟨hp.pos.ne'⟩
  let σ := antiDiagReflect p
  have hsq : σ ^ 2 = 1 := Equiv.Perm.ext fun i ↦ σ.left_inv i
  have hcard : Fintype.card (Function.fixedPoints σ) = 1 := by
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨0, antiDiagReflect_apply_zero⟩, fun ⟨i, hi⟩ ↦ Subtype.ext ?_⟩
    dsimp only
    by_contra hi0
    have hv : (σ i : ℕ) = i.1 := congrArg Fin.val hi
    rw [antiDiagReflect_apply_of_ne_zero hi0] at hv
    obtain ⟨k, rfl⟩ := hp
    omega
  rw [Equiv.Perm.sign_of_pow_two_eq_one hsq, Fintype.card_fin, hcard]""",
    },
    "Papers.arxiv_2610_35990.det_vandermondeRoots_sq": {
        "note": "stage4:if_congr_and_direct_det_permute",
        "proof": """ by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hmat : (vandermondeRoots p ζ)ᵀ * vandermondeRoots p ζ =
      (Matrix.diagonal fun _ : Fin p ↦ (p : ℂ)).submatrix (antiDiagReflect p) id := by
    ext i j
    rw [transpose_mul_vandermondeRoots_apply hζ, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply]
    refine if_congr ?_ rfl rfl
    by_cases hi : i = 0
    · subst hi
      simp only [Fin.val_zero, zero_add, antiDiagReflect_apply_zero, Fin.ext_iff]
      exact ⟨fun h ↦ (Nat.eq_zero_of_dvd_of_lt h j.2).symm, fun h ↦ h ▸ dvd_zero p⟩
    · rw [Fin.ext_iff, antiDiagReflect_apply_of_ne_zero hi]
      have hi0 : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hi
      constructor
      · rintro ⟨c, hc⟩
        have hc1 : c = 1 := by nlinarith [i.2, j.2]
        subst hc1
        omega
      · intro hj
        exact ⟨1, by omega⟩
  have hsq : (vandermondeRoots p ζ).det ^ 2 =
      ((vandermondeRoots p ζ)ᵀ * vandermondeRoots p ζ).det := by
    rw [sq, Matrix.det_mul, Matrix.det_transpose]
  rw [hsq, hmat, Matrix.det_permute, sign_antiDiagReflect hp, Matrix.det_diagonal]
  simp""",
    },
    "Papers.arxiv_2610_35990.legendreSym_of_generator": {
        "note": "stage4:euler_criterion_order_contradiction",
        "proof": """ by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg0 : ((g.val.val : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact g.ne_zero
  rcases legendreSym.eq_one_or_neg_one (p := p) hg0 with h1 | hm1
  · exfalso
    have hpow : g ^ (p / 2) = 1 := by
      ext
      have he := legendreSym.eq_pow p (g.val.val : ℤ)
      rw [h1, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] at he
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact he.symm
    have hdvd : p - 1 ∣ p / 2 := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    have := hp.out.two_le
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact hm1""",
    },
    "Papers.arxiv_2610_35990.int_cast_mem_ideal_span_iff_dvd": {
        "note": "stage4:cyclotomic_eq_minpoly_integrally_closed",
        "proof": """ by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  rw [Ideal.mem_span_singleton]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(k : R), by rw [hk]; push_cast; rfl⟩⟩
  rintro ⟨y, hy⟩
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
  obtain ⟨f, hf⟩ : (y : ℂ) ∈ (aeval (R := ℤ) ζ).range :=
    Algebra.adjoin_singleton_eq_range_aeval ℤ ζ ▸ y.2
  have haeval : aeval ζ (C n - C (q : ℤ) * f) = 0 := by
    have hy_coe : (n : ℂ) = (q : ℤ) * (y : ℂ) := congrArg Subtype.val hy
    change aeval ζ f = (y : ℂ) at hf
    simp [hf, hy_coe]
  obtain ⟨g, hg⟩ : cyclotomic p ℤ ∣ C n - C (q : ℤ) * f := by
    rw [cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) haeval
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hmap := congrArg (Polynomial.map φ) hg
  have hq_phi : φ (q : ℤ) = 0 := by simp [φ]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hq_phi,
    C_0, zero_mul, sub_zero] at hmap
  have hmonic : (cyclotomic p ℤ).Monic := cyclotomic.monic p ℤ
  have hg_zero : g.map φ = 0 := by
    by_contra hg_ne
    have hdeg := (hmonic.map φ).natDegree_mul' hg_ne
    rw [← hmap, natDegree_C, hmonic.natDegree_map, natDegree_cyclotomic, Nat.totient_prime hp]
      at hdeg
    have := hp.two_le
    omega
  rw [hg_zero, mul_zero, C_eq_zero] at hmap
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mp hmap""",
    },
    "Papers.arxiv_2610_35990.legendreSym_congr_detV_pow": {
        "note": "stage4:factor_d_frob_and_bezout_lincomb",
        "proof": """ by
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let I : Ideal R := Ideal.span {((q : ℤ) : R)}
  let d : R := detVInAdjoin p ζ
  let s : R := ((legendreSym p q : ℤ) : R)
  let lhs : R := s - d ^ (q - 1)
  let c : ℤ := (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) ^ p
  have hq_mod : (q : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff q p).not.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hq_mod' : ((q : ℤ) : ZMod p) ≠ 0 := by simpa using hq_mod
  have hdet_eq : detVPowInAdjoin p q ζ = s * d := by
    apply Subtype.val_injective
    push_cast [s, d]
    rw [coe_detVPowInAdjoin, coe_detVInAdjoin, det_vandermondeRoots_pow hζ q hq_mod,
      zolotarev_lemma_int hp2 hq_mod']
    simp
  have hdet_sq : d ^ 2 = (c : R) := by
    apply Subtype.val_injective
    simp [d, c, coe_detVInAdjoin, det_vandermondeRoots_sq (hp.out.odd_of_ne_two hp2) hζ]
  have hmul_c : lhs * (c : R) ∈ I := by
    have hfrob : s * d - d ^ q ∈ I := hdet_eq ▸ detVPowInAdjoin_sub_detV_pow_mem_span hp.out hζ
    have hpow : d ^ (q - 1) * d = d ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel hq.out.pos]
    have heq : lhs * (c : R) = (s * d - d ^ q) * d := by
      rw [← hdet_sq, sq, ← mul_assoc, sub_mul, hpow]
    exact heq ▸ I.mul_mem_right d hfrob
  have hcop : IsCoprime c (q : ℤ) := by
    have hpq_cop : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp.out hq.out).mpr hpq)
    have hneg1 : IsCoprime (-1 : ℤ) (q : ℤ) := ⟨-1, 0, by ring⟩
    exact IsCoprime.mul_left hneg1.pow_left hpq_cop.pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have huvR : (u : R) * (c : R) + (v : R) * ((q : ℤ) : R) = 1 := by exact_mod_cast huv
  have heq : lhs = (u : R) * (lhs * (c : R)) + (lhs * (v : R)) * ((q : ℤ) : R) := by
    linear_combination -lhs * huvR
  change lhs ∈ I
  rw [heq]
  exact I.add_mem (I.mul_mem_left _ hmul_c) (I.mul_mem_left _ (Ideal.subset_span rfl))""",
    },
    "Papers.arxiv_2610_35990.law_of_quadratic_reciprocity": {
        "note": "stage4:ideal_add_and_triangle_ineq_abs_lt_dvd",
        "proof": """ by
  let ζ : ℂ := zeta p
  have hζ : IsPrimitiveRoot ζ p := isPrimitiveRoot_zeta hp.out.ne_zero
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let I : Ideal R := Ideal.span {((q : ℤ) : R)}
  let a : ℤ := legendreSym p q
  let s : ℤ := (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4)
  let b : ℤ := s * legendreSym q p
  have hsum : ((a - b : ℤ) : R) ∈ I := by
    have hadd := I.add_mem (legendreSym_congr_detV_pow hp2 hpq hζ)
      (detV_pow_congr_legendreSym hp2 hq2 hζ)
    simpa [a, b, s, sub_add_sub_cancel] using hadd
  have hdvd : (q : ℤ) ∣ a - b := (int_cast_mem_ideal_span_iff_dvd hp.out hζ _).mp hsum
  have hq_mod : ((q : ℤ) : ZMod p) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using
      fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hp_mod : ((p : ℤ) : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using
      fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  have ha1 : |a| = 1 := by
    rcases legendreSym.eq_one_or_neg_one (p := p) hq_mod with h | h <;> simp [a, h]
  have hb1 : |b| = 1 := by
    rcases legendreSym.eq_one_or_neg_one (p := q) hp_mod with h | h <;>
      simp [b, s, h]
  have hq3 : (3 : ℤ) ≤ q := by have := hq.out.two_le; omega
  have habs : |a - b| < (q : ℤ) := by
    have htri := abs_sub a b
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd habs)""",
    },
}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--paper-dir", required=True)
    ap.add_argument("--worker-bin", required=True)
    ap.add_argument("--in-json", required=True)
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--hb-repeats", type=int, default=3)
    args = ap.parse_args()

    t0 = time.perf_counter()
    data = json.load(open(args.in_json, "r", encoding="utf-8"))
    ordered_decls = data["ordered_decls"]
    records: Dict[str, Dict[str, Any]] = data["records"]

    # Preserve exact Phase 1 (Stage 1-3) snapshot metrics on every declaration for 4-tier ledger
    for uname in ordered_decls:
        rec = records[uname]
        if "phase1_metrics" not in rec:
            rec["phase1_metrics"] = dict(rec["best_metrics"])
            rec["phase1_stage"] = rec["best_stage"]

    pool = MultiFileVerifierPool(
        workdir=args.paper_dir,
        worker_bin=args.worker_bin,
        file_specs=FILE_SPECS,
        extract_subgoals_first=False,
    )

    accepted = 0
    try:
        for uname, spec in STAGE4_PROOFS.items():
            rec = records[uname]
            short = uname.split(".")[-1]
            proof = spec["proof"]
            full_code = rec["header"] + proof

            # Hard red lines before touching worker
            hdr_base, _ = split_decl_header_proof(rec["baseline_code"])
            hdr_cand, body_cand = split_decl_header_proof(full_code)
            assert hdr_base == hdr_cand, f"HEADER MISMATCH on {uname}"
            cheat = static_anticheat_check(body_cand)
            assert cheat is None, f"ANTI-CHEAT FAILED on {uname}: {cheat}"
            style = check_mathlib_style(full_code, max_line_len=100)
            assert style is None, f"STYLE GATE FAILED on {uname}: {style}"

            vr, med_hb, med_ms = pool.measure_median_heartbeats(uname, full_code, repeats=args.hb_repeats)
            if not vr.ok:
                raise RuntimeError(f"Stage 4 verification FAILED on {short}: {vr.errors}")

            bm = ProofMetrics(**rec["baseline_metrics"])
            pm = ProofMetrics(**rec["phase1_metrics"])
            cm = compute_metrics(full_code, heartbeats=med_hb, elapsed_ms=med_ms)

            ok_vs_base, r_base = passes_pareto_gate(cm, bm, bm)
            ok_vs_p1, r_p1 = passes_pareto_gate(cm, pm, bm)
            if not (ok_vs_base and ok_vs_p1):
                raise RuntimeError(f"Stage 4 Pareto gate FAILED on {short}: base={r_base}, p1={r_p1}")

            rec["best_code"] = full_code
            rec["best_proof"] = body_cand
            rec["best_metrics"] = cm.__dict__
            rec["best_stage"] = "stage4_flagship_refactor"
            rec["final_axioms"] = vr.axioms
            rec["best_notes"] = list(rec.get("best_notes") or []) + [spec["note"]]
            accepted += 1
            print(
                f"  [STAGE 4 ACCEPTED] {short}: "
                f"L {bm.proof_lines}->{pm.proof_lines}->{cm.proof_lines} "
                f"| T {bm.proof_tokens}->{pm.proof_tokens}->{cm.proof_tokens} "
                f"({100*(cm.proof_tokens-bm.proof_tokens)/bm.proof_tokens:+.1f}% vs base) "
                f"| HB {bm.heartbeats:,}->{cm.heartbeats:,} "
                f"({100*(cm.heartbeats-bm.heartbeats)/bm.heartbeats:+.1f}%)"
            )
    finally:
        s4_stats = pool.stats()
        pool.close()

    # Recompute honest whole-paper accounting (0 added helper lemmas)
    net = compute_net_accounting(records, helper_codes=[])
    assert net["strict_net_improvement"], "Net accounting failed strict improvement!"

    stage_win_counts: Dict[str, int] = {}
    stage_tokens_saved: Dict[str, int] = {}
    for uname in ordered_decls:
        st = records[uname]["best_stage"]
        dt = records[uname]["baseline_metrics"]["proof_tokens"] - records[uname]["best_metrics"]["proof_tokens"]
        stage_win_counts[st] = stage_win_counts.get(st, 0) + 1
        stage_tokens_saved[st] = stage_tokens_saved.get(st, 0) + dt

    summ = data["summary"]
    summ["compressed_count"] = sum(1 for u in ordered_decls if records[u]["best_stage"] != "baseline")
    summ["baseline_proof_lines"] = net["baseline_proof_lines"]
    summ["final_proof_lines"] = net["net_final_lines"]
    summ["line_reduction_pct"] = net["net_line_reduction_pct"]
    summ["baseline_proof_tokens"] = net["baseline_proof_tokens"]
    summ["final_proof_tokens"] = net["net_final_tokens"]
    summ["token_reduction_pct"] = net["net_token_reduction_pct"]
    summ["stage_win_counts"] = stage_win_counts
    summ["stage_tokens_saved"] = stage_tokens_saved
    summ["net_accounting"] = net
    summ["stage4_accepted_count"] = accepted
    summ["stage4_helper_lemmas_added"] = 0
    summ["stage4_elapsed_sec"] = round(time.perf_counter() - t0, 2)
    summ["stage4_cpu_verifs"] = s4_stats["total_verifications"]

    Path(args.out_json).write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
    print(
        f"\n[STAGE 4 COMPLETE] Accepted {accepted}/{len(STAGE4_PROOFS)} Top-6 refactors (0 GPU, 0 helper lemmas) | "
        f"Paper totals: {net['baseline_proof_lines']}->{net['net_final_lines']}L (-{net['net_line_reduction_pct']}%), "
        f"{net['baseline_proof_tokens']}->{net['net_final_tokens']}T (-{net['net_token_reduction_pct']}%)"
    )


if __name__ == "__main__":
    main()
