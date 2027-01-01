module

public import CyclicUnfolding.Chain

/-!
# Convex chains are not longer than an enclosing corner

Let `p 0, …, p (m + 1)` be directions in space that form a convex chain, and let `P` be a direction
such that the chain lies in the triangle `p 0, P, p (m + 1)`. Then the sum of the angles between
consecutive directions is at most `∠(p 0, P) + ∠(P, p (m + 1))`. The proof is an induction that uses
only the triangle inequality for angles and the additivity of angles in a flat pencil.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

/-- The determinant of three vectors. -/
noncomputable def det3 (u v w : E3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem det3_smul (a b c : ℝ) (u v w : E3) :
    det3 (a • u) (b • v) (c • w) = a * b * c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring

/-- Cramer's rule. -/
theorem cramer (u v w x : E3) :
    det3 u v w • x = det3 x v w • u + det3 u x w • v + det3 u v x • w := by
  ext i
  fin_cases i <;> simp [det3] <;> ring

theorem ne_zero_of_det3 {u v w : E3} (h : det3 u v w ≠ 0) : u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by simp [det3])

theorem chain_le_of_det_pos (m : ℕ) : ∀ (p : ℕ → E3) (P : E3),
    (∀ i ≤ m, 0 < det3 (p i) P (p (m + 1))) →
    (∀ i, 1 ≤ i → i ≤ m + 1 → 0 < det3 (p 0) P (p i)) →
    (∀ i j k, i < j → j < k → k ≤ m + 1 → 0 < det3 (p i) (p j) (p k)) →
    ∑ i ∈ Finset.range (m + 1), angle (p i) (p (i + 1)) ≤
      angle (p 0) P + angle P (p (m + 1)) := by
  induction m with
  | zero =>
    intro p P _ _ _
    simpa using angle_le_angle_add_angle (p 0) P (p 1)
  | succ m ih =>
    intro p P h1 h2 h3
    set A := p 0 with hA
    set B := p (m + 1 + 1) with hB
    set D := det3 A P B with hD
    have D0 : 0 < D := h1 0 (Nat.zero_le _)
    -- the first chain point in terms of the corner
    set a := det3 (p 1) P B / D with ha
    set b := det3 A (p 1) B / D with hb
    set c := det3 A P (p 1) / D with hc
    have a0 : 0 < a := div_pos (h1 1 (by omega)) D0
    have b0 : 0 < b := div_pos (h3 0 1 _ (by omega) (by omega) le_rfl) D0
    have c0 : 0 < c := div_pos (h2 1 le_rfl (by omega)) D0
    have e1 : p 1 = a • A + b • P + c • B := by
      have h := congrArg (fun x => D⁻¹ • x) (cramer A P B (p 1))
      simp only [smul_add, smul_smul] at h
      rw [← hD, inv_mul_cancel₀ D0.ne', one_smul] at h
      rw [h, ha, hb, hc]
      simp only [div_eq_inv_mul]
    -- the new corner, on the side from `P` to `B`
    set P' := b • P + c • B with hP'
    have e2 : p 1 = a • A + (1 : ℝ) • P' := by rw [e1, hP', one_smul, add_assoc]
    have k1 (x : E3) : det3 x P' B = b * det3 x P B := by
      rw [hP']; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have k2 (x : E3) : det3 (p 1) P' x = a * det3 A (p 1) x := by
      rw [e2]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have IH := ih (fun i => p (i + 1)) P'
      (fun i hi => by
        rw [← hB, k1]; exact mul_pos b0 (h1 (i + 1) (by omega)))
      (fun i hi hi' => by
        simp only [zero_add]; rw [k2]
        exact mul_pos a0 (h3 0 1 (i + 1) (by omega) (by omega) (by omega)))
      (fun i j k hij hjk hk => h3 _ _ _ (by omega) (by omega) (by omega))
    simp only [zero_add] at IH
    rw [Finset.sum_range_succ']
    have n1 : p 1 ≠ 0 := (ne_zero_of_det3 (h1 1 (by omega)).ne').1
    have nP' : P' ≠ 0 := by
      have : 0 < det3 A P' B := by rw [k1]; exact mul_pos b0 D0
      exact (ne_zero_of_det3 this.ne').2.1
    have s1 : angle A (p 1) + angle (p 1) P' = angle A P' :=
      angle_add_eq_of_between a0.le zero_le_one n1 e2
    have s2 : angle P P' + angle P' B = angle P B :=
      angle_add_eq_of_between b0.le c0.le nP' hP'
    have s3 := angle_le_angle_add_angle A P P'
    simp only [zero_add]
    rw [← hA]
    linarith

/-- The convex chain lemma, for either orientation `ε`. -/
theorem chain_le {ε : ℝ} (m : ℕ) (p : ℕ → E3) (P : E3)
    (h1 : ∀ i ≤ m, 0 < ε * det3 (p i) P (p (m + 1)))
    (h2 : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 < ε * det3 (p 0) P (p i))
    (h3 : ∀ i j k, i < j → j < k → k ≤ m + 1 → 0 < ε * det3 (p i) (p j) (p k)) :
    ∑ i ∈ Finset.range (m + 1), angle (p i) (p (i + 1)) ≤
      angle (p 0) P + angle P (p (m + 1)) := by
  have hε : ε ≠ 0 := by rintro rfl; simpa using h1 0 (Nat.zero_le _)
  have key (u v w : E3) (h : 0 < ε * det3 u v w) : 0 < det3 (ε • u) (ε • v) (ε • w) := by
    rw [det3_smul]
    have : 0 < ε * ε := mul_self_pos.2 hε
    calc 0 < ε * ε * (ε * det3 u v w) := mul_pos this h
      _ = _ := by ring
  have := chain_le_of_det_pos m (fun i => ε • p i) (ε • P)
    (fun i hi => key _ _ _ (h1 i hi)) (fun i hi hi' => key _ _ _ (h2 i hi hi'))
    (fun i j k hij hjk hk => key _ _ _ (h3 i j k hij hjk hk))
  simpa only [angle_smul_smul hε] using this

end CyclicUnfolding
