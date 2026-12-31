module

public import CyclicUnfolding.Bound

/-!
# The two fan angles of a cyclic polytope are less than `π`

The vertices are `γ (t 0), …, γ (t n)` with `t 0 < t 1 < … < t n`.
-/

@[expose] public section

open Real InnerProductGeometry
open scoped EuclideanGeometry

namespace CyclicUnfolding

/-- The moment curve. -/
noncomputable def γ (s : ℝ) : E3 := !₂[s, s ^ 2, s ^ 3]

theorem γ_sub (a s : ℝ) : γ s - γ a = (s - a) • w a s := by
  ext i; fin_cases i <;> simp [γ, w] <;> ring

theorem angle_γ_lower {a s r : ℝ} (hs : a < s) (hr : a < r) :
    ∠ (γ s) (γ a) (γ r) = angle (w a s) (w a r) := by
  unfold EuclideanGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, γ_sub, γ_sub, angle_smul_left_of_pos _ _ (sub_pos.2 hs),
    angle_smul_right_of_pos _ _ (sub_pos.2 hr)]

/-- The half-turn `(x, y, z) ↦ (-x, y, -z)` maps the moment curve to itself. -/
theorem angle_w_neg (b s r : ℝ) :
    angle (w b s) (w b r) = angle (w (-b) (-s)) (w (-b) (-r)) := by
  have h (x y : ℝ) : inner ℝ (w b x) (w b y) = inner ℝ (w (-b) (-x)) (w (-b) (-y)) := by
    unfold w; rw [inner_vec, inner_vec]; ring
  have hn (x : ℝ) : ‖w b x‖ = ‖w (-b) (-x)‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]
  unfold InnerProductGeometry.angle
  rw [h, hn, hn]

theorem angle_γ_upper {b s r : ℝ} (hs : s < b) (hr : r < b) :
    ∠ (γ s) (γ b) (γ r) = angle (w (-b) (-r)) (w (-b) (-s)) := by
  unfold EuclideanGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, γ_sub, γ_sub, ← neg_sub b s, ← neg_sub b r, neg_smul, neg_smul,
    angle_neg_neg, angle_smul_left_of_pos _ _ (sub_pos.2 hs),
    angle_smul_right_of_pos _ _ (sub_pos.2 hr), angle_w_neg, InnerProductGeometry.angle_comm]

theorem angle_w_pos {a s r : ℝ} (h : s ≠ r) : 0 < angle (w a s) (w a r) := by
  refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) (fun h0 => h ?_)
  obtain ⟨_, k, _, hk⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0.symm
  have h1 : 1 = k := by simpa [w] using congrArg (fun v : E3 => v 0) hk
  have h2 : r + a = k * (s + a) := by simpa [w] using congrArg (fun v : E3 => v 1) hk
  rw [← h1] at h2; linarith

variable {n : ℕ} {t : ℕ → ℝ}

/-- Partial sums of the lower fan angles at `γ (t 0)`. -/
theorem lower_sum_lt_pi (ht : StrictMonoOn t (Set.Iic n)) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    ∑ j ∈ Finset.Ico i n, ∠ (γ (t j)) (γ (t 0)) (γ (t (j + 1))) < π := by
  obtain ⟨φ, h0, h1, h2⟩ := exists_potential (t 0)
  have hlt {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) : t 0 < t j :=
    ht (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 hjn) hj
  have key : ∑ j ∈ Finset.Ico i n, ∠ (γ (t j)) (γ (t 0)) (γ (t (j + 1))) ≤
      ∑ j ∈ Finset.Ico i n, ((fun k => -φ (t k)) (j + 1) - (fun k => -φ (t k)) j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [angle_γ_lower (hlt (by omega) (by omega)) (hlt (by omega) (by omega))]
    have := h2 (t j) (t (j + 1)) (ht (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega))
      (Nat.lt_succ_self j)).le
    simp only; linarith
  have e := Finset.sum_Ico_sub (fun k => -φ (t k)) hin
  have := h0 (t n); have := h1 (t i) (hlt hi hin)
  simp only at key e; linarith

/-- Partial sums of the upper fan angles at `γ (t n)`. -/
theorem upper_sum_lt_pi (ht : StrictMonoOn t (Set.Iic n)) {i : ℕ} (hin : i < n) :
    ∑ j ∈ Finset.range i, ∠ (γ (t j)) (γ (t n)) (γ (t (j + 1))) < π := by
  obtain ⟨φ, h0, h1, h2⟩ := exists_potential (-t n)
  have hlt {j : ℕ} (hjn : j < n) : t j < t n :=
    ht (Set.mem_Iic.2 hjn.le) (Set.mem_Iic.2 le_rfl) hjn
  have key : ∑ j ∈ Finset.range i, ∠ (γ (t j)) (γ (t n)) (γ (t (j + 1))) ≤
      ∑ j ∈ Finset.range i, ((fun k => φ (-t k)) (j + 1) - (fun k => φ (-t k)) j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [angle_γ_upper (hlt (by omega)) (hlt (by omega))]
    have := h2 (-t (j + 1)) (-t j) (neg_le_neg (ht (Set.mem_Iic.2 (by omega))
      (Set.mem_Iic.2 (by omega)) (Nat.lt_succ_self j)).le)
    simp only; linarith
  have e := Finset.sum_range_sub (fun k => φ (-t k)) i
  have := h0 (-t 0); have := h1 (-t i) (neg_lt_neg (hlt hin))
  simp only at key e; linarith

/-- **Fan angle theorem, lower fan.** -/
theorem lower_fan_angle_lt_pi (ht : StrictMonoOn t (Set.Iic n)) :
    ∑ j ∈ Finset.Ico 1 n, ∠ (γ (t j)) (γ (t 0)) (γ (t (j + 1))) < π := by
  rcases Nat.lt_or_ge n 1 with h | h
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact pi_pos
  · exact lower_sum_lt_pi ht one_pos h

/-- **Fan angle theorem, upper fan.** -/
theorem upper_fan_angle_lt_pi (ht : StrictMonoOn t (Set.Iic n)) :
    ∑ j ∈ Finset.range (n - 1), ∠ (γ (t j)) (γ (t n)) (γ (t (j + 1))) < π := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simpa using pi_pos
  · exact upper_sum_lt_pi ht (by omega)

end CyclicUnfolding
