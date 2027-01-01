module

public import CyclicUnfolding.ECT
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The curve families of the corollary to Theorem 2

Power curves, exponential curves, hyperbolic curves, log-quadratic curves and quarter-turn helices.
They also show that the hypotheses of Theorem 2 can be satisfied.
-/

@[expose] public section

open Real Set

namespace CyclicUnfolding

/-- The conclusion of the unfolding theorems: the facets of the polytope with vertices
`v 0, …, v n` are the triangles `0, i, i + 1` and `i, i + 1, n`, its surface is the union of
these triangles, and cutting along the path `0, 1, …, n` unfolds them to a simple net. -/
def Unfolds (n : ℕ) (v : ℕ → E3) : Prop :=
  (∀ i j k, i < j → j < k → k ≤ n →
    (IsFacet n v i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
  frontier (convexHull ℝ (v '' Iic n)) = fans n v ∧
  ∃ P Q : ℕ → ℂ, IsSimpleNet n v P Q

variable {n : ℕ} {a b c : ℝ} {x : ℕ → ℝ}

theorem MonotoneECT.unfolds {I : Set ℝ} {f f₁ f₂ f₃ g g₁ g₂ g₃ : ℝ → ℝ}
    (H : MonotoneECT I f f₁ f₂ f₃ g g₁ g₂ g₃) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hn : 3 ≤ n) (hx : ∀ i ≤ n, x i ∈ I) (hmono : StrictMonoOn x (Iic n)) :
    Unfolds n fun i => !₂[a * x i, b * f (x i), c * g (x i)] :=
  monotone_ect_unfolding H ha hb hc (LinearIsometryEquiv.refl ℝ E3) hn hx hmono

/-- Positive power curves `(x, x ^ p, x ^ q)` with `1 < p < q` and `x > 0`. -/
theorem power_unfolding {p q : ℝ} (hp : 1 < p) (hpq : p < q) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hn : 3 ≤ n) (hx : ∀ i ≤ n, 0 < x i) (hmono : StrictMonoOn x (Iic n)) :
    Unfolds n fun i => !₂[a * x i, b * x i ^ p, c * x i ^ q] := by
  have d (r : ℝ) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun y : ℝ => y ^ r) (r * s ^ (r - 1)) (Ioi 0) s :=
    (hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))).hasDerivWithinAt
  have d1 (r : ℝ) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun y : ℝ => r * y ^ (r - 1)) (r * (r - 1) * s ^ (r - 2)) (Ioi 0) s :=
    ((d (r - 1) s hs).const_mul r).congr_deriv (by rw [show r - 1 - 1 = r - 2 by ring]; ring)
  have d2 (r : ℝ) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun y : ℝ => r * (r - 1) * y ^ (r - 2))
        (r * (r - 1) * (r - 2) * s ^ (r - 3)) (Ioi 0) s :=
    ((d (r - 2) s hs).const_mul (r * (r - 1))).congr_deriv
      (by rw [show r - 2 - 1 = r - 3 by ring]; ring)
  have p0 {r : ℝ} (hr : 1 < r) : 0 < r * (r - 1) := mul_pos (by linarith) (by linarith)
  have hq : 1 < q := hp.trans hpq
  refine MonotoneECT.unfolds (I := Ioi 0) (f := fun y => y ^ p) (g := fun y => y ^ q)
    ⟨ordConnected_Ioi, d p, d1 p, d2 p, d q, d1 q, d2 q, Or.inl fun s hs => ?_,
      Or.inl fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ ha hb hc hn hx hmono
  · exact mul_nonneg (by linarith) (rpow_nonneg (le_of_lt hs) _)
  · exact mul_nonneg (by linarith) (rpow_nonneg (le_of_lt hs) _)
  · exact (mul_pos (p0 hp) (rpow_pos_of_pos hs _)).ne'
  · exact (mul_pos (p0 hq) (rpow_pos_of_pos hs _)).ne'
  · have e1 : s ^ (p - 2) = s ^ (p - 3) * s := by
      rw [← rpow_add_one (ne_of_gt hs)]; congr 1; ring
    have e2 : s ^ (q - 2) = s ^ (q - 3) * s := by
      rw [← rpow_add_one (ne_of_gt hs)]; congr 1; ring
    have hs' : 0 < s := hs
    have h1 := rpow_pos_of_pos hs' (p - 3)
    have h2 := rpow_pos_of_pos hs' (q - 3)
    have : 0 < p * (p - 1) * (q * (q - 1)) * (q - p) * (s ^ (p - 3) * s ^ (q - 3) * s) :=
      mul_pos (mul_pos (mul_pos (p0 hp) (p0 hq)) (by linarith)) (by positivity)
    refine ne_of_gt (lt_of_lt_of_eq this ?_)
    simp only [e1, e2]; ring

/-- Exponential curves `(exp (p t), exp (q t), exp (r t))` with `0 < p < q < r`. -/
theorem exp_unfolding {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hn : 3 ≤ n) {t : ℕ → ℝ} (hmono : StrictMonoOn t (Iic n)) :
    Unfolds n fun i => !₂[a * exp (p * t i), b * exp (q * t i), c * exp (r * t i)] := by
  have h := power_unfolding (p := q / p) (q := r / p) (x := fun i => exp (p * t i)) (n := n)
    ((one_lt_div hp).2 hpq) ((div_lt_div_iff_of_pos_right hp).2 hqr) ha hb hc hn
    (fun i _ => exp_pos _)
    (fun i hi j hj hij => exp_lt_exp.2 (mul_lt_mul_of_pos_left (hmono hi hj hij) hp))
  have e (s y : ℝ) : exp (p * y) ^ (s / p) = exp (s * y) := by
    rw [← exp_mul]; congr 1; field_simp
  simpa only [e] using h

/-- Hyperbolic curves `(x, cosh x, sinh x)` with `x > 0`. -/
theorem hyperbolic_unfolding (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 3 ≤ n)
    (hx : ∀ i ≤ n, 0 < x i) (hmono : StrictMonoOn x (Iic n)) :
    Unfolds n fun i => !₂[a * x i, b * cosh (x i), c * sinh (x i)] := by
  have dc (s : ℝ) (_ : s ∈ Ioi (0 : ℝ)) : HasDerivWithinAt cosh (sinh s) (Ioi 0) s :=
    (hasDerivAt_cosh s).hasDerivWithinAt
  have ds (s : ℝ) (_ : s ∈ Ioi (0 : ℝ)) : HasDerivWithinAt sinh (cosh s) (Ioi 0) s :=
    (hasDerivAt_sinh s).hasDerivWithinAt
  refine MonotoneECT.unfolds (I := Ioi 0) ⟨ordConnected_Ioi, dc, ds, dc, ds, dc, ds,
    Or.inl fun s hs => (sinh_pos_iff.2 hs).le, Or.inl fun s _ => (cosh_pos s).le,
    fun s _ => (cosh_pos s).ne', fun s hs => (sinh_pos_iff.2 hs).ne', fun s _ => ?_⟩
    ha hb hc hn hx hmono
  have := cosh_sq s
  exact ne_of_gt (by nlinarith)

/-- Log-quadratic curves `(x, log x, x ^ 2)` with `x > 0`. -/
theorem log_quadratic_unfolding (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 3 ≤ n)
    (hx : ∀ i ≤ n, 0 < x i) (hmono : StrictMonoOn x (Iic n)) :
    Unfolds n fun i => !₂[a * x i, b * log (x i), c * x i ^ 2] := by
  refine MonotoneECT.unfolds (I := Ioi 0) (f := log) (f₁ := fun s => s⁻¹)
    (f₂ := fun s => -(s ^ 2)⁻¹) (f₃ := fun s => 2 * (s ^ 3)⁻¹) (g := fun s => s ^ 2)
    (g₁ := fun s => 2 * s) (g₂ := fun _ => 2) (g₃ := fun _ => 0)
    ⟨ordConnected_Ioi, fun s hs => (hasDerivAt_log (ne_of_gt hs)).hasDerivWithinAt,
      fun s hs => (hasDerivAt_inv (ne_of_gt hs)).hasDerivWithinAt, fun s hs => ?_,
      fun s _ => ?_, fun s _ => ?_, fun s _ => hasDerivWithinAt_const _ _ _,
      Or.inl fun s hs => (inv_pos.2 hs).le, Or.inl fun s hs => ?_, fun s hs => ?_,
      fun _ _ => two_ne_zero, fun s hs => ?_⟩ ha hb hc hn hx hmono
  · have hs0 : s ≠ 0 := ne_of_gt hs
    refine (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).neg.congr_deriv ?_).hasDerivWithinAt
    field_simp; norm_num; ring
  · exact ((hasDerivAt_pow 2 s).congr_deriv (by norm_num)).hasDerivWithinAt
  · exact (((hasDerivAt_id s).const_mul 2).congr_deriv (by norm_num)).hasDerivWithinAt
  · exact mul_nonneg zero_le_two (le_of_lt hs)
  · have : 0 < s := hs
    exact neg_ne_zero.2 (by positivity)
  · have : 0 < s := hs
    have h : 0 < 2 * (s ^ 3)⁻¹ * 2 := by positivity
    refine ne_of_lt ?_
    simp only [mul_zero, zero_sub]; linarith

/-- The linear map behind `helixFrame`. -/
noncomputable def helixMap (θ₀ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun v := !₂[v 1 * cos θ₀ - v 2 * sin θ₀, v 1 * sin θ₀ + v 2 * cos θ₀, v 0]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

theorem norm_helixMap (θ₀ : ℝ) (v : E3) : ‖helixMap θ₀ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, norm_eq_abs, sq_abs]
  have := sin_sq_add_cos_sq θ₀
  simp [helixMap]
  linear_combination (v 1 ^ 2 + v 2 ^ 2) * this

/-- The isometry that turns the first coordinate axis into the axis of the helix. -/
noncomputable def helixFrame (θ₀ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨helixMap θ₀, norm_helixMap θ₀⟩ rfl

theorem helixFrame_apply (θ₀ x y z : ℝ) : helixFrame θ₀ !₂[x, y, z] =
    !₂[y * cos θ₀ - z * sin θ₀, y * sin θ₀ + z * cos θ₀, x] := by
  change helixMap θ₀ !₂[x, y, z] = _
  simp [helixMap]

/-- Quarter-turn circular helices `(R cos θ, R sin θ, c θ)` with `θ` in an open interval of length
`π / 2`. -/
theorem quarter_helix_unfolding {R θ₀ : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) (hn : 3 ≤ n) {θ : ℕ → ℝ}
    (hθ : ∀ i ≤ n, θ i ∈ Ioo θ₀ (θ₀ + π / 2)) (hmono : StrictMonoOn θ (Iic n)) :
    Unfolds n fun i => !₂[R * cos (θ i), R * sin (θ i), c * θ i] := by
  have dc (s : ℝ) : HasDerivAt (fun y => cos (y - θ₀)) (-sin (s - θ₀)) s := by
    simpa using ((hasDerivAt_id s).sub_const θ₀).cos
  have ds (s : ℝ) : HasDerivAt (fun y => sin (y - θ₀)) (cos (s - θ₀)) s := by
    simpa using ((hasDerivAt_id s).sub_const θ₀).sin
  have dc' (s : ℝ) : HasDerivAt (fun y => -cos (y - θ₀)) (sin (s - θ₀)) s :=
    (dc s).neg.congr_deriv (neg_neg _)
  have ps {s : ℝ} (hs : s ∈ Ioo θ₀ (θ₀ + π / 2)) : 0 < sin (s - θ₀) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, pi_pos])
  have pc {s : ℝ} (hs : s ∈ Ioo θ₀ (θ₀ + π / 2)) : 0 < cos (s - θ₀) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], by linarith [hs.2]⟩
  have h := monotone_ect_unfolding (I := Ioo θ₀ (θ₀ + π / 2)) (f := fun y => cos (y - θ₀))
    (f₁ := fun y => -sin (y - θ₀)) (f₂ := fun y => -cos (y - θ₀)) (f₃ := fun y => sin (y - θ₀))
    (g := fun y => sin (y - θ₀)) (g₁ := fun y => cos (y - θ₀)) (g₂ := fun y => -sin (y - θ₀))
    (g₃ := fun y => -cos (y - θ₀))
    ⟨ordConnected_Ioo, fun s _ => (dc s).hasDerivWithinAt, fun s _ => (ds s).neg.hasDerivWithinAt,
      fun s _ => (dc' s).hasDerivWithinAt, fun s _ => (ds s).hasDerivWithinAt,
      fun s _ => (dc s).hasDerivWithinAt, fun s _ => (ds s).neg.hasDerivWithinAt,
      Or.inr fun s hs => (neg_neg_of_pos (ps hs)).le, Or.inl fun s hs => (pc hs).le,
      fun s hs => (neg_neg_of_pos (pc hs)).ne, fun s hs => (neg_neg_of_pos (ps hs)).ne,
      fun s _ => ?_⟩ hc hR hR (helixFrame θ₀) hn hθ hmono
  · have e (y : ℝ) : helixFrame θ₀ !₂[c * y, R * cos (y - θ₀), R * sin (y - θ₀)] =
        !₂[R * cos y, R * sin y, c * y] := by
      have h1 : cos y = cos (y - θ₀) * cos θ₀ - sin (y - θ₀) * sin θ₀ := by
        rw [← cos_add, sub_add_cancel]
      have h2 : sin y = sin (y - θ₀) * cos θ₀ + cos (y - θ₀) * sin θ₀ := by
        rw [← sin_add, sub_add_cancel]
      rw [helixFrame_apply]
      exact vec_ext (by rw [h1]; ring) (by rw [h2]; ring) rfl
    unfold Unfolds; simpa only [e] using h
  · have := sin_sq_add_cos_sq (s - θ₀)
    exact ne_of_gt (by nlinarith)

end CyclicUnfolding
