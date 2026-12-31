module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic

/-!
# Two general tools about angles

* `angle_add_le_of_between`: angles add along a flat pencil of directions.
* `angle_le_acot`: an upper bound for an angle from polynomial data.
* `acot_add_acot_le`: the addition formula for `acot`, as an inequality.
-/

@[expose] public section

open Real InnerProductGeometry
open scoped NNReal

namespace CyclicUnfolding

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `v = a • u + b • w` with `a, b ≥ 0` and `v ≠ 0`, then the angles `u v` and `v w` add up to
the angle `u w`. -/
theorem angle_add_eq_of_between {u v w : V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : v ≠ 0)
    (h : v = a • u + b • w) : angle u v + angle v w = angle u w := by
  refine ((angle_eq_angle_add_angle_iff hv).2 (Or.inr ?_)).symm
  rw [Submodule.mem_span_pair]
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩

/-- The arc cotangent with values in `(0, π)`. -/
noncomputable def acot (x : ℝ) : ℝ := π / 2 - arctan x

theorem acot_pos (x : ℝ) : 0 < acot x := by
  have := arctan_lt_pi_div_two x; unfold acot; linarith

theorem acot_lt_pi (x : ℝ) : acot x < π := by
  have := neg_pi_div_two_lt_arctan x; unfold acot; linarith

theorem sin_acot (x : ℝ) : sin (acot x) = cos (arctan x) := by
  unfold acot; rw [sin_pi_div_two_sub]

theorem cos_acot (x : ℝ) : cos (acot x) = x * cos (arctan x) := by
  unfold acot
  rw [cos_pi_div_two_sub, ← tan_mul_cos (cos_arctan_pos x).ne', tan_arctan]

/-- An angle `θ ∈ [0, π]` with `x * sin θ ≤ cos θ` is at most `acot x`. -/
theorem le_acot {θ x : ℝ} (h1 : θ ≤ π) (h : x * sin θ ≤ cos θ) : θ ≤ acot x := by
  by_contra hlt
  push Not at hlt
  have h0 := acot_pos x
  have hs : 0 < sin (θ - acot x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_sub, sin_acot, cos_acot] at hs
  have hc := cos_arctan_pos x
  nlinarith

/-- Upper bound for an angle: `R` bounds the length of the cross product from above. -/
theorem angle_le_acot {u v : V} {x R : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hR2 : inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 ≤ R ^ 2) (h : x * R ≤ inner ℝ u v) :
    angle u v ≤ acot x := by
  refine le_acot (angle_le_pi u v) ?_
  have hn : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv)
  have hc := cos_angle_mul_norm_mul_norm u v
  have hs := sin_angle_mul_norm_mul_norm u v
  have hsq : sin (angle u v) * (‖u‖ * ‖v‖) ≤ R := by
    rw [hs]; exact Real.sqrt_le_iff.2 ⟨hR, by nlinarith⟩
  have : x * sin (angle u v) * (‖u‖ * ‖v‖) ≤ cos (angle u v) * (‖u‖ * ‖v‖) := by
    rw [hc]; nlinarith [mul_le_mul_of_nonneg_left hsq hx]
  exact le_of_mul_le_mul_right this hn

/-- `acot x + acot y ≤ acot z` as soon as `z * (x + y) ≤ x * y - 1` and `x + y > 0`. -/
theorem acot_add_acot_le {x y z : ℝ} (hxy : 0 < x + y) (h : z * (x + y) ≤ x * y - 1) :
    acot x + acot y ≤ acot z := by
  have hcx := cos_arctan_pos x
  have hcy := cos_arctan_pos y
  refine le_acot ?_ ?_
  · -- `arctan x + arctan y > 0`
    have : arctan (-y) < arctan x := arctan_strictMono (by linarith)
    rw [arctan_neg] at this
    unfold acot; linarith
  · rw [sin_add, cos_add, sin_acot, cos_acot, sin_acot, cos_acot]
    nlinarith [mul_pos hcx hcy]

theorem acot_add_acot_neg (x : ℝ) : acot x + acot (-x) = π := by
  unfold acot; rw [arctan_neg]; ring

theorem acot_one : acot 1 = π / 4 := by unfold acot; rw [arctan_one]; ring

theorem acot_zero : acot 0 = π / 2 := by unfold acot; rw [arctan_zero]; ring

theorem acot_strictAnti : StrictAnti acot := fun x y h => by
  have := arctan_strictMono h; unfold acot; linarith

end general

end CyclicUnfolding
