import CyclicUnfolding
import Mathlib.Analysis.Real.Pi.Bounds
open CyclicUnfolding
-- Theorem 1
#print axioms moment_curve_unfolding
#print axioms lower_fan_angle_lt_pi
#print axioms upper_fan_angle_lt_pi
#print axioms not_coplanar
-- Theorem 2 and its corollary
#print axioms ect_curve_unfolding
#print axioms monotone_ect_unfolding
#print axioms power_unfolding
#print axioms exp_unfolding
#print axioms hyperbolic_unfolding
#print axioms log_quadratic_unfolding
#print axioms quarter_helix_unfolding
-- Theorem 3
#print axioms half_turn_helix_unfolding
#print axioms helix_lower_fan
#print axioms helix_upper_fan
-- Theorem 4
#print axioms affine_breakdown_four
#print axioms affine_breakdown_five
#print axioms IsUnfolding.unique
#print axioms IsSimpleNet.isUnfolding
-- the surface of the polytope
#print axioms frontier_eq_fans
-- the hypotheses can be satisfied
example : ∃ P Q : ℕ → ℂ, IsSimpleNet 5 (fun i => γ (i : ℝ)) P Q :=
  (moment_curve_unfolding (n := 5) (t := fun i => (i : ℝ)) (by norm_num)
    (fun _ _ _ _ h => Nat.cast_lt.2 h)).2.2
example : Unfolds 5 fun i => !₂[1 * ((i : ℝ) + 1), -2 * Real.cosh ((i : ℝ) + 1),
    3 * Real.sinh ((i : ℝ) + 1)] :=
  hyperbolic_unfolding (x := fun i => (i : ℝ) + 1) one_ne_zero (by norm_num) three_ne_zero
    (by norm_num) (fun _ _ => by positivity)
    (fun _ _ _ _ h => by simpa using h)
example : ∃ P Q : ℕ → ℂ, IsSimpleNet 3 (fun i => !₂[1 * Real.cos (i : ℝ), 1 * Real.sin (i : ℝ),
    2 * (i : ℝ)]) P Q :=
  (half_turn_helix_unfolding (θ := fun i => (i : ℝ)) one_pos two_pos le_rfl
    (fun _ _ _ _ h => Nat.cast_lt.2 h) (by simpa using le_of_lt Real.pi_gt_three)).2.2
