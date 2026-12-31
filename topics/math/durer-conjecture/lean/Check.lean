import CyclicUnfolding.Main
open CyclicUnfolding
#print axioms moment_curve_unfolding
#print axioms lower_fan_angle_lt_pi
#print axioms upper_fan_angle_lt_pi
#print axioms not_coplanar
-- the hypotheses can be satisfied
example : ∃ P Q : ℕ → ℂ, IsSimpleNet 5 (fun i => (i : ℝ)) P Q :=
  (moment_curve_unfolding (n := 5) (by norm_num) (fun _ _ _ _ h => by exact_mod_cast h)).2
