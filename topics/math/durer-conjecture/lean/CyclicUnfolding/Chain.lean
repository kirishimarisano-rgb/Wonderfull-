module

public import CyclicUnfolding.Angle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The tangent-chain potential

Seen from the point `γ a` of the moment curve, the point `γ s` lies in the direction
`w a s = (1, s + a, s² + s a + a²)`. In the plane `x = 1` these directions trace a parabola.
`T a s r` is the intersection of the tangents at `s` and `r`, and `V a s` is the direction of the
tangent at `s`.

`G a p` and `H a` bound the total angle swept from `s` to `p`, and from `s` to infinity. Both are
proved with the triangle inequality for angles only; no integral is involved.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Direction from `γ a` to `γ s`, scaled so that the first coordinate is `1`. -/
noncomputable def w (a s : ℝ) : E3 := !₂[1, s + a, s ^ 2 + s * a + a ^ 2]

/-- Intersection of the tangents to `w a` at `s` and at `r`. -/
noncomputable def T (a s r : ℝ) : E3 := !₂[1, (s + r) / 2 + a, s * r + a * (s + r) / 2 + a ^ 2]

/-- Direction of the tangent to `w a` at `s`. -/
noncomputable def V (a s : ℝ) : E3 := !₂[0, 1, 2 * s + a]

/-- The limit direction of `w a s` as `s → ∞`. -/
noncomputable def N : E3 := !₂[0, 0, 1]

theorem inner_vec (x y z x' y' z' : ℝ) :
    inner ℝ (!₂[x, y, z] : E3) !₂[x', y', z'] = x * x' + y * y' + z * z' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem vec_ext {x y z x' y' z' : ℝ} (h1 : x = x') (h2 : y = y') (h3 : z = z') :
    (!₂[x, y, z] : E3) = !₂[x', y', z'] := by rw [h1, h2, h3]

theorem lin_vec (α β x y z x' y' z' : ℝ) :
    α • (!₂[x, y, z] : E3) + β • !₂[x', y', z'] =
      !₂[α * x + β * x', α * y + β * y', α * z + β * z'] := by
  ext i; fin_cases i <;> simp

theorem vec_ne_zero_of_fst {x y z : ℝ} (h : x ≠ 0) : (!₂[x, y, z] : E3) ≠ 0 := by
  intro h0; exact h (by simpa using congrArg (fun v : E3 => v 0) h0)

theorem w_ne_zero (a s : ℝ) : w a s ≠ 0 := vec_ne_zero_of_fst one_ne_zero

theorem T_ne_zero (a s r : ℝ) : T a s r ≠ 0 := vec_ne_zero_of_fst one_ne_zero

theorem V_ne_zero (a s : ℝ) : V a s ≠ 0 := by
  intro h0; simpa [V] using congrArg (fun v : E3 => v 1) h0

theorem N_ne_zero : N ≠ 0 := by
  intro h0; simpa [N] using congrArg (fun v : E3 => v 2) h0

theorem T_self (a s : ℝ) : T a s s = w a s := vec_ext rfl (by ring) (by ring)

theorem T_comm (a s r : ℝ) : T a s r = T a r s := vec_ext rfl (by ring) (by ring)

/-- `T a s` is affine in its last argument. -/
theorem T_affine (a s : ℝ) {α β p q : ℝ} (h : α + β = 1) :
    T a s (α * p + β * q) = α • T a s p + β • T a s q := by
  obtain rfl : β = 1 - α := by linarith
  unfold T; rw [lin_vec]
  exact vec_ext (by ring) (by ring) (by ring)

/-- Total angle of the tangent chain `w s → T s p → w p`. -/
noncomputable def G (a p s : ℝ) : ℝ := angle (w a s) (T a s p) + angle (T a s p) (w a p)

/-- Total angle of the tangent chain `w s → V s → N`. -/
noncomputable def H (a s : ℝ) : ℝ := angle (w a s) (V a s) + angle (V a s) N

theorem G_nonneg (a p s : ℝ) : 0 ≤ G a p s := add_nonneg (angle_nonneg _ _) (angle_nonneg _ _)

theorem H_nonneg (a s : ℝ) : 0 ≤ H a s := add_nonneg (angle_nonneg _ _) (angle_nonneg _ _)

theorem G_self (a p : ℝ) : G a p p = 0 := by
  unfold G; rw [T_self, angle_self (w_ne_zero a p), add_zero]

/-- One contraction step of the finite tangent chain. -/
theorem angle_add_G_le (a : ℝ) {s r p : ℝ} (hsr : s ≤ r) (hrp : r ≤ p) :
    angle (w a s) (w a r) + G a p r ≤ G a p s := by
  rcases hsr.eq_or_lt with rfl | hlt
  · rw [angle_self (w_ne_zero a s), zero_add]
  have hps : 0 < p - s := by linarith
  set α := (p - r) / (p - s) with hα
  set β := (r - s) / (p - s) with hβ
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hps.le
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hps.le
  have hαβ : α + β = 1 := by rw [hα, hβ]; field_simp; ring
  have hr : r = α * s + β * p := by rw [hα, hβ]; field_simp; ring
  have key (x : ℝ) : T a x r = α • T a x s + β • T a x p := by
    conv_lhs => rw [hr]
    exact T_affine a x hαβ
  have e1 := angle_add_eq_of_between hα0 hβ0 (T_ne_zero a s r) (key s)
  have e2 := angle_add_eq_of_between hα0 hβ0 (T_ne_zero a r r) (key r)
  have e3 := angle_add_eq_of_between hα0 hβ0 (T_ne_zero a p r) (key p)
  have t1 := angle_le_angle_add_angle (w a s) (T a s r) (w a r)
  have t2 := angle_le_angle_add_angle (T a s r) (T a s p) (T a r p)
  rw [T_self] at e1 e2 e3
  rw [T_comm a r s] at e2
  rw [T_comm a p s, T_comm a p r] at e3
  unfold G; linarith

/-- One contraction step of the infinite tangent chain. -/
theorem angle_add_H_le (a : ℝ) {s r : ℝ} (hsr : s ≤ r) :
    angle (w a s) (w a r) + H a r ≤ H a s := by
  have h0 : 0 ≤ (r - s) / 2 := by linarith
  have k1 : T a s r = (1 : ℝ) • w a s + ((r - s) / 2) • V a s := by
    unfold T w V; rw [lin_vec]; exact vec_ext (by ring) (by ring) (by ring)
  have k2 : w a r = (1 : ℝ) • T a s r + ((r - s) / 2) • V a r := by
    unfold T w V; rw [lin_vec]; exact vec_ext (by ring) (by ring) (by ring)
  have k3 : V a r = (1 : ℝ) • V a s + (2 * (r - s)) • N := by
    unfold V N; rw [lin_vec]; exact vec_ext (by ring) (by ring) (by ring)
  have e1 := angle_add_eq_of_between zero_le_one h0 (T_ne_zero a s r) k1
  have e2 := angle_add_eq_of_between zero_le_one h0 (w_ne_zero a r) k2
  have e3 := angle_add_eq_of_between zero_le_one (by linarith) (V_ne_zero a r) k3
  have t1 := angle_le_angle_add_angle (w a s) (T a s r) (w a r)
  have t2 := angle_le_angle_add_angle (T a s r) (V a s) (V a r)
  unfold H; linarith

/-- Two angles at a middle tangent point collapse into one. -/
theorem angle_T_w_T (a : ℝ) {s p q : ℝ} (hsp : s ≤ p) (hpq : p < q) :
    angle (T a s p) (w a p) + angle (w a p) (T a p q) = angle (T a s p) (T a p q) := by
  have hqs : 0 < q - s := by linarith
  have hαβ : (q - p) / (q - s) + (p - s) / (q - s) = 1 := by field_simp; ring
  have hp : p = (q - p) / (q - s) * s + (p - s) / (q - s) * q := by field_simp; ring
  have key : w a p = ((q - p) / (q - s)) • T a s p + ((p - s) / (q - s)) • T a p q := by
    rw [← T_self, T_comm a s p, ← T_affine a p hαβ, ← hp]
  exact angle_add_eq_of_between (div_nonneg (by linarith) hqs.le)
    (div_nonneg (by linarith) hqs.le) (w_ne_zero a p) key

/-- Two angles at the last tangent point collapse into one. -/
theorem angle_T_w_V (a : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    angle (T a p q) (w a q) + angle (w a q) (V a q) = angle (T a p q) (V a q) := by
  refine angle_add_eq_of_between (a := 1) (b := (q - p) / 2) zero_le_one (by linarith)
    (w_ne_zero a q) ?_
  unfold T w V; rw [lin_vec]; exact vec_ext (by ring) (by ring) (by ring)

/-- The combined potential with tangent points `p ≤ q`. -/
noncomputable def Φ (a p q s : ℝ) : ℝ :=
  if s ≤ p then G a p s + G a q p + H a q else if s ≤ q then G a q s + H a q else H a s

theorem Φ_nonneg (a p q s : ℝ) : 0 ≤ Φ a p q s := by
  have := G_nonneg a p s; have := G_nonneg a q p; have := G_nonneg a q s
  have := H_nonneg a q; have := H_nonneg a s
  unfold Φ; split_ifs <;> linarith

theorem angle_add_Φ_le (a : ℝ) {p q s r : ℝ} (hpq : p ≤ q) (hsr : s ≤ r) :
    angle (w a s) (w a r) + Φ a p q r ≤ Φ a p q s := by
  have tp := angle_le_angle_add_angle (w a s) (w a p) (w a r)
  have tq := angle_le_angle_add_angle (w a s) (w a q) (w a r)
  have tpq := angle_le_angle_add_angle (w a p) (w a q) (w a r)
  have gp := G_self a p
  have gq := G_self a q
  unfold Φ
  by_cases hr1 : r ≤ p
  · rw [ite_eq_left hr1, ite_eq_left (hsr.trans hr1)]
    linarith [angle_add_G_le a hsr hr1]
  have hpr := (not_le.1 hr1).le
  rw [ite_eq_right hr1]
  by_cases hr2 : r ≤ q
  · rw [ite_eq_left hr2]
    by_cases hs1 : s ≤ p
    · rw [ite_eq_left hs1]
      linarith [angle_add_G_le a hs1 le_rfl, angle_add_G_le a hpr hr2]
    · rw [ite_eq_right hs1, ite_eq_left (hsr.trans hr2)]
      linarith [angle_add_G_le a hsr hr2]
  have hqr := (not_le.1 hr2).le
  rw [ite_eq_right hr2]
  by_cases hs1 : s ≤ p
  · rw [ite_eq_left hs1]
    linarith [angle_add_G_le a hs1 le_rfl, angle_add_G_le a hpq le_rfl, angle_add_H_le a hqr]
  rw [ite_eq_right hs1]
  by_cases hs2 : s ≤ q
  · rw [ite_eq_left hs2]
    linarith [angle_add_G_le a hs2 le_rfl, angle_add_H_le a hqr]
  · rw [ite_eq_right hs2]
    exact angle_add_H_le a hsr

end CyclicUnfolding
