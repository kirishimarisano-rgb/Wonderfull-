module

public import CyclicUnfolding.Chain

/-!
# The potential is less than `π`

For `a ≥ 0` the infinite chain alone is enough. For `a = -c < 0` we use the tangent points
`c / 2, 1 + c` when `c ≤ 1`, and `c / 2, 3 c / 2` when `c ≥ 1`. In both cases four angles remain,
and each is bounded by an arc cotangent of a rational function of `c`.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

/-- `angle_le_acot` in coordinates. -/
theorem angle_vec_le {x y z x' y' z' t R : ℝ} (hu : (!₂[x, y, z] : E3) ≠ 0)
    (hv : (!₂[x', y', z'] : E3) ≠ 0) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hR2 : (y * z' - z * y') ^ 2 + (z * x' - x * z') ^ 2 + (x * y' - y * x') ^ 2 ≤ R ^ 2)
    (h : t * R ≤ x * x' + y * y' + z * z') :
    angle (!₂[x, y, z] : E3) !₂[x', y', z'] ≤ acot t := by
  refine angle_le_acot hu hv ht hR ?_ ?_
  · rw [inner_vec, inner_vec, inner_vec]; linarith
  · rw [inner_vec]; exact h

theorem angle_V_N_le {a s : ℝ} (h : 0 ≤ 2 * s + a) : angle (V a s) N ≤ acot (2 * s + a) :=
  angle_vec_le (V_ne_zero a s) N_ne_zero h zero_le_one (by nlinarith) (by linarith)

/-- The case `a ≥ 0`. -/
theorem H_lt_pi {a s : ℝ} (ha : 0 ≤ a) (hs : a < s) : H a s < π := by
  have h1 : angle (w a s) (V a s) < π / 2 := by
    rw [← arccos_zero]
    unfold angle
    refine Real.arccos_lt_arccos (by norm_num) ?_ ?_
    · refine div_pos ?_ (mul_pos (norm_pos_iff.2 (w_ne_zero a s)) (norm_pos_iff.2 (V_ne_zero a s)))
      unfold w V; rw [inner_vec]
      have : 0 < s := by linarith
      positivity
    · exact (abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one _ _)).2
  have h2 : angle (V a s) N ≤ π / 2 := by
    rw [← acot_zero]
    exact (angle_V_N_le (by linarith)).trans (acot_strictAnti.antitone (by linarith))
  unfold H; linarith

/-- The starting potential, written with only four angles. -/
theorem start_eq (a : ℝ) {p q : ℝ} (hap : a ≤ p) (hpq : p < q) :
    G a p a + G a q p + H a q = angle (w a a) (T a a p) + angle (T a a p) (T a p q) +
      (angle (T a p q) (V a q) + angle (V a q) N) := by
  have e1 := angle_T_w_T a hap hpq
  have e2 := angle_T_w_V a hpq.le
  unfold G H; linarith

theorem poly_I {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) : 0 ≤
      7/10 * x ^ 0 * u ^ 11 + 121/20 * x ^ 1 * u ^ 10 + 3933/160 * x ^ 2 * u ^ 9 +
      9519/160 * x ^ 3 * u ^ 8 + 58357/640 * x ^ 4 * u ^ 7 + 110663/1280 * x ^ 5 * u ^ 6 +
      22497/512 * x ^ 6 * u ^ 5 + 16091/2560 * x ^ 7 * u ^ 4 + 1793/640 * x ^ 8 * u ^ 3 +
      3409/256 * x ^ 9 * u ^ 2 + 31107/2560 * x ^ 10 * u ^ 1 + 9613/2560 * x ^ 11 * u ^ 0 := by
  positivity

theorem poly_II {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) : 0 ≤
      61/40 * x ^ 0 * u ^ 4 + 1207/400 * x ^ 1 * u ^ 3 + 67/80 * x ^ 2 * u ^ 2 +
      59/200 * x ^ 3 * u ^ 1 + 11/10 * x ^ 4 * u ^ 0 := by
  positivity

/-- The case `-1 ≤ a < 0`. -/
theorem start_lt_pi_of_le_one {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) :
    G (-c) (c / 2) (-c) + G (-c) (1 + c) (c / 2) + H (-c) (1 + c) < π := by
  rw [start_eq (-c) (by linarith) (by linarith)]
  have hu : 0 ≤ 1 - c := by linarith
  have ew : w (-c) (-c) = !₂[1, -(2 * c), 3 * c ^ 2] := vec_ext rfl (by ring) (by ring)
  have eT1 : T (-c) (-c) (c / 2) = !₂[1, -(5 * c / 4), 3 * c ^ 2 / 4] :=
    vec_ext rfl (by ring) (by ring)
  have eT2 : T (-c) (c / 2) (1 + c) = !₂[1, 1 / 2 - c / 4, 3 * c ^ 2 / 4] :=
    vec_ext rfl (by ring) (by ring)
  have eV : V (-c) (1 + c) = !₂[0, 1, 2 + c] := vec_ext rfl rfl (by ring)
  have n0 := w_ne_zero (-c) (-c)
  have n1 := T_ne_zero (-c) (-c) (c / 2)
  have n2 := T_ne_zero (-c) (c / 2) (1 + c)
  have n3 := V_ne_zero (-c) (1 + c)
  rw [ew] at n0 ⊢; rw [eT1] at n1 ⊢; rw [eT2] at n2 ⊢; rw [eV] at n3 ⊢
  set d₁ := 1 + 5 * c ^ 2 / 2 + 9 * c ^ 4 / 4 with hd₁
  set r₁ := 3 * c / 4 * (3 * c ^ 2 + c / 2 + 1) with hr₁
  set d₂ := 1 - 5 * c / 4 * (1 / 2 - c / 4) + 9 * c ^ 4 / 16 with hd₂
  set r₂ := (1 / 2 + c) * (1 + 9 * c ^ 4 / 32) with hr₂
  set d₃ := 1 / 2 - c / 4 + (2 + c) * (3 * c ^ 2 / 4) with hd₃
  set r₃ := 5 / 2 + 4 * c / 5 with hr₃
  have r₁0 : 0 < r₁ := by positivity
  have r₂0 : 0 < r₂ := by positivity
  have r₃0 : 0 < r₃ := by positivity
  have d₁0 : 0 < d₁ := by positivity
  have d₂0 : 0 < d₂ := by
    have : 0 ≤ 9 * c ^ 4 / 16 := by positivity
    rw [hd₂]; nlinarith
  have d₃0 : 0 < d₃ := by
    have : 0 ≤ (2 + c) * (3 * c ^ 2 / 4) := by positivity
    rw [hd₃]; linarith
  have a1 : angle (!₂[1, -(2 * c), 3 * c ^ 2] : E3) !₂[1, -(5 * c / 4), 3 * c ^ 2 / 4] ≤
      acot (d₁ / r₁) := by
    refine angle_vec_le n0 n1 (by positivity) r₁0.le ?_ ?_
    · have : 0 ≤ 9 * c ^ 3 / 16 * (3 * (c - 11 / 24) ^ 2 + 71 / 192) := by positivity
      rw [hr₁]; linarith
    · rw [div_mul_cancel₀ _ r₁0.ne', hd₁]; linarith
  have a2 : angle (!₂[1, -(5 * c / 4), 3 * c ^ 2 / 4] : E3)
      !₂[1, 1 / 2 - c / 4, 3 * c ^ 2 / 4] ≤ acot (d₂ / r₂) := by
    refine angle_vec_le n1 n2 (by positivity) r₂0.le ?_ ?_
    · have : 0 ≤ (1 / 2 + c) ^ 2 * (9 * c ^ 4 / 32) ^ 2 := by positivity
      rw [hr₂]; linarith
    · rw [div_mul_cancel₀ _ r₂0.ne', hd₂]; linarith
  have a3 : angle (!₂[1, 1 / 2 - c / 4, 3 * c ^ 2 / 4] : E3) !₂[0, 1, 2 + c] ≤
      acot (d₃ / r₃) := by
    refine angle_vec_le n2 n3 (by positivity) r₃0.le ?_ ?_
    · have : 0 ≤ c ^ 2 * (1 - c) * (1 + c) := by positivity
      rw [hr₃]; nlinarith [sq_nonneg c]
    · rw [div_mul_cancel₀ _ r₃0.ne', hd₃]; linarith
  have a4 : angle (!₂[0, 1, 2 + c] : E3) N ≤ acot (2 + c) :=
    angle_vec_le n3 N_ne_zero (by positivity) zero_le_one (by nlinarith) (by linarith)
  have s12 : acot (d₁ / r₁) + acot (d₂ / r₂) ≤ acot (3 / 5 - 4 / 5 * c) := by
    refine acot_add_acot_le (by positivity) ?_
    have e : d₁ / r₁ * (d₂ / r₂) - 1 - (3 / 5 - 4 / 5 * c) * (d₁ / r₁ + d₂ / r₂) =
        (d₁ * d₂ - r₁ * r₂ - (3 / 5 - 4 / 5 * c) * (d₁ * r₂ + d₂ * r₁)) / (r₁ * r₂) := by
      field_simp
    have : 0 ≤ (d₁ * d₂ - r₁ * r₂ - (3 / 5 - 4 / 5 * c) * (d₁ * r₂ + d₂ * r₁)) / (r₁ * r₂) := by
      refine div_nonneg ?_ (by positivity)
      have := poly_I h0.le hu
      rw [hd₁, hd₂, hr₁, hr₂]; linarith
    linarith
  have s34 : acot (d₃ / r₃) + acot (2 + c) ≤ acot (-(3 / 5 - 4 / 5 * c) + 1 / 20) := by
    refine acot_add_acot_le (by positivity) ?_
    have e : d₃ / r₃ * (2 + c) - 1 - (-(3 / 5 - 4 / 5 * c) + 1 / 20) * (d₃ / r₃ + (2 + c)) =
        (d₃ * (2 + c) - r₃ - (-(3 / 5 - 4 / 5 * c) + 1 / 20) * (d₃ + (2 + c) * r₃)) / r₃ := by
      field_simp
    have : 0 ≤ (d₃ * (2 + c) - r₃ - (-(3 / 5 - 4 / 5 * c) + 1 / 20) * (d₃ + (2 + c) * r₃)) /
        r₃ := by
      refine div_nonneg ?_ r₃0.le
      have := poly_II h0.le hu
      rw [hd₃, hr₃]; linarith
    linarith
  have hs : acot (-(3 / 5 - 4 / 5 * c) + 1 / 20) < acot (-(3 / 5 - 4 / 5 * c)) :=
    acot_strictAnti (by linarith)
  have := acot_add_acot_neg (3 / 5 - 4 / 5 * c)
  linarith

/-- The case `a ≤ -1`. -/
theorem start_lt_pi_of_one_le {c : ℝ} (h1 : 1 ≤ c) :
    G (-c) (c / 2) (-c) + G (-c) (3 * c / 2) (c / 2) + H (-c) (3 * c / 2) < π := by
  rw [start_eq (-c) (by linarith) (by linarith)]
  have ew : w (-c) (-c) = !₂[1, -(2 * c), 3 * c ^ 2] := vec_ext rfl (by ring) (by ring)
  have eT1 : T (-c) (-c) (c / 2) = !₂[1, -(5 * c / 4), 3 * c ^ 2 / 4] :=
    vec_ext rfl (by ring) (by ring)
  have eT2 : T (-c) (c / 2) (3 * c / 2) = !₂[1, 0, 3 * c ^ 2 / 4] :=
    vec_ext rfl (by ring) (by ring)
  have eV : V (-c) (3 * c / 2) = !₂[0, 1, 2 * c] := vec_ext rfl rfl (by ring)
  have n0 := w_ne_zero (-c) (-c)
  have n1 := T_ne_zero (-c) (-c) (c / 2)
  have n2 := T_ne_zero (-c) (c / 2) (3 * c / 2)
  have n3 := V_ne_zero (-c) (3 * c / 2)
  rw [ew] at n0 ⊢; rw [eT1] at n1 ⊢; rw [eT2] at n2 ⊢; rw [eV] at n3 ⊢
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 ≤ e ∧ c = 1 + e := ⟨c - 1, by linarith, by ring⟩
  have a1 : angle (!₂[1, -(2 * (1 + e)), 3 * (1 + e) ^ 2] : E3)
      !₂[1, -(5 * (1 + e) / 4), 3 * (1 + e) ^ 2 / 4] ≤ acot (3 / 2) := by
    refine angle_vec_le (R := 3 * (1 + e) / 4 * (3 * (1 + e) ^ 2 + 3 / 2)) n0 n1 (by norm_num)
      (by positivity) ?_ ?_
    · have : 0 ≤ 9 * (1 + e) ^ 2 / 16 * (5 / 4) := by positivity
      linarith
    · have : 0 ≤ e ^ 4 := by positivity
      nlinarith [mul_nonneg he (sq_nonneg e), mul_nonneg he (sq_nonneg (e - 1)), sq_nonneg e]
  have a2 : angle (!₂[1, -(5 * (1 + e) / 4), 3 * (1 + e) ^ 2 / 4] : E3)
      !₂[1, 0, 3 * (1 + e) ^ 2 / 4] ≤ acot (9 / 10) := by
    refine angle_vec_le (R := 10 / 9 * (1 + 9 * (1 + e) ^ 4 / 16)) n1 n2 (by norm_num)
      (by positivity) ?_ (by linarith)
    have h2 : 25 * (1 + e) ^ 2 / 16 ≤ 100 / 81 * (1 + 9 * (1 + e) ^ 4 / 16) := by
      nlinarith [sq_nonneg ((1 + e) ^ 2 - 9 / 8)]
    have h3 : 0 ≤ 1 + 9 * (1 + e) ^ 4 / 16 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  have a3 : angle (!₂[1, 0, 3 * (1 + e) ^ 2 / 4] : E3) !₂[0, 1, 2 * (1 + e)] ≤
      acot (3 * (1 + e) / 5) := by
    refine angle_vec_le (R := 5 * (1 + e) ^ 2 / 2) n2 n3 (by positivity) (by positivity) ?_
      (by linarith)
    nlinarith [pow_nonneg he 3, pow_nonneg he 4, sq_nonneg e]
  have a4 : angle (!₂[0, 1, 2 * (1 + e)] : E3) N ≤ acot (2 * (1 + e)) :=
    angle_vec_le n3 N_ne_zero (by positivity) zero_le_one (by nlinarith) (by linarith)
  have s12 : acot (3 / 2) + acot (9 / 10) ≤ acot 0 := acot_add_acot_le (by norm_num) (by norm_num)
  have s34 : acot (3 * (1 + e) / 5) + acot (2 * (1 + e)) ≤ acot (1 / 20) :=
    acot_add_acot_le (by positivity) (by nlinarith)
  have hs : acot (1 / 20) < acot 0 := acot_strictAnti (by norm_num)
  have := acot_zero
  linarith

/-- For every `a` there is a potential on `[a, ∞)` that controls every sweep and is below `π`
to the right of `a`. -/
theorem exists_potential (a : ℝ) : ∃ φ : ℝ → ℝ, (∀ s, 0 ≤ φ s) ∧ (∀ s, a < s → φ s < π) ∧
    ∀ s r, s ≤ r → angle (w a s) (w a r) + φ r ≤ φ s := by
  rcases le_or_gt 0 a with ha | ha
  · exact ⟨H a, H_nonneg a, fun s hs => H_lt_pi ha hs, fun s r h => angle_add_H_le a h⟩
  obtain ⟨c, rfl⟩ : ∃ c, a = -c := ⟨-a, by ring⟩
  have h0 : 0 < c := by linarith
  have start (q : ℝ) (hq : c / 2 ≤ q)
      (h : G (-c) (c / 2) (-c) + G (-c) q (c / 2) + H (-c) q < π) : ∀ s, -c < s →
      Φ (-c) (c / 2) q s < π := by
    intro s hs
    have h2 := angle_add_Φ_le (-c) hq hs.le
    have h3 := angle_nonneg (w (-c) (-c)) (w (-c) s)
    have h4 : Φ (-c) (c / 2) q (-c) = G (-c) (c / 2) (-c) + G (-c) q (c / 2) + H (-c) q := by
      unfold Φ; rw [ite_eq_left (by linarith)]
    linarith
  rcases le_total c 1 with h1 | h1
  · exact ⟨Φ (-c) (c / 2) (1 + c), Φ_nonneg _ _ _,
      start _ (by linarith) (start_lt_pi_of_le_one h0 h1),
      fun s r h => angle_add_Φ_le _ (by linarith) h⟩
  · exact ⟨Φ (-c) (c / 2) (3 * c / 2), Φ_nonneg _ _ _,
      start _ (by linarith) (start_lt_pi_of_one_le h1),
      fun s r h => angle_add_Φ_le _ (by linarith) h⟩

end CyclicUnfolding
