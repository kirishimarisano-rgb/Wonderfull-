module

public import CyclicUnfolding.Layout
public import Mathlib.Analysis.Complex.Angle

/-!
# Plane sections become straighter when they are unfolded

This is the arm lemma of Cauchy, in the form of Schur, prepared for the star unfolding. A plane
through the apex meets the other faces of a convex polyhedron in a convex arc. In the unfolding the
arc keeps its lengths, and it turns at every edge at most as much as in space. So the distance of
its end points does not decrease.

The apex is the origin. `Inv` is the invariant along the arc, and `Inv.step` is one more edge.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

/-! ### Angles -/

section angles
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- If `v' g` is the smaller angle and `v'` has the length of `v`, its projection is longer. -/
theorem inner_le_of_angle {v e : V} {v' g : W} (hv : ‖v'‖ = ‖v‖) (hg : ‖g‖ = 1)
    (h : angle v' g ≤ angle v e) : inner ℝ v e ≤ ‖e‖ * inner ℝ v' g := by
  rw [← cos_angle_mul_norm_mul_norm v e, ← cos_angle_mul_norm_mul_norm v' g, hg, hv]
  have := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg v' g) (angle_le_pi v e) h
  have := mul_le_mul_of_nonneg_right this (mul_nonneg (norm_nonneg v) (norm_nonneg e))
  linarith

theorem angle_congr {x y : V} {x' y' : W} (hx : ‖x'‖ = ‖x‖) (hy : ‖y'‖ = ‖y‖)
    (h : inner ℝ x' y' = inner ℝ x y) : angle x' y' = angle x y := by
  unfold angle; rw [hx, hy, h]

/-- Between two directions of the plane there is one that divides the angle as prescribed. -/
theorem exists_between {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {φ ψ : ℝ} (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ)
    (h : angle x y ≤ φ + ψ) : ∃ g : ℂ, ‖g‖ = 1 ∧ angle x g ≤ φ ∧ angle g y ≤ ψ := by
  have unit {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have pos {z : ℂ} (hz : z ≠ 0) : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz)
  rcases le_or_gt (angle x y) φ with h1 | h1
  · refine ⟨(‖y‖⁻¹ : ℝ) • y, unit hy, ?_, ?_⟩
    · rwa [angle_smul_right_of_pos _ _ (pos hy)]
    · rw [angle_smul_left_of_pos _ _ (pos hy), angle_self hy]; exact hψ
  -- a linear combination of `x` and `y`, unless they are opposite
  by_cases h2 : angle x y = π
  · obtain ⟨-, r, hr, rfl⟩ := angle_eq_pi_iff.1 h2
    have hφ' : φ < π := h2 ▸ h1
    have e1 : angle x (x * Complex.exp (φ * Complex.I)) = φ := by
      rw [Complex.angle_eq_abs_arg hx (mul_ne_zero hx (Complex.exp_ne_zero _)),
        div_mul_cancel_left₀ hx, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
        Complex.arg_exp_mul_I, toIocMod_eq_self two_pi_pos |>.2, abs_neg, abs_of_nonneg hφ]
      constructor <;> linarith [pi_pos]
    have nz : x * Complex.exp (φ * Complex.I) ≠ 0 := mul_ne_zero hx (Complex.exp_ne_zero _)
    refine ⟨(‖x * Complex.exp (φ * Complex.I)‖⁻¹ : ℝ) • (x * Complex.exp (φ * Complex.I)),
      unit nz, ?_, ?_⟩
    · rw [angle_smul_right_of_pos _ _ (pos nz), e1]
    · rw [angle_smul_left_of_pos _ _ (pos nz), angle_smul_right_of_neg _ _ hr, angle_neg_right,
        angle_comm, e1]
      linarith
  · have hlt : angle x y < π := lt_of_le_of_ne (angle_le_pi x y) h2
    have nz (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 1) : (1 - t) • x + t • y ≠ 0 := by
      intro h0'
      rcases h0.eq_or_lt with rfl | h0
      · exact hx (by simpa using h0')
      · apply h2
        have : y = (-((1 - t) / t)) • x := by
          have : t • y = (-(1 - t)) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0'
          rw [show -((1 - t) / t) = t⁻¹ * -(1 - t) by field_simp, mul_smul, ← this, smul_smul,
            inv_mul_cancel₀ h0.ne', one_smul]
        rcases ht.eq_or_lt with rfl | ht
        · simp at this; exact absurd this hy
        · exact angle_eq_pi_iff.2 ⟨hx, _, by
            have := div_pos (sub_pos.2 ht) h0; linarith, this⟩
    have cont : ContinuousOn (fun t : ℝ => angle x ((1 - t) • x + t • y)) (Set.Icc 0 1) := by
      intro t ht
      have h3 : ContinuousAt (fun p : ℂ × ℂ => angle p.1 p.2) (x, (1 - t) • x + t • y) :=
        continuousAt_angle hx (nz t ht.1 ht.2)
      have h4 : Continuous fun t : ℝ => (x, (1 - t) • x + t • y) := by fun_prop
      exact (ContinuousAt.comp (f := fun t : ℝ => (x, (1 - t) • x + t • y)) h3
        h4.continuousAt).continuousWithinAt
    obtain ⟨t, ht, h3⟩ := intermediate_value_Icc zero_le_one cont
      (show φ ∈ Set.Icc _ _ by simpa [angle_self hx] using ⟨hφ, h1.le⟩)
    have h3' : angle x ((1 - t) • x + t • y) = φ := h3
    have h4 := angle_add_eq_of_between (sub_nonneg.2 ht.2) ht.1 (nz t ht.1 ht.2) rfl
    refine ⟨(‖(1 - t) • x + t • y‖⁻¹ : ℝ) • ((1 - t) • x + t • y), unit (nz t ht.1 ht.2), ?_, ?_⟩
    · rw [angle_smul_right_of_pos _ _ (pos (nz t ht.1 ht.2)), h3']
    · rw [angle_smul_left_of_pos _ _ (pos (nz t ht.1 ht.2))]; linarith

/-- Two directions on the same side of a line in the plane. -/
theorem angle_same_side {f x y : ℂ} (hx : 0 < cr f x) (hy : 0 < cr f y) :
    angle x y = |angle x f - angle y f| := by
  have key {x y : ℂ} (hx : 0 < cr f x) (hy : 0 < cr f y) (h : 0 ≤ cr x y) :
      angle f x + angle x y = angle f y := by
    refine angle_add_eq_of_between (a := cr x y / cr f y) (b := cr f x / cr f y)
      (div_nonneg h hy.le) (div_nonneg hx.le hy.le) (fun h0 => by simp [h0, cr] at hx) ?_
    have h0 := hy.ne'
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      field_simp; simp only [cr]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      field_simp; simp only [cr]; ring
  rw [angle_comm x f, angle_comm y f]
  rcases le_total 0 (cr x y) with h | h
  · have := key hx hy h
    rw [abs_of_nonpos] <;> linarith [angle_nonneg x y]
  · have := key hy hx (by unfold cr at h ⊢; linarith)
    rw [angle_comm y x] at this
    rw [abs_of_nonneg] <;> linarith [angle_nonneg x y]

end angles

/-! ### Directions in a plane through the origin -/

/-- The cross product. -/
noncomputable def crossp (P Q : E3) : E3 :=
  !₂[P 1 * Q 2 - P 2 * Q 1, P 2 * Q 0 - P 0 * Q 2, P 0 * Q 1 - P 1 * Q 0]

/-- The orientation in the plane with normal vector `n`. -/
noncomputable def om (n x y : E3) : ℝ := det3 n x y

theorem om_add (n x y z : E3) : om n x (y + z) = om n x y + om n x z := by
  simp only [om, det3, PiLp.add_apply]; ring

theorem om_sub (n x y z : E3) : om n x (y - z) = om n x y - om n x z := by
  simp only [om, det3, PiLp.sub_apply]; ring

theorem om_smul (n x y : E3) (r : ℝ) : om n x (r • y) = r * om n x y := by
  simp only [om, det3, PiLp.smul_apply, smul_eq_mul]; ring

theorem om_swap (n x y : E3) : om n y x = -om n x y := by simp only [om, det3]; ring

theorem om_self (n x : E3) : om n x x = 0 := by simp only [om, det3]; ring

/-- Three vectors orthogonal to `n ≠ 0` are linearly dependent. -/
theorem om_rel {n x y z : E3} (hn : n ≠ 0) (hx : inner ℝ n x = 0) (hy : inner ℝ n y = 0)
    (hz : inner ℝ n z = 0) : om n y z • x + om n z x • y + om n x y • z = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hx hy hz
  have h0 : det3 x y z = 0 := by
    have h (i : Fin 3) : det3 x y z * n i = 0 := by
      fin_cases i <;> simp only [det3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination (y 1 * z 2 - y 2 * z 1) * hx + (z 1 * x 2 - z 2 * x 1) * hy +
          (x 1 * y 2 - x 2 * y 1) * hz
      · linear_combination (y 2 * z 0 - y 0 * z 2) * hx + (z 2 * x 0 - z 0 * x 2) * hy +
          (x 2 * y 0 - x 0 * y 2) * hz
      · linear_combination (y 0 * z 1 - y 1 * z 0) * hx + (z 0 * x 1 - z 1 * x 0) * hy +
          (x 0 * y 1 - x 1 * y 0) * hz
    by_contra hne
    exact hn (by ext i; exact (mul_eq_zero.1 (h i)).resolve_left hne)
  unfold det3 at h0
  ext i
  fin_cases i <;> simp [om, det3]
  · linear_combination n 0 * h0
  · linear_combination n 1 * h0
  · linear_combination n 2 * h0

/-- Directions `x, y, z` in a half plane, in this order: the middle one is between the others. -/
theorem between_of_order {n c x y z : E3} (hn : n ≠ 0) (nc : inner ℝ n c = 0)
    (nx : inner ℝ n x = 0) (ny : inner ℝ n y = 0) (nz : inner ℝ n z = 0)
    (cx : 0 < om n c x ∨ x = c) (cy : 0 < om n c y) (cz : 0 < om n c z) (xy : 0 ≤ om n x y)
    (yz : 0 ≤ om n y z) : 0 ≤ om n x z ∧ angle x y + angle y z = angle x z := by
  have cx' : 0 ≤ om n c x := by rcases cx with h | rfl; exacts [h.le, (om_self n _).ge]
  have e := om_rel hn nx ny nz
  have e' : om n y z * om n c x + om n x y * om n c z = om n x z * om n c y := by
    have := congrArg (om n c) e
    simp only [om_add, om_smul] at this
    rw [om_swap n x z] at this
    have h0 : om n c 0 = 0 := by simp [om, det3]
    linarith
  have hxz : 0 ≤ om n x z := by
    refine nonneg_of_mul_nonneg_left ?_ cy
    rw [← e']; positivity
  have y0 : y ≠ 0 := fun h => by rw [h] at cy; simp [om, det3] at cy
  refine ⟨hxz, ?_⟩
  rcases hxz.eq_or_lt with h | h
  · rw [← h, zero_mul] at e'
    have p1 := mul_nonneg yz cx'
    have p2 := mul_nonneg xy cz.le
    have hxy : om n x y = 0 := (mul_eq_zero.1 (by linarith : om n x y * om n c z = 0)).resolve_right
      cz.ne'
    rcases cx with cx | rfl
    · -- `y` is a positive multiple of `x`
      have e1 := om_rel hn nc nx ny
      rw [hxy, zero_smul, zero_add, om_swap n c y] at e1
      have : y = (om n c y / om n c x) • x := by
        rw [div_eq_inv_mul, mul_smul]
        rw [neg_smul, neg_add_eq_zero] at e1
        rw [e1, smul_smul, inv_mul_cancel₀ cx.ne', one_smul]
      have hr : 0 < om n c y / om n c x := div_pos cy cx
      have x0 : x ≠ 0 := fun h => by rw [h] at cx; simp [om, det3] at cx
      rw [this, angle_smul_right_of_pos _ _ hr, angle_smul_left_of_pos _ _ hr, angle_self x0,
        zero_add]
    · exact absurd hxy cy.ne'
  · refine angle_add_eq_of_between (a := om n y z / om n x z) (b := om n x y / om n x z)
      (div_nonneg yz h.le) (div_nonneg xy h.le) y0 ?_
    rw [om_swap n x z] at e
    have : om n x z • y = om n y z • x + om n x y • z := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← e, neg_smul]; abel
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← this, smul_smul,
      inv_mul_cancel₀ h.ne', one_smul]

/-! ### The invariant -/

/-- The invariant at the point `c` of the arc that starts at `p`. The arc arrives in direction `u`,
and the primed letters are the unfolded points and directions.

Either the arc still moves away from its chord, which has direction `e`, and the unfolded arc has
progressed far enough in every direction `g` close to `u'`. Or it approaches the chord, and there
is one such direction `g`. -/
def Inv (n p e c u : E3) (p' c' u' : ℂ) : Prop :=
  (0 ≤ om n u e ∧ ∀ g : ℂ, ‖g‖ = 1 → angle u' g ≤ angle u e →
    inner ℝ (c - p) e ≤ ‖e‖ * inner ℝ (c' - p') g) ∨
  (0 ≤ om n e u ∧ ∃ g : ℂ, ‖g‖ = 1 ∧ angle u' g ≤ angle u e ∧
    inner ℝ (c - p) e ≤ ‖e‖ * inner ℝ (c' - p') g)

theorem exists_unit {z : ℂ} (hz : z ≠ 0) : ∃ g : ℂ, ‖g‖ = 1 ∧ angle z g = 0 := by
  have h : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz)
  refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  · rw [angle_smul_right_of_pos _ _ h, angle_self hz]

theorem Inv.start {n p e c : E3} {p' c' : ℂ} (h : ‖c' - p'‖ = ‖c - p‖) (hc : c - p ≠ 0) :
    Inv n p e c (c - p) p' c' (c' - p') := by
  rcases le_total 0 (om n (c - p) e) with h1 | h1
  · exact Or.inl ⟨h1, fun g hg hg' => inner_le_of_angle h hg hg'⟩
  · have hc' : c' - p' ≠ 0 := norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 hc)
    obtain ⟨g, g1, g2⟩ := exists_unit hc'
    have h2 : angle (c' - p') g ≤ angle (c - p) e := g2 ▸ angle_nonneg _ _
    exact Or.inr ⟨by rw [om_swap]; linarith, g, g1, h2, inner_le_of_angle h g1 h2⟩

/-- One more segment of the arc, from `c` to `d`. -/
theorem Inv.step {n p e c d u : E3} {p' c' d' u' : ℂ} (h : Inv n p e c u p' c' u') (hn : n ≠ 0)
    (nc : inner ℝ n c = 0) (nu : inner ℝ n u = 0) (nd : inner ℝ n d = 0) (ne : inner ℝ n e = 0)
    (hu' : u' ≠ 0) (cu : 0 < om n c u ∨ u = c) (cd : 0 < om n c d) (ce : 0 < om n c e)
    (uv : 0 ≤ om n u (d - c)) (hv : ‖d' - c'‖ = ‖d - c‖)
    (ha : angle u' (d' - c') ≤ angle u (d - c)) : Inv n p e d (d - c) p' d' (d' - c') := by
  have cv : 0 < om n c (d - c) := by rw [om_sub, om_self, sub_zero]; exact cd
  have nv : inner ℝ n (d - c) = 0 := by rw [inner_sub_right, nd, nc, sub_zero]
  have hd : d - c ≠ 0 := fun h0 => by rw [h0] at cv; simp [om, det3] at cv
  have hd' : d' - c' ≠ 0 := norm_ne_zero_iff.1 (hv ▸ norm_ne_zero_iff.2 hd)
  have add {g : ℂ} (h1 : inner ℝ (c - p) e ≤ ‖e‖ * inner ℝ (c' - p') g) (hg : ‖g‖ = 1)
      (h2 : angle (d' - c') g ≤ angle (d - c) e) :
      inner ℝ (d - p) e ≤ ‖e‖ * inner ℝ (d' - p') g := by
    have := inner_le_of_angle hv hg h2
    rw [show d - p = (c - p) + (d - c) by abel, show d' - p' = (c' - p') + (d' - c') by ring,
      inner_add_left, inner_add_left, mul_add]
    linarith
  rcases h with ⟨h1, h2⟩ | ⟨h1, g, hg, h2, h3⟩
  · rcases le_or_gt 0 (om n (d - c) e) with h3 | h3
    · obtain ⟨-, h4⟩ := between_of_order hn nc nu nv ne cu cv ce uv h3
      refine Or.inl ⟨h3, fun g hg hg' => add (h2 g hg ?_) hg hg'⟩
      have := angle_le_angle_add_angle u' (d' - c') g
      linarith
    · obtain ⟨-, h4⟩ := between_of_order hn nc nu ne nv cu ce cv h1 (by rw [om_swap]; linarith)
      obtain ⟨g, g1, g2, g3⟩ := exists_between hu' hd' (angle_nonneg u e)
        (angle_nonneg e (d - c)) (by linarith)
      rw [angle_comm, angle_comm e] at g3
      exact Or.inr ⟨by rw [om_swap]; linarith, g, g1, g3, add (h2 g g1 g2) g1 g3⟩
  · have cu' : 0 < om n c u := by
      refine cu.resolve_right ?_
      rintro rfl
      rw [om_swap] at h1; linarith
    obtain ⟨h4, h5⟩ := between_of_order hn nc ne nu nv (Or.inl ce) cu' cv h1 uv
    have h6 : angle (d' - c') g ≤ angle (d - c) e := by
      have := angle_le_angle_add_angle (d' - c') u' g
      rw [angle_comm (d' - c') u'] at this
      rw [angle_comm e u, angle_comm e] at h5
      linarith
    exact Or.inr ⟨h4, g, hg, h6, add h3 hg h6⟩

/-- At the end of the arc, the invariant compares the chords. -/
theorem Inv.finish {n p q u : E3} {p' q' u' : ℂ} (h : Inv n p (q - p) q u p' q' u')
    (hu' : u' ≠ 0) : ‖q - p‖ ≤ ‖q' - p'‖ := by
  have key {g : ℂ} (hg : ‖g‖ = 1)
      (h : inner ℝ (q - p) (q - p) ≤ ‖q - p‖ * inner ℝ (q' - p') g) :
      ‖q - p‖ ≤ ‖q' - p'‖ := by
    rcases (norm_nonneg (q - p)).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    rw [real_inner_self_eq_norm_mul_norm] at h
    have h1 := real_inner_le_norm (q' - p') g
    rw [hg, mul_one] at h1
    exact (le_of_mul_le_mul_left h h0).trans h1
  rcases h with ⟨-, h⟩ | ⟨-, g, hg, -, h⟩
  · obtain ⟨g, g1, g2⟩ := exists_unit hu'
    exact key g1 (h g g1 (g2 ▸ angle_nonneg _ _))
  · exact key hg h

end CyclicUnfolding
