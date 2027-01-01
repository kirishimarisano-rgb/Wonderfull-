module

public import CyclicUnfolding.Arm

/-!
# The arc through the triangles of a star unfolding

A plane through the apex (the origin) crosses a chain of triangles. `St` is the situation at an
edge that the arc crosses, `St.start` is the first triangle and `St.left`, `St.right` and
`St.finish` are the three ways to go on. `expand_vertex`, `expand_flap` and `expand_root` are the
result: in the unfolding, the distance of two vertices is at least their distance in space. This
holds for every image of the apex.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

/-! ### One triangle -/

/-- The planar triangle `A', K', B'` is congruent to `A, K, B` and runs counterclockwise. -/
structure Cong (A K B : E3) (A' K' B' : ℂ) : Prop where
  ab : ‖A' - B'‖ = ‖A - B‖
  ak : ‖A' - K'‖ = ‖A - K‖
  kb : ‖K' - B'‖ = ‖K - B‖
  ccw : 0 < cr (K' - A') (B' - A')

/-- A plane that does not contain the origin supports `S` and contains `A, K, B`. -/
def Supp (S : Set E3) (A K B : E3) : Prop :=
  ∃ (f : E3 →ₗ[ℝ] ℝ) (m : ℝ), 0 < m ∧ f A = m ∧ f K = m ∧ f B = m ∧ ∀ z ∈ S, f z ≤ m

variable {S : Set E3} {A K B : E3} {A' K' B' : ℂ}

theorem Cong.rotate (h : Cong A K B A' K' B') : Cong K B A K' B' A' :=
  ⟨by rw [norm_sub_rev, h.ak, norm_sub_rev], h.kb, by rw [norm_sub_rev, h.ab, norm_sub_rev], by
    have := h.ccw
    simp only [cr, Complex.sub_re, Complex.sub_im] at this ⊢; linarith⟩

theorem Supp.rotate (h : Supp S A K B) : Supp S K B A := by
  obtain ⟨f, m, hm, h1, h2, h3, h4⟩ := h; exact ⟨f, m, hm, h2, h3, h1, h4⟩

theorem det3_rotate (u v w : E3) : det3 v w u = det3 u v w := by simp only [det3]; ring

/-- Linear combinations of two sides have the same inner products in the plane. -/
theorem Cong.inner_eq (h : Cong A K B A' K' B') (x y z t : ℝ) :
    inner ℝ (x • (A' - B') + y • (K' - B')) (z • (A' - B') + t • (K' - B')) =
      inner ℝ (x • (A - B) + y • (K - B)) (z • (A - B) + t • (K - B)) := by
  have h1 : inner ℝ (A' - B') (A' - B') = inner ℝ (A - B) (A - B) := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h.ab]
  have h2 : inner ℝ (K' - B') (K' - B') = inner ℝ (K - B) (K - B) := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h.kb]
  have h3 : inner ℝ (A' - B') (K' - B') = inner ℝ (A - B) (K - B) := by
    have e1 := norm_sub_sq_real (A' - B') (K' - B')
    have e2 := norm_sub_sq_real (A - B) (K - B)
    rw [show A' - B' - (K' - B') = A' - K' by ring, h.ab, h.ak, h.kb] at e1
    rw [show A - B - (K - B) = A - K by abel] at e2
    linarith
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h1, h2, h3, real_inner_comm (A' - B') (K' - B'), real_inner_comm (A - B) (K - B)]

theorem Cong.norm_eq (h : Cong A K B A' K' B') (x y : ℝ) :
    ‖x • (A' - B') + y • (K' - B')‖ = ‖x • (A - B) + y • (K - B)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, h.inner_eq]

theorem Cong.angle_eq (h : Cong A K B A' K' B') (x y z t : ℝ) :
    angle (x • (A' - B') + y • (K' - B')) (z • (A' - B') + t • (K' - B')) =
      angle (x • (A - B) + y • (K - B)) (z • (A - B) + t • (K - B)) :=
  angle_congr (h.norm_eq x y) (h.norm_eq z t) (h.inner_eq x y z t)

theorem Cong.pos (h : Cong A K B A' K' B') : 0 < cr (A' - B') (K' - B') := by
  have := h.ccw
  simp only [cr, Complex.sub_re, Complex.sub_im] at this ⊢; linarith

theorem cr_comb (f b : ℂ) (x y z t : ℝ) :
    cr (x • f + y • b) (z • f + t • b) = (x * t - y * z) * cr f b := by
  simp [cr]; ring

/-! ### The plane -/

theorem inner_crossp (P Q x : E3) : inner ℝ (crossp P Q) x = det3 P Q x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, crossp, det3]
  simp; ring

/-- The sign of `om` from a determinant with a vertex `z` off the plane. -/
theorem om_eq {n x y : E3} (hx : inner ℝ n x = 0) (hy : inner ℝ n y = 0) (z : E3) :
    om n x y * inner ℝ n z = det3 z x y * inner ℝ n n := by
  have := congrArg (inner ℝ n) (cramer n x y z)
  simpa [inner_add_right, inner_smul_right, hx, hy, om] using this

theorem om_pos {n x y z : E3} (hx : inner ℝ n x = 0) (hy : inner ℝ n y = 0) (hz : 0 < inner ℝ n z)
    (h : 0 < det3 z x y) : 0 < om n x y := by
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hz
  refine pos_of_mul_pos_left ?_ hz.le
  rw [om_eq hx hy]; exact mul_pos h (real_inner_self_pos.2 hn)

theorem om_nonneg {n x y z : E3} (hx : inner ℝ n x = 0) (hy : inner ℝ n y = 0)
    (hz : 0 < inner ℝ n z) (h : 0 ≤ det3 z x y) : 0 ≤ om n x y := by
  refine nonneg_of_mul_nonneg_left ?_ hz
  rw [om_eq hx hy]; exact mul_nonneg h real_inner_self_nonneg

/-- The plane meets an edge whose end points are on different sides. -/
theorem exists_crossing {n E F : E3} (hE : inner ℝ n E < 0) (hF : 0 < inner ℝ n F) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ inner ℝ n ((1 - r) • E + r • F) = 0 := by
  have h : 0 < inner ℝ n F - inner ℝ n E := by linarith
  refine ⟨-inner ℝ n E / (inner ℝ n F - inner ℝ n E), div_pos (by linarith) h,
    (div_lt_one h).2 (by linarith), ?_⟩
  simp only [inner_add_right, inner_smul_right]
  field_simp; ring

/-- Beyond a supporting plane there is nothing, so the arc turns towards the origin. -/
theorem turn_of_supp {n c u : E3} (hn : n ≠ 0) (nc : inner ℝ n c = 0) (nu : inner ℝ n u = 0)
    (cu : 0 ≤ om n c u) {f : E3 →ₗ[ℝ] ℝ} {m : ℝ} (hm : 0 < m) (fc : f c = m) (fu : f u = 0)
    {d : E3} (nd : inner ℝ n d = 0) (fd : f d ≤ m) : 0 ≤ om n u (d - c) := by
  have e := congrArg f (om_rel hn nc nu (show inner ℝ n (d - c) = 0 by
    rw [inner_sub_right, nd, nc, sub_zero]))
  simp only [map_add, map_smul, map_sub, map_zero, fc, fu, smul_eq_mul, mul_zero, add_zero] at e
  have := mul_nonneg cu (sub_nonneg.2 fd)
  exact nonneg_of_mul_nonneg_left (b := m) (by linarith) hm

/-! ### Crossing an edge -/

/-- The arc from `p` to `q` in the plane with normal `n` crosses the edge from `E` to `F`, which
have positions `E'` and `F'`. The next triangle is on the right of this edge. -/
def St (S : Set E3) (n p q : E3) (p' : ℂ) (E F : E3) (E' F' : ℂ) : Prop :=
  ∃ (r : ℝ) (u : E3) (u' : ℂ), 0 < r ∧ r < 1 ∧ inner ℝ n ((1 - r) • E + r • F) = 0 ∧
    inner ℝ n u = 0 ∧ (0 < om n ((1 - r) • E + r • F) u ∨ u = (1 - r) • E + r • F) ∧
    (∀ d ∈ convexHull ℝ S, inner ℝ n d = 0 → 0 < om n ((1 - r) • E + r • F) d →
      0 ≤ om n u (d - ((1 - r) • E + r • F))) ∧
    angle u' (E' - F') = angle u (E - F) ∧ 0 < cr (E' - F') u' ∧
    Inv n p (q - p) ((1 - r) • E + r • F) u p' ((1 - r) • E' + r • F') u'

variable {n p q E F G : E3} {p' E' F' G' : ℂ}

theorem right_ne_zero_of_cr {f z : ℂ} (h : 0 < cr f z) : z ≠ 0 := fun h0 => by
  simp [h0, cr] at h

/-- The first triangle: from its vertex `p` to the opposite edge. -/
theorem St.start (hE : inner ℝ n E < 0) (hF : 0 < inner ℝ n F) (np : inner ℝ n p = 0)
    (hc : Cong F p E F' p' E') (h : p = 0 ∨ (0 < det3 F p E ∧ Supp S F p E)) :
    St S n p q p' E F E' F' := by
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hF
  obtain ⟨r, h0, h1, nc⟩ := exists_crossing hE hF
  have hc' := hc.rotate.rotate
  have e : (1 - r) • E + r • F - p = (1 - r) • (E - F) + (-1 : ℝ) • (p - F) := by module
  have e' : (1 - r) • E' + r • F' - p' = (1 - r) • (E' - F') + (-1 : ℝ) • (p' - F') := by module
  have f : E - F = (1 : ℝ) • (E - F) + (0 : ℝ) • (p - F) := by module
  have f' : E' - F' = (1 : ℝ) • (E' - F') + (0 : ℝ) • (p' - F') := by module
  have hr : 0 < 1 - r := by linarith
  -- the triangle with the edge `E F` first, seen from `F`
  have hq : Cong p E F p' E' F' := hc.rotate
  have cg (x y z t : ℝ) : angle (x • (E' - F') + y • (p' - F')) (z • (E' - F') + t • (p' - F')) =
      angle (x • (E - F) + y • (p - F)) (z • (E - F) + t • (p - F)) := by
    have := hq.angle_eq y x t z
    rwa [add_comm, add_comm (t • _), add_comm (y • _), add_comm (t • (p - F))] at this
  have cn (x y : ℝ) : ‖x • (E' - F') + y • (p' - F')‖ = ‖x • (E - F) + y • (p - F)‖ := by
    have := hq.norm_eq y x
    rwa [add_comm, add_comm (y • _)] at this
  have side : 0 < cr (E' - F') ((1 - r) • E' + r • F' - p') := by
    rw [e']; nth_rewrite 1 [f']; rw [cr_comb]
    have := hc.ccw
    simp only [cr, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
  have hnorm : ‖(1 - r) • E' + r • F' - p'‖ = ‖(1 - r) • E + r • F - p‖ := by rw [e, e', cn]
  have hne : (1 - r) • E + r • F - p ≠ 0 :=
    norm_ne_zero_iff.1 (hnorm ▸ norm_ne_zero_iff.2 (right_ne_zero_of_cr side))
  have nu : inner ℝ n ((1 - r) • E + r • F - p) = 0 := by rw [inner_sub_right, nc, np, sub_zero]
  have cu : 0 < om n ((1 - r) • E + r • F) ((1 - r) • E + r • F - p) ∨
      (1 - r) • E + r • F - p = (1 - r) • E + r • F := by
    rcases h with h | ⟨h, -⟩
    · right; rw [h, sub_zero]
    · left
      rw [om_sub, om_self, zero_sub, ← om_swap]
      refine om_pos np nc hF ?_
      have : det3 F p ((1 - r) • E + r • F) = (1 - r) * det3 F p E := by
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_pos hr h
  refine ⟨r, _, _, h0, h1, nc, nu, cu, fun d hd nd cd => ?_, ?_, side, Inv.start hnorm hne⟩
  · rcases h with h | ⟨-, g, m, hm, h1, h2, h3, h4⟩
    · rw [h, sub_zero, om_sub, om_self, sub_zero]; exact cd.le
    · refine turn_of_supp hn nc nu (cu.elim le_of_lt fun h => by rw [h, om_self]) (f := g) hm
        ?_ ?_ nd ?_
      · simp only [map_add, map_smul, h1, h3, smul_eq_mul]; ring
      · simp only [map_add, map_sub, map_smul, h1, h2, h3, smul_eq_mul]; ring
      · exact convexHull_min (fun z hz => h4 z hz) (convex_halfSpace_le g.isLinear m) hd
  · rw [e, e']; nth_rewrite 2 [f']; nth_rewrite 2 [f]; rw [cg]

/-- The common part of the next step: from the edge `E F` to a point of the triangle `E, G, F`. -/
theorem St.move (h : St S n p q p' E F E' F') (hF : 0 < inner ℝ n F) (np : inner ℝ n p = 0)
    (nq : inner ℝ n q = 0) (hq : 0 < det3 E q F) (hp : 0 ≤ det3 F p E)
    (hc : Cong E G F E' G' F') (hd : 0 < det3 E G F) (hE : E ∈ S) (hG : G ∈ S) (hF' : F ∈ S)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x + y ≤ 1)
    (nd : inner ℝ n (x • E + y • G + (1 - x - y) • F) = 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : E3, v = (x - 1 + r) • (E - F) + y • (G - F) ∧
      ∃ v' : ℂ, v' = (x - 1 + r) • (E' - F') + y • (G' - F') ∧ inner ℝ n v = 0 ∧
      0 < om n (x • E + y • G + (1 - x - y) • F) v ∧
      Inv n p (q - p) (x • E + y • G + (1 - x - y) • F) v p'
        (x • E' + y • G' + (1 - x - y) • F') v' := by
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hF
  obtain ⟨r, u, u', h0, h1, nc, nu, cu, turn, ang, side, inv⟩ := h
  have e : x • E + y • G + (1 - x - y) • F - ((1 - r) • E + r • F) =
      (x - 1 + r) • (E - F) + y • (G - F) := by module
  have e' : x • E' + y • G' + (1 - x - y) • F' - ((1 - r) • E' + r • F') =
      (x - 1 + r) • (E' - F') + y • (G' - F') := by module
  have f : E - F = (1 : ℝ) • (E - F) + (0 : ℝ) • (G - F) := by module
  have f' : E' - F' = (1 : ℝ) • (E' - F') + (0 : ℝ) • (G' - F') := by module
  have hr : 0 < 1 - r := by linarith
  have cd : 0 < om n ((1 - r) • E + r • F) (x • E + y • G + (1 - x - y) • F) := by
    refine om_pos nc nd hF ?_
    have : det3 F ((1 - r) • E + r • F) (x • E + y • G + (1 - x - y) • F) =
        (1 - r) * y * det3 E G F := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; positivity
  have cq : 0 < om n ((1 - r) • E + r • F) q := by
    refine om_pos nc nq hF ?_
    have : det3 F ((1 - r) • E + r • F) q = (1 - r) * det3 E q F := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; positivity
  have pc : 0 ≤ om n p ((1 - r) • E + r • F) := by
    refine om_nonneg np nc hF ?_
    have : det3 F p ((1 - r) • E + r • F) = (1 - r) * det3 F p E := by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; positivity
  have ce : 0 < om n ((1 - r) • E + r • F) (q - p) := by
    rw [om_sub, om_swap n p]; linarith
  have hmem : x • E + y • G + (1 - x - y) • F ∈ convexHull ℝ S := by
    have h := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := ![x, y, 1 - x - y])
      (z := ![E, G, F]) (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three])
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ S (by assumption))
    simpa [Fin.sum_univ_three] using h
  have uv := turn _ hmem nd cd
  have sv : 0 < cr (E' - F') ((x - 1 + r) • (E' - F') + y • (G' - F')) := by
    nth_rewrite 1 [f']; rw [cr_comb]
    have := mul_pos hy hc.pos
    linarith
  refine ⟨r, h0, h1, _, rfl, _, rfl, ?_, ?_, ?_⟩
  · rw [← e, inner_sub_right, nd, nc, sub_zero]
  · rw [← e, om_sub, om_self, zero_sub, ← om_swap]; exact cd
  · rw [← e, ← e']
    refine inv.step hn nc nu nd (by rw [inner_sub_right, nq, np, sub_zero])
      (right_ne_zero_of_cr side) cu cd ce uv ?_ ?_
    · rw [e, e', hc.norm_eq]
    · rw [e', angle_same_side side sv, ang, e]
      have h2 : angle ((x - 1 + r) • (E' - F') + y • (G' - F')) (E' - F') =
          angle ((x - 1 + r) • (E - F) + y • (G - F)) (E - F) := by
        nth_rewrite 2 [f']; nth_rewrite 2 [f]; rw [hc.angle_eq]
      rw [h2, abs_le]
      have t1 := angle_le_angle_add_angle u ((x - 1 + r) • (E - F) + y • (G - F)) (E - F)
      have t2 := angle_le_angle_add_angle ((x - 1 + r) • (E - F) + y • (G - F)) u (E - F)
      rw [angle_comm _ u] at t2
      constructor <;> linarith

/-- The arc ends at the vertex `G`. -/
theorem St.finish (h : St S n p q p' E F E' F') (hF : 0 < inner ℝ n F) (np : inner ℝ n p = 0)
    (nq : inner ℝ n q = 0) (hq : 0 < det3 E q F) (hp : 0 ≤ det3 F p E)
    (hc : Cong E q F E' G' F') (hE : E ∈ S) (hG : q ∈ S) (hF' : F ∈ S) :
    ‖q - p‖ ≤ ‖G' - p'‖ := by
  have e : (0 : ℝ) • E + (1 : ℝ) • q + (1 - 0 - 1 : ℝ) • F = q := by module
  have e' : (0 : ℝ) • E' + (1 : ℝ) • G' + (1 - 0 - 1 : ℝ) • F' = G' := by module
  obtain ⟨r, h0, h1, v, -, v', hv', -, -, inv⟩ := h.move hF np nq hq hp hc hq hE hG hF' (x := 0)
    (y := 1) le_rfl one_pos (by norm_num) (by rw [e]; exact nq)
  rw [e, e'] at inv
  refine inv.finish ?_
  have : 0 < cr (E' - F') v' := by
    rw [hv', show E' - F' = (1 : ℝ) • (E' - F') + (0 : ℝ) • (G' - F') by module]
    have := hc.pos
    simp only [cr, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] at this ⊢
    linarith
  exact right_ne_zero_of_cr this

/-- The arc leaves through the edge `G F`. -/
theorem St.right (h : St S n p q p' E F E' F') (hF : 0 < inner ℝ n F) (np : inner ℝ n p = 0)
    (nq : inner ℝ n q = 0) (hq : 0 < det3 E q F) (hp : 0 ≤ det3 F p E)
    (hc : Cong E G F E' G' F') (hd : 0 < det3 E G F) (hs : Supp S E G F) (hE : E ∈ S)
    (hG : G ∈ S) (hF' : F ∈ S) (nG : inner ℝ n G < 0) : St S n p q p' G F G' F' := by
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hF
  obtain ⟨s, s0, s1, ns⟩ := exists_crossing nG hF
  have e : (0 : ℝ) • E + (1 - s) • G + (1 - 0 - (1 - s)) • F = (1 - s) • G + s • F := by module
  have e' : (0 : ℝ) • E' + (1 - s) • G' + (1 - 0 - (1 - s)) • F' = (1 - s) • G' + s • F' := by
    module
  obtain ⟨r, h0, h1, v, rfl, v', rfl, nv, cv, inv⟩ := h.move hF np nq hq hp hc hd hE hG hF'
    (x := 0) (y := 1 - s) le_rfl (by linarith) (by linarith) (by rw [e]; exact ns)
  rw [e] at cv
  rw [e, e'] at inv
  have b : G - F = (0 : ℝ) • (E - F) + (1 : ℝ) • (G - F) := by module
  have b' : G' - F' = (0 : ℝ) • (E' - F') + (1 : ℝ) • (G' - F') := by module
  refine ⟨s, _, _, s0, s1, ns, nv, Or.inl cv, fun d hd nd _ => ?_, ?_, ?_, inv⟩
  · obtain ⟨g, m, hm, h2, h3, h4, h5⟩ := hs
    refine turn_of_supp hn ns nv cv.le (f := g) hm ?_ ?_ nd ?_
    · simp only [map_add, map_smul, h3, h4, smul_eq_mul]; ring
    · simp only [map_add, map_sub, map_smul, h2, h3, h4, smul_eq_mul]; ring
    · exact convexHull_min (fun z hz => h5 z hz) (convex_halfSpace_le g.isLinear m) hd
  · nth_rewrite 2 [b']; nth_rewrite 2 [b]; rw [hc.angle_eq]
  · nth_rewrite 1 [b']; rw [cr_comb]
    have := hc.pos
    have : 0 < (0 * (1 - s) - 1 * (0 - 1 + r)) := by linarith
    positivity

/-- The arc leaves through the edge `E G`. -/
theorem St.left (h : St S n p q p' E F E' F') (hF : 0 < inner ℝ n F) (nE : inner ℝ n E < 0)
    (np : inner ℝ n p = 0) (nq : inner ℝ n q = 0) (hq : 0 < det3 E q F) (hp : 0 ≤ det3 F p E)
    (hc : Cong E G F E' G' F') (hd : 0 < det3 E G F) (hs : Supp S E G F) (hE : E ∈ S)
    (hG : G ∈ S) (hF' : F ∈ S) (nG : 0 < inner ℝ n G) : St S n p q p' E G E' G' := by
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hF
  obtain ⟨s, s0, s1, ns⟩ := exists_crossing nE nG
  have e : (1 - s) • E + s • G + (1 - (1 - s) - s) • F = (1 - s) • E + s • G := by module
  have e' : (1 - s) • E' + s • G' + (1 - (1 - s) - s) • F' = (1 - s) • E' + s • G' := by module
  obtain ⟨r, h0, h1, v, rfl, v', rfl, nv, cv, inv⟩ := h.move hF np nq hq hp hc hd hE hG hF'
    (x := 1 - s) (y := s) (by linarith) s0 (by linarith) (by rw [e]; exact ns)
  rw [e] at cv
  rw [e, e'] at inv
  have b : E - G = (1 : ℝ) • (E - F) + (-1 : ℝ) • (G - F) := by module
  have b' : E' - G' = (1 : ℝ) • (E' - F') + (-1 : ℝ) • (G' - F') := by module
  refine ⟨s, _, _, s0, s1, ns, nv, Or.inl cv, fun d hd nd _ => ?_, ?_, ?_, inv⟩
  · obtain ⟨g, m, hm, h2, h3, h4, h5⟩ := hs
    refine turn_of_supp hn ns nv cv.le (f := g) hm ?_ ?_ nd ?_
    · simp only [map_add, map_smul, h2, h3, smul_eq_mul]; ring
    · simp only [map_add, map_sub, map_smul, h2, h3, h4, smul_eq_mul]; ring
    · exact convexHull_min (fun z hz => h5 z hz) (convex_halfSpace_le g.isLinear m) hd
  · rw [b, b', hc.angle_eq]
  · rw [b', cr_comb]
    have := hc.pos
    have : 0 < (1 * s - -1 * (1 - s - 1 + r)) := by linarith
    positivity

end CyclicUnfolding
