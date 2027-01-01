module

public import CyclicUnfolding.StarFaces
public import CyclicUnfolding.Layout

/-!
# The star unfolding does not overlap

`IsStarUnfolding` describes the planar layouts of the surface after cutting all edges at the apex.
`IsStarUnfolding.disjoint` shows that no two triangles of such a layout overlap, and
`exists_starUnfolding` shows that there is one.
-/

@[expose] public section

open Real InnerProductGeometry Set Topology

namespace CyclicUnfolding

/-! ### Points of triangles -/

/-- The point with barycentric coordinates `a` in the triangle `P`. -/
def bary {V : Type*} [AddCommGroup V] [Module ℝ V] (a : Fin 3 → ℝ) (P : Fin 3 → V) : V :=
  a 0 • P 0 + a 1 • P 1 + a 2 • P 2

theorem norm_bary_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a b : Fin 3 → ℝ}
    (ha : a 0 + a 1 + a 2 = 1) (hb : b 0 + b 1 + b 2 = 1) (P Q : Fin 3 → V) :
    ‖bary a P - bary b Q‖ ^ 2 = ∑ i, ∑ j, a i * b j * ‖P i - Q j‖ ^ 2 -
      (∑ i, ∑ j, a i * a j * ‖P i - P j‖ ^ 2) / 2 -
      (∑ i, ∑ j, b i * b j * ‖Q i - Q j‖ ^ 2) / 2 := by
  have a0 : a 0 = 1 - a 1 - a 2 := by linarith
  have b0 : b 0 = 1 - b 1 - b 2 := by linarith
  simp only [bary, Fin.sum_univ_three, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_comm (P 0) (P 1), real_inner_comm (P 0) (P 2),
    real_inner_comm (P 1) (P 2), real_inner_comm (Q 0) (Q 1), real_inner_comm (Q 0) (Q 2),
    real_inner_comm (Q 1) (Q 2), real_inner_comm (P _) (Q _), a0, b0]
  ring

/-- If no distance of two corners decreases, no distance of two points decreases. -/
theorem norm_bary_le {P Q : Fin 3 → E3} {P' Q' : Fin 3 → ℂ} {a b : Fin 3 → ℝ}
    (ha : a 0 + a 1 + a 2 = 1) (hb : b 0 + b 1 + b 2 = 1) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (hP : ∀ i j, ‖P' i - P' j‖ = ‖P i - P j‖) (hQ : ∀ i j, ‖Q' i - Q' j‖ = ‖Q i - Q j‖)
    (h : ∀ i j, ‖P i - Q j‖ ≤ ‖P' i - Q' j‖) :
    ‖bary a P - bary b Q‖ ≤ ‖bary a P' - bary b Q'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_bary_sub ha hb, norm_bary_sub ha hb]
  simp only [hP, hQ]
  refine sub_le_sub_right (sub_le_sub_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) _) _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)
    (mul_nonneg (a0 i) (b0 j))

/-- An interior point of a triangle in the plane has positive barycentric coordinates. -/
theorem exists_bary_of_mem_interior {O A B p : ℂ} (hD : cr (A - O) (B - O) ≠ 0)
    (hp : p ∈ interior (tri O A B)) : ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ a 0 + a 1 + a 2 = 1 ∧
      p = bary a ![O, A, B] := by
  obtain ⟨x, y, -, -, -, e⟩ := mem_tri.1 (interior_subset hp)
  have move (v : ℂ) : ∃ s : ℝ, 0 < s ∧ p + s • v ∈ tri O A B := by
    have tend : Filter.Tendsto (fun s : ℝ => p + s • v) (𝓝[>] 0) (𝓝 p) := by
      have : Continuous fun s : ℝ => p + s • v := by fun_prop
      have h := this.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := ((tend.eventually (isOpen_interior.mem_nhds hp)).and
      self_mem_nhdsWithin).exists
    exact ⟨s, hs', interior_subset hs⟩
  have uniq {x y z w : ℝ} (h : O + x • (A - O) + y • (B - O) = O + z • (A - O) + w • (B - O)) :
      x = z ∧ y = w := by
    have h' : x • (A - O) + y • (B - O) = z • (A - O) + w • (B - O) := by
      rw [add_assoc, add_assoc] at h; exact add_left_cancel h
    have h1 := congrArg (fun q => cr q (B - O)) h'
    have h2 := congrArg (fun q => cr (A - O) q) h'
    simp only [cr, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] at h1 h2 hD
    constructor <;> refine mul_right_cancel₀ hD ?_ <;> linarith
  obtain ⟨s, hs, h⟩ := move (-(A - O))
  obtain ⟨x₁, y₁, a1, -, -, e1⟩ := mem_tri.1 h
  obtain ⟨t, ht, h⟩ := move (-(B - O))
  obtain ⟨x₂, y₂, -, a2, -, e2⟩ := mem_tri.1 h
  obtain ⟨r, hr, h⟩ := move (A - O)
  obtain ⟨x₃, y₃, -, -, a3, e3⟩ := mem_tri.1 h
  have b1 := uniq (x := x - s) (y := y) ((show _ = p + s • -(A - O) by rw [e]; module).trans e1)
  have b2 := uniq (x := x) (y := y - t) ((show _ = p + t • -(B - O) by rw [e]; module).trans e2)
  have b3 := uniq (x := x + r) (y := y) ((show _ = p + r • (A - O) by rw [e]; module).trans e3)
  refine ⟨![1 - x - y, x, y], ?_, show 1 - x - y + x + y = 1 by ring, ?_⟩
  · intro i
    fin_cases i
    · change 0 < 1 - x - y; linarith [b3.1, b3.2]
    · change 0 < x; linarith [b1.1]
    · change 0 < y; linarith [b2.2]
  · rw [e]; simp only [bary, Matrix.cons_val]; module

/-- **No distance decreases, so no overlap.** Two triangles in the plane do not overlap if they are
congruent to triangles in space that have no common inner point, and if no distance between a corner
of the one and a corner of the other is smaller than in space. -/
theorem disjoint_of_expand {P Q : Fin 3 → E3} {P' Q' : Fin 3 → ℂ}
    (hP : ∀ i j, ‖P' i - P' j‖ = ‖P i - P j‖) (hQ : ∀ i j, ‖Q' i - Q' j‖ = ‖Q i - Q j‖)
    (h : ∀ i j, ‖P i - Q j‖ ≤ ‖P' i - Q' j‖) (nP : cr (P' 1 - P' 0) (P' 2 - P' 0) ≠ 0)
    (nQ : cr (Q' 1 - Q' 0) (Q' 2 - Q' 0) ≠ 0)
    (hs : ∀ α β : Fin 3 → ℝ, (∀ i, 0 < α i) → (∀ i, 0 < β i) → α 0 + α 1 + α 2 = 1 →
      β 0 + β 1 + β 2 = 1 → bary α P ≠ bary β Q) :
    Disjoint (interior (tri (P' 0) (P' 1) (P' 2))) (interior (tri (Q' 0) (Q' 1) (Q' 2))) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨α, hα, sα, e⟩ := exists_bary_of_mem_interior nP hp
  obtain ⟨β, hβ, sβ, e'⟩ := exists_bary_of_mem_interior nQ hp'
  refine hs α β hα hβ sα sβ (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
  refine (norm_bary_le sα sβ (fun i => (hα i).le) (fun i => (hβ i).le) hP hQ h).trans ?_
  have e1 : bary α P' = p := e.symm
  have e2 : bary β Q' = p := e'.symm
  rw [e1, e2, sub_self, norm_zero]

/-! ### The layout -/

/-- `W` and `X` are the planar positions of the vertices `w 0, …, w m` and of the images of the
apex `D`, after cutting all edges at `D` and flattening the surface. `X l` belongs to the triangle
`w l, D, w (l + 1)`.

Every triangle is congruent to the corresponding face, and all triangles have the same orientation,
so two triangles with a common uncut edge lie on opposite sides of it. Triangles that are not
neighbours may overlap. -/
structure IsStarUnfolding (m : ℕ) (D : E3) (w : ℕ → E3) (T : List (ℕ × ℕ × ℕ)) (W X : ℕ → ℂ) :
    Prop where
  inner : ∀ a k b, (a, k, b) ∈ T → Cong (w a) (w k) (w b) (W a) (W k) (W b)
  flap : ∀ l ≤ m, Cong (w l) D (w (nx m l)) (W l) (X l) (W (nx m l))

/-- The corners of the unfolding: the vertices and the images of the apex. -/
abbrev Corner := ℕ ⊕ ℕ

/-- The corner in space. -/
def spaceCorner (D : E3) (w : ℕ → E3) : Corner → E3 := Sum.elim w fun _ => D

/-- The corner in the plane. -/
def planeCorner (W X : ℕ → ℂ) : Corner → ℂ := Sum.elim W X

/-- The triangles of the unfolding, as lists of corners. -/
def IsStarTriangle (m : ℕ) (T : List (ℕ × ℕ × ℕ)) (t : Fin 3 → Corner) : Prop :=
  (∃ a k b, (a, k, b) ∈ T ∧ t = ![.inl a, .inl k, .inl b]) ∨
    ∃ l ≤ m, t = ![.inl l, .inr l, .inl (nx m l)]

/-- The triangle with the corners `t` in the plane. -/
noncomputable def planeTri (W X : ℕ → ℂ) (t : Fin 3 → Corner) : Set ℂ :=
  tri (planeCorner W X (t 0)) (planeCorner W X (t 1)) (planeCorner W X (t 2))

variable {m : ℕ} {w : ℕ → E3} {T : List (ℕ × ℕ × ℕ)} {W X : ℕ → ℂ}

/-! ### The triangles in space have no common inner point -/

theorem detf_apply (x y z : E3) : detf x y z = det3 x y z := rfl

/-- The sign of a functional at an inner point of a triangle. -/
theorem map_bary (f : E3 →ₗ[ℝ] ℝ) (a : Fin 3 → ℝ) (P : Fin 3 → E3) :
    f (bary a P) = a 0 * f (P 0) + a 1 * f (P 1) + a 2 * f (P 2) := by
  simp [bary]

theorem Triang.inner_disjoint {a b : ℕ} (hT : Triang a b T) (hw : Cone m w) (hb : b ≤ m)
    {t t' : ℕ × ℕ × ℕ} (ht : t ∈ T) (ht' : t' ∈ T) {α β : Fin 3 → ℝ} (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i)
    (h : bary α ![w t.1, w t.2.1, w t.2.2] = bary β ![w t'.1, w t'.2.1, w t'.2.2]) : t = t' := by
  induction hT generalizing t t' α β with
  | edge a => simp at ht
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    have val (x y : ℕ) (t : ℕ × ℕ × ℕ) (γ : Fin 3 → ℝ) :
        detf (w x) (w y) (bary γ ![w t.1, w t.2.1, w t.2.2]) = γ 0 * det3 (w x) (w y) (w t.1) +
          γ 1 * det3 (w x) (w y) (w t.2.1) + γ 2 * det3 (w x) (w y) (w t.2.2) := map_bary _ _ _
    have neg1 {x : ℕ} (h1 : a ≤ x) (h2 : x ≤ k) : det3 (w a) (w k) (w x) ≤ 0 := by
      rcases h1.eq_or_lt with rfl | h1
      · rw [det3_same]
      rcases h2.eq_or_lt with rfl | h2
      · rw [det3_same']
      · exact (hw.acyc (by omega) (by omega) (by omega) (by omega)).le
    have neg2 {x : ℕ} (h1 : k ≤ x) (h2 : x ≤ b) : det3 (w k) (w b) (w x) ≤ 0 := by
      rcases h1.eq_or_lt with rfl | h1
      · rw [det3_same]
      rcases h2.eq_or_lt with rfl | h2
      · rw [det3_same']
      · exact (hw.acyc (by omega) (by omega) (by omega) (by omega)).le
    have pos1 {x : ℕ} (h1 : k < x) (h2 : x ≤ b) : 0 < det3 (w a) (w k) (w x) :=
      hw.cyc (by omega) (by omega) (by omega) (by omega)
    -- the three parts are on different sides of the planes through `a, k` and through `k, b`
    have side1 {t : ℕ × ℕ × ℕ} {γ : Fin 3 → ℝ} (ht : t ∈ T₁) (hγ : ∀ i, 0 < γ i) :
        detf (w a) (w k) (bary γ ![w t.1, w t.2.1, w t.2.2]) ≤ 0 := by
      obtain ⟨x, y, z⟩ := t
      have := t1.mem_lt ht
      rw [val]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (hγ 0).le (neg1 (x := x) (by omega) (by omega))
      have h2 := mul_nonpos_of_nonneg_of_nonpos (hγ 1).le (neg1 (x := y) (by omega) (by omega))
      have h3 := mul_nonpos_of_nonneg_of_nonpos (hγ 2).le (neg1 (x := z) (by omega) (by omega))
      exact add_nonpos (add_nonpos h1 h2) h3
    have side2 {t : ℕ × ℕ × ℕ} {γ : Fin 3 → ℝ} (ht : t ∈ T₂) (hγ : ∀ i, 0 < γ i) :
        detf (w k) (w b) (bary γ ![w t.1, w t.2.1, w t.2.2]) ≤ 0 ∧
        0 < detf (w a) (w k) (bary γ ![w t.1, w t.2.1, w t.2.2]) := by
      obtain ⟨x, y, z⟩ := t
      have := t2.mem_lt ht
      rw [val, val]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (hγ 0).le (neg2 (x := x) (by omega) (by omega))
      have h2 := mul_nonpos_of_nonneg_of_nonpos (hγ 1).le (neg2 (x := y) (by omega) (by omega))
      have h3 := mul_nonpos_of_nonneg_of_nonpos (hγ 2).le (neg2 (x := z) (by omega) (by omega))
      have h4 : 0 ≤ γ 0 * det3 (w a) (w k) (w x) := by
        refine mul_nonneg (hγ 0).le ?_
        rcases this.1.eq_or_lt with h | h
        · rw [← h, det3_same']
        · exact (pos1 h (by omega)).le
      have h5 := mul_pos (hγ 1) (pos1 (x := y) (by omega) (by omega))
      have h6 := mul_pos (hγ 2) (pos1 (x := z) (by omega) (by omega))
      exact ⟨add_nonpos (add_nonpos h1 h2) h3, add_pos (add_pos_of_nonneg_of_pos h4 h5) h6⟩
    have root {γ : Fin 3 → ℝ} (hγ : ∀ i, 0 < γ i) :
        0 < detf (w a) (w k) (bary γ ![w a, w k, w b]) ∧
        0 < detf (w k) (w b) (bary γ ![w a, w k, w b]) := by
      have e1 := val a k (a, k, b) γ
      have e2 := val k b (a, k, b) γ
      simp only [det3_same, det3_same', mul_zero, zero_add, add_zero] at e1 e2
      rw [e1, e2, det3_rotate (w a)]
      exact ⟨mul_pos (hγ 2) (pos1 kb le_rfl), mul_pos (hγ 0) (pos1 kb le_rfl)⟩
    rw [List.mem_cons, List.mem_append] at ht ht'
    rcases ht with rfl | ht | ht <;> rcases ht' with rfl | ht' | ht'
    · rfl
    · have h1 := (root hα).1
      have h2 := side1 ht' hβ
      rw [← h] at h2; linarith
    · have h1 := (root hα).2
      have h2 := (side2 ht' hβ).1
      rw [← h] at h2; linarith
    · have h1 := (root hβ).1
      have h2 := side1 ht hα
      rw [h] at h2; linarith
    · exact ih1 (by omega) ht ht' hα hβ h
    · have h1 := (side2 ht' hβ).2
      have h2 := side1 ht hα
      rw [h] at h2; linarith
    · have h1 := (root hβ).2
      have h2 := (side2 ht hα).1
      rw [h] at h2; linarith
    · have h1 := (side2 ht hα).2
      have h2 := side1 ht' hβ
      rw [← h] at h2; linarith
    · exact ih2 hb ht ht' hα hβ h

/-- **Different triangles of the surface have no common inner point.** -/
theorem space_disjoint (hm : 2 ≤ m) (hw : Cone m w) (hT : Triang 0 m T) {t t' : Fin 3 → Corner}
    (ht : IsStarTriangle m T t) (ht' : IsStarTriangle m T t') {α β : Fin 3 → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (h : bary α (spaceCorner 0 w ∘ t) = bary β (spaceCorner 0 w ∘ t')) : t = t' := by
  -- the plane of a face at the apex
  have zero (l : ℕ) (γ : Fin 3 → ℝ) : detf (w l) (w (nx m l))
      (bary γ (spaceCorner 0 w ∘ ![.inl l, .inr l, .inl (nx m l)])) = 0 := by
    rw [map_bary]
    change γ 0 * det3 _ _ (w l) + γ 1 * detf _ _ 0 + γ 2 * det3 _ _ (w (nx m l)) = 0
    rw [det3_same, det3_same', map_zero]; ring
  have inner_pos {l a k b : ℕ} (hl : l ≤ m) (h : (a, k, b) ∈ T) {γ : Fin 3 → ℝ}
      (hγ : ∀ i, 0 < γ i) : 0 < detf (w l) (w (nx m l))
        (bary γ (spaceCorner 0 w ∘ ![.inl a, .inl k, .inl b])) := by
    have hmem := hT.mem_lt h
    rw [map_bary]
    change 0 < γ 0 * det3 _ _ (w a) + γ 1 * det3 _ _ (w k) + γ 2 * det3 _ _ (w b)
    have h1 := mul_nonneg (hγ 0).le (hw.flap_nonneg (l := l) (x := a) hl (by omega))
    have h2 := mul_nonneg (hγ 1).le (hw.flap_nonneg (l := l) (x := k) hl (by omega))
    have h3 := mul_nonneg (hγ 2).le (hw.flap_nonneg (l := l) (x := b) hl (by omega))
    rcases (show (a ≠ l ∧ a ≠ nx m l) ∨ (k ≠ l ∧ k ≠ nx m l) ∨ (b ≠ l ∧ b ≠ nx m l) by omega)
      with h4 | h4 | h4
    · have := mul_pos (hγ 0) (hw.flap_pos hl (by omega) h4.1 h4.2); linarith
    · have := mul_pos (hγ 1) (hw.flap_pos hl (by omega) h4.1 h4.2); linarith
    · have := mul_pos (hγ 2) (hw.flap_pos hl (by omega) h4.1 h4.2); linarith
  rcases ht with ⟨a, k, b, h1, rfl⟩ | ⟨l, hl, rfl⟩ <;>
    rcases ht' with ⟨a', k', b', h1', rfl⟩ | ⟨l', hl', rfl⟩
  · have e (γ : Fin 3 → ℝ) (x y z : ℕ) : bary γ (spaceCorner 0 w ∘ ![.inl x, .inl y, .inl z]) =
        bary γ ![w x, w y, w z] := rfl
    rw [e, e] at h
    have := hT.inner_disjoint hw le_rfl h1 h1' hα hβ h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this; rfl
  · have := inner_pos hl' h1 hα
    rw [h, zero] at this; exact absurd this (lt_irrefl 0)
  · have := inner_pos hl h1' hβ
    rw [← h, zero] at this; exact absurd this (lt_irrefl 0)
  · by_contra hne
    have hl2 : l' ≠ l := fun h0 => hne (by rw [h0])
    have h0 := zero l α
    rw [h, map_bary] at h0
    change β 0 * det3 _ _ (w l') + β 1 * detf _ _ 0 + β 2 * det3 _ _ (w (nx m l')) = 0 at h0
    rw [map_zero, mul_zero, add_zero] at h0
    have h1 := mul_nonneg (hβ 0).le (hw.flap_nonneg (l := l) hl hl')
    have h2 := mul_nonneg (hβ 2).le (hw.flap_nonneg (l := l) hl (nx_le (m := m) l'))
    by_cases h3 : l' = nx m l
    · have h4 : nx m l' ≠ l ∧ nx m l' ≠ nx m l := by
        rcases hl.eq_or_lt with rfl | hl
        · rw [nx_self] at h3 ⊢; subst h3; rw [nx_of_lt (by omega)]; omega
        · rw [nx_of_lt hl] at h3 ⊢; subst h3
          rcases hl'.eq_or_lt with h5 | h5
          · rw [h5, nx_self]; omega
          · rw [nx_of_lt h5]; omega
      have := mul_pos (hβ 2) (hw.flap_pos hl (nx_le l') h4.1 h4.2)
      linarith
    · have := mul_pos (hβ 0) (hw.flap_pos hl hl' hl2 h3)
      linarith

/-! ### No distance decreases, and no overlap -/

theorem IsStarUnfolding.good (h : IsStarUnfolding m 0 w T W X) (hF : Faces m w T) :
    Good m w W T := fun a k b ht => ⟨h.inner a k b ht, hF a k b ht⟩

/-- **No distance between two corners decreases in the unfolding.** -/
theorem IsStarUnfolding.corner_le (h : IsStarUnfolding m 0 w T W X) (hw : Cone m w)
    (hT : Triang 0 m T) (hF : Faces m w T) {c c' : Corner} (hc : c.elim id id ≤ m)
    (hc' : c'.elim id id ≤ m) : ‖spaceCorner 0 w c - spaceCorner 0 w c'‖ ≤
      ‖planeCorner W X c - planeCorner W X c'‖ := by
  have root : ‖W m - W 0‖ = ‖w m - w 0‖ := by
    have := (h.flap m le_rfl).ab
    rwa [nx_self] at this
  have vv {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : ‖w i - w j‖ ≤ ‖W i - W j‖ := by
    rcases lt_trichotomy i j with h1 | rfl | h1
    · rw [norm_sub_rev, norm_sub_rev (W i)]
      exact hT.expand_vertex hw (h.good hF) le_rfl root (Nat.zero_le i) h1 hj
    · simp
    · exact hT.expand_vertex hw (h.good hF) le_rfl root (Nat.zero_le j) h1 hi
  have va {i l : ℕ} (hi : i ≤ m) (hl : l ≤ m) : ‖w i‖ ≤ ‖W i - X l‖ := by
    have hf := h.flap l hl
    rcases hl.eq_or_lt with rfl | hl
    · rw [nx_self] at hf
      exact hT.expand_root hw (h.good hF) le_rfl hf (Nat.zero_le i) hi
    · rw [nx_of_lt hl] at hf
      exact hT.expand_flap hw (h.good hF) le_rfl (Nat.zero_le l) hl hf (Nat.zero_le i) hi
  rcases c with i | l <;> rcases c' with j | l'
  · exact vv hc hc'
  · change ‖w i - 0‖ ≤ ‖W i - X l'‖
    rw [sub_zero]; exact va hc hc'
  · change ‖0 - w j‖ ≤ ‖X l - W j‖
    rw [zero_sub, norm_neg, norm_sub_rev]; exact va hc' hc
  · change ‖(0 : E3) - 0‖ ≤ _
    rw [sub_zero, norm_zero]; exact norm_nonneg _

theorem IsStarTriangle.le (hT : Triang 0 m T) {t : Fin 3 → Corner} (ht : IsStarTriangle m T t)
    (i : Fin 3) : (t i).elim id id ≤ m := by
  rcases ht with ⟨a, k, b, h1, rfl⟩ | ⟨l, hl, rfl⟩
  · have := hT.mem_lt h1
    fin_cases i
    · change a ≤ m; omega
    · change k ≤ m; omega
    · change b ≤ m; omega
  · fin_cases i
    exacts [hl, hl, nx_le l]

theorem IsStarUnfolding.cong {D : E3} (h : IsStarUnfolding m D w T W X) {t : Fin 3 → Corner}
    (ht : IsStarTriangle m T t) :
    Cong (spaceCorner D w (t 0)) (spaceCorner D w (t 1)) (spaceCorner D w (t 2))
      (planeCorner W X (t 0)) (planeCorner W X (t 1)) (planeCorner W X (t 2)) := by
  rcases ht with ⟨a, k, b, h1, rfl⟩ | ⟨l, hl, rfl⟩
  exacts [h.inner a k b h1, h.flap l hl]

theorem Cong.norm_sub {P : Fin 3 → E3} {P' : Fin 3 → ℂ}
    (h : Cong (P 0) (P 1) (P 2) (P' 0) (P' 1) (P' 2)) (i j : Fin 3) :
    ‖P' i - P' j‖ = ‖P i - P j‖ := by
  have h1 := h.ab
  have h2 := h.ak
  have h3 := h.kb
  have h1' := h1
  have h2' := h2
  have h3' := h3
  rw [norm_sub_rev, norm_sub_rev (P _)] at h1' h2' h3'
  fin_cases i <;> fin_cases j <;> first | assumption | simp

/-- **No distance between two points of the surface decreases in the unfolding**: this compares the
points with barycentric coordinates `α` in the triangle `t` and `β` in the triangle `t'`. -/
theorem IsStarUnfolding.expand (h : IsStarUnfolding m 0 w T W X) (hw : Cone m w)
    (hT : Triang 0 m T) (hF : Faces m w T) {t t' : Fin 3 → Corner} (ht : IsStarTriangle m T t)
    (ht' : IsStarTriangle m T t') {α β : Fin 3 → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (sα : α 0 + α 1 + α 2 = 1) (sβ : β 0 + β 1 + β 2 = 1) :
    ‖bary α (spaceCorner 0 w ∘ t) - bary β (spaceCorner 0 w ∘ t')‖ ≤
      ‖bary α (planeCorner W X ∘ t) - bary β (planeCorner W X ∘ t')‖ :=
  norm_bary_le sα sβ hα hβ (Cong.norm_sub (P := spaceCorner 0 w ∘ t) (h.cong ht))
    (Cong.norm_sub (P := spaceCorner 0 w ∘ t') (h.cong ht'))
    fun i j => h.corner_le hw hT hF (ht.le hT i) (ht'.le hT j)

/-- **Two different triangles of the unfolding do not overlap.** -/
theorem IsStarUnfolding.disjoint (h : IsStarUnfolding m 0 w T W X) (hm : 2 ≤ m) (hw : Cone m w)
    (hT : Triang 0 m T) (hF : Faces m w T) {t t' : Fin 3 → Corner} (ht : IsStarTriangle m T t)
    (ht' : IsStarTriangle m T t') (hne : t ≠ t') :
    Disjoint (interior (planeTri W X t)) (interior (planeTri W X t')) :=
  disjoint_of_expand
    (Cong.norm_sub (P := spaceCorner 0 w ∘ t) (P' := planeCorner W X ∘ t) (h.cong ht))
    (Cong.norm_sub (P := spaceCorner 0 w ∘ t') (P' := planeCorner W X ∘ t') (h.cong ht'))
    (fun i j => h.corner_le hw hT hF (ht.le hT i) (ht'.le hT j)) (h.cong ht).ccw.ne'
    (h.cong ht').ccw.ne' fun _ _ hα hβ _ _ e => hne (space_disjoint hm hw hT ht ht' hα hβ e)

/-! ### Existence of the layout -/

/-- A triangle can be laid out on a given edge. -/
theorem exists_cong {A K B : E3} {A' B' : ℂ} (h : ‖A' - B'‖ = ‖A - B‖)
    (hi : ∀ r : ℝ, K - A ≠ r • (B - A)) (hAB : A ≠ B) : ∃ K', Cong A K B A' K' B' := by
  have hn : 0 < ‖B - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hn' : ‖B' - A'‖ = ‖B - A‖ := by rw [norm_sub_rev, h, norm_sub_rev]
  -- the components of `K - A` along `B - A` and orthogonal to it
  let x : ℝ := inner ℝ (K - A) (B - A) / ‖B - A‖ ^ 2
  let y : ℝ := ‖K - A - x • (B - A)‖ / ‖B - A‖
  have hy : 0 < y := div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hi x))) hn
  have hx : inner ℝ (K - A) (B - A) = x * ‖B - A‖ ^ 2 := by
    simp only [x]; rw [div_mul_cancel₀ _ (pow_pos hn 2).ne']
  have hyy : (y * ‖B - A‖) ^ 2 = ‖K - A‖ ^ 2 - x ^ 2 * ‖B - A‖ ^ 2 := by
    simp only [y]
    rw [div_mul_cancel₀ _ hn.ne', norm_sub_sq_real, inner_smul_right, norm_smul, hx, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hB : (B' - A').re ^ 2 + (B' - A').im ^ 2 = ‖B - A‖ ^ 2 := by rw [← nsq, hn']
  refine ⟨A' + (⟨x, -y⟩ : ℂ) * (B' - A'), h, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev, norm_sub_rev A, nsq]
    simp only [add_sub_cancel_left, Complex.mul_re, Complex.mul_im]
    linear_combination (x ^ 2 + y ^ 2) * hB + hyy
  · have e1 : A' + (⟨x, -y⟩ : ℂ) * (B' - A') - B' = (⟨x - 1, -y⟩ : ℂ) * (B' - A') := by
      have : (⟨x - 1, -y⟩ : ℂ) = ⟨x, -y⟩ - 1 := by apply Complex.ext <;> simp
      rw [this]; ring
    have e2 : ‖K - B‖ ^ 2 = ‖K - A‖ ^ 2 - 2 * inner ℝ (K - A) (B - A) + ‖B - A‖ ^ 2 := by
      rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), e1, e2, nsq]
    simp only [Complex.mul_re, Complex.mul_im]
    linear_combination ((x - 1) ^ 2 + y ^ 2) * hB + hyy + 2 * hx
  · have : cr (A' + (⟨x, -y⟩ : ℂ) * (B' - A') - A') (B' - A') =
        y * ((B' - A').re ^ 2 + (B' - A').im ^ 2) := by
      simp only [cr, add_sub_cancel_left, Complex.mul_re, Complex.mul_im]; ring
    rw [this, hB]; positivity

/-- The triangles of the list can be laid out, starting from any position of the edge `a b`. -/
theorem Triang.exists_layout {a b : ℕ} (hT : Triang a b T) (hw : Cone m w) (hb : b ≤ m)
    {A' B' : ℂ} (h : ‖A' - B'‖ = ‖w a - w b‖) : ∃ W : ℕ → ℂ, W a = A' ∧ W b = B' ∧
      ∀ x k y, (x, k, y) ∈ T → Cong (w x) (w k) (w y) (W x) (W k) (W y) := by
  induction hT generalizing A' B' with
  | edge a =>
    refine ⟨fun x => if x = a then A' else B', by simp, by simp, fun _ _ _ h => by simp at h⟩
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    have hd := hw a k b ak kb hb
    obtain ⟨K', hK⟩ := exists_cong (K := w k) h
      (fun r hr => by
        have hr : w k = (1 - r) • w a + r • w b := by rw [← sub_eq_zero] at hr ⊢; rw [← hr]; module
        rw [hr] at hd
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hd
        ring_nf at hd; exact hd.false)
      (fun h0 => by rw [h0] at hd; simp only [det3] at hd; ring_nf at hd; exact hd.false)
    obtain ⟨W₁, a1, k1, c1⟩ := ih1 (by omega) hK.ak
    obtain ⟨W₂, k2, b2, c2⟩ := ih2 hb hK.kb
    have e1 {x : ℕ} (hx : x ≤ k) : (if x ≤ k then W₁ x else W₂ x) = W₁ x := ite_eq_left hx
    have e2 {x : ℕ} (hx : k ≤ x) : (if x ≤ k then W₁ x else W₂ x) = W₂ x := by
      rcases hx.eq_or_lt with rfl | hx
      · rw [e1 le_rfl, k1, k2]
      · exact ite_eq_right (by omega)
    refine ⟨fun x => if x ≤ k then W₁ x else W₂ x, (e1 ak.le).trans a1, (e2 kb.le).trans b2,
      fun x y z h => ?_⟩
    rw [List.mem_cons, List.mem_append] at h
    change Cong _ _ _ (if x ≤ k then W₁ x else W₂ x) (if y ≤ k then W₁ y else W₂ y)
      (if z ≤ k then W₁ z else W₂ z)
    rcases h with h | h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rwa [e1 ak.le, e1 le_rfl, e2 kb.le, a1, k1, b2]
    · have := t1.mem_lt h
      rw [e1 (by omega), e1 (by omega), e1 (by omega)]; exact c1 x y z h
    · have := t2.mem_lt h
      rw [e2 (by omega), e2 (by omega), e2 (by omega)]; exact c2 x y z h

/-- **The surface can be flattened after cutting all edges at the apex.** -/
theorem exists_starUnfolding (hm : 2 ≤ m) (hw : Cone m w) (hT : Triang 0 m T) :
    ∃ W X, IsStarUnfolding m 0 w T W X := by
  obtain ⟨W, h0, h1, hW⟩ := hT.exists_layout hw le_rfl (A' := 0) (B' := (‖w 0 - w m‖ : ℂ))
    (by simp)
  have edge (l : ℕ) (hl : l < m) : ‖W l - W (l + 1)‖ = ‖w l - w (l + 1)‖ := by
    have root : ‖W 0 - W m‖ = ‖w 0 - w m‖ := by rw [h0, h1]; simp
    clear h0 h1
    have : ∀ {a b : ℕ} {T : List (ℕ × ℕ × ℕ)}, Triang a b T → ‖W a - W b‖ = ‖w a - w b‖ →
        (∀ x k y, (x, k, y) ∈ T → Cong (w x) (w k) (w y) (W x) (W k) (W y)) → a ≤ l → l < b →
        ‖W l - W (l + 1)‖ = ‖w l - w (l + 1)‖ := by
      intro a b T hT
      induction hT with
      | edge a =>
        intro h1 _ h2 h3
        obtain rfl : l = a := by omega
        exact h1
      | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
        intro _ h2 h3 h4
        have hc := h2 a k b List.mem_cons_self
        rcases lt_or_ge l k with h5 | h5
        · exact ih1 hc.ak (fun x y z h => h2 x y z (by simp [h])) h3 h5
        · exact ih2 hc.kb (fun x y z h => h2 x y z (by simp [h])) h5 h4
    exact this hT root hW (Nat.zero_le l) hl
  have ex (l : ℕ) : ∃ x, l ≤ m → Cong (w l) 0 (w (nx m l)) (W l) x (W (nx m l)) := by
    by_cases hl : l ≤ m
    swap
    · exact ⟨0, fun h => absurd h hl⟩
    obtain ⟨x, hx, h2, h3⟩ : ∃ x ≤ m, x ≠ l ∧ x ≠ nx m l := by
      by_contra hc
      push Not at hc
      have := hc 0 (by omega)
      have := hc 1 (by omega)
      have := hc 2 hm
      omega
    have hd := hw.flap_pos hl hx h2 h3
    obtain ⟨K', hK⟩ := exists_cong (A := w l) (K := 0) (B := w (nx m l)) (A' := W l)
      (B' := W (nx m l))
      (by
        rcases hl.eq_or_lt with rfl | hl
        · rw [nx_self, h0, h1, norm_sub_rev (w l)]; simp
        · rw [nx_of_lt hl]; exact edge l hl)
      (fun r hr => by
        have hr : (1 - r) • w l + r • w (nx m l) = 0 := by
          rw [← sub_eq_zero] at hr; rw [← neg_eq_zero, ← hr]; module
        have e1 : (1 - r) * det3 (w l) (w (nx m l)) (w x) = 0 := by
          have : (1 - r) * det3 (w l) (w (nx m l)) (w x) =
              det3 ((1 - r) • w l + r • w (nx m l)) (w (nx m l)) (w x) := by
            simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this, hr]; simp [det3]
        have e2 : r * det3 (w l) (w (nx m l)) (w x) = 0 := by
          have : r * det3 (w l) (w (nx m l)) (w x) =
              det3 (w l) ((1 - r) • w l + r • w (nx m l)) (w x) := by
            simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this, hr]; simp [det3]
        linarith)
      (fun h0 => by rw [← h0] at hd; simp only [det3] at hd; ring_nf at hd; exact hd.false)
    exact ⟨K', fun _ => hK⟩
  choose X hX using ex
  exact ⟨W, X, hW, hX⟩

end CyclicUnfolding
