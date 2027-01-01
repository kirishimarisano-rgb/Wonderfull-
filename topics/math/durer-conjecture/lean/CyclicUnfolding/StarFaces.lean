module

public import CyclicUnfolding.StarExpand
public import CyclicUnfolding.Boundary

/-!
# The faces of a polytope with a vertex that is adjacent to all others

The apex is the origin and the other vertices `w 0, …, w m` are in cyclic order around it.
`exists_triang` triangulates the faces that do not contain the apex, by gift wrapping, and
`frontier_eq_star` shows that these triangles together with the triangles at the apex are the whole
surface.
-/

@[expose] public section

open Real InnerProductGeometry Set Topology

namespace CyclicUnfolding

variable {m : ℕ} {w : ℕ → E3}

theorem Triang.mem_lt {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T) {x y z : ℕ}
    (h : (x, y, z) ∈ T) : a ≤ x ∧ x < y ∧ y < z ∧ z ≤ b := by
  induction hT with
  | edge a => simp at h
  | glue t1 t2 ih1 ih2 =>
    have := t1.lt
    have := t2.lt
    rw [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · simp only [Prod.mk.injEq] at h; omega
    · have := ih1 h; omega
    · have := ih2 h; omega

/-! ### The faces that do not contain the apex -/

/-- Tilt a plane around the edge `a b` until it touches a vertex between `a` and `b`. -/
theorem exists_tilt (hw : Cone m w) {a b : ℕ} (hab : a + 1 < b) (hb : b ≤ m) (g : E3 →ₗ[ℝ] ℝ)
    (ga : g (w a) = 1) (gb : g (w b) = 1) : ∃ (k : ℕ) (f : E3 →ₗ[ℝ] ℝ), a < k ∧ k < b ∧
      f (w a) = 1 ∧ f (w k) = 1 ∧ f (w b) = 1 ∧ (∀ x, a ≤ x → x ≤ b → f (w x) ≤ 1) ∧
      ((∀ x ≤ m, g (w x) ≤ 1) → ∀ x ≤ m, f (w x) ≤ 1) := by
  let h : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun z => det3 (w a) z (w b)
      map_add' := fun x y => by simp only [det3, PiLp.add_apply]; ring
      map_smul' := fun r x => by
        simp only [det3, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hh (z : E3) : h z = det3 (w a) z (w b) := rfl
  have pos {x : ℕ} (h1 : a < x) (h2 : x < b) : 0 < h (w x) := hw a x b h1 h2 hb
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ioo a b)
    (fun x => (1 - g (w x)) / h (w x)) ⟨a + 1, Finset.mem_Ioo.2 ⟨by omega, hab⟩⟩
  rw [Finset.mem_Ioo] at hk
  have ha : h (w a) = 0 := by rw [hh]; simp only [det3]; ring
  have hb' : h (w b) = 0 := by rw [hh]; simp only [det3]; ring
  have val (x : ℕ) : (g + ((1 - g (w k)) / h (w k)) • h) (w x) =
      g (w x) + (1 - g (w k)) / h (w k) * h (w x) := rfl
  have inside (x : ℕ) (h1 : a ≤ x) (h2 : x ≤ b) :
      (g + ((1 - g (w k)) / h (w k)) • h) (w x) ≤ 1 := by
    rw [val]
    rcases h1.eq_or_lt with rfl | h1
    · rw [ha, ga]; norm_num
    rcases h2.eq_or_lt with rfl | h2
    · rw [hb', gb]; norm_num
    · have := (le_div_iff₀ (pos h1 h2)).1 (hmin x (Finset.mem_Ioo.2 ⟨h1, h2⟩))
      linarith
  refine ⟨k, g + ((1 - g (w k)) / h (w k)) • h, hk.1, hk.2, ?_, ?_, ?_, inside,
    fun hg x hx => ?_⟩
  · rw [val, ha, ga]; ring
  · rw [val, div_mul_cancel₀ _ (pos hk.1 hk.2).ne']; ring
  · rw [val, hb', gb]; ring
  · by_cases h1 : a ≤ x ∧ x ≤ b
    · exact inside x h1.1 h1.2
    · have h2 : h (w x) < 0 := hw.acyc (by omega) hx hb (by omega)
      have h3 : 0 ≤ (1 - g (w k)) / h (w k) :=
        div_nonneg (by linarith [hg k (by omega)]) (pos hk.1 hk.2).le
      have := mul_nonneg h3 (neg_nonneg.2 h2.le)
      rw [val]; linarith [hg x hx]

/-- All triangles of the list lie in supporting planes. -/
def Faces (m : ℕ) (w : ℕ → E3) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ a k b, (a, k, b) ∈ T → Supp (w '' Iic m) (w a) (w k) (w b)

theorem exists_triang_aux (hw : Cone m w) (d : ℕ) : ∀ a b : ℕ, b = a + 1 + d → b ≤ m →
    (∃ g : E3 →ₗ[ℝ] ℝ, g (w a) = 1 ∧ g (w b) = 1 ∧ ((∀ x ≤ m, g (w x) ≤ 1) ∨ (a = 0 ∧ b = m))) →
    ∃ T, Triang a b T ∧ Faces m w T := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rintro a b rfl hb ⟨g, ga, gb, hg⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨[], .edge a, fun _ _ _ h => by simp at h⟩
    obtain ⟨k, f, h1, h2, fa, fk, fb, h3, h4⟩ := exists_tilt hw (by omega) hb g ga gb
    have hf : ∀ x ≤ m, f (w x) ≤ 1 := by
      rcases hg with hg | ⟨rfl, hm⟩
      · exact h4 hg
      · exact fun x hx => h3 x (Nat.zero_le _) (by omega)
    obtain ⟨T₁, t1, f1⟩ := ih (k - a - 1) (by omega) a k (by omega) (by omega)
      ⟨f, fa, fk, Or.inl hf⟩
    obtain ⟨T₂, t2, f2⟩ := ih (a + 1 + d - k - 1) (by omega) k (a + 1 + d) (by omega) hb
      ⟨f, fk, fb, Or.inl hf⟩
    refine ⟨_, .glue t1 t2, fun x y z h => ?_⟩
    rw [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨f, 1, one_pos, fa, fk, fb, by rintro _ ⟨x, hx, rfl⟩; exact hf x hx⟩
    · exact f1 x y z h
    · exact f2 x y z h

/-- **The faces that do not contain the apex can be triangulated** as a polygon with the vertices
`0, 1, …, m`. -/
theorem exists_triang (hm : 2 ≤ m) (hw : Cone m w) : ∃ T, Triang 0 m T ∧ Faces m w T := by
  refine exists_triang_aux hw (m - 1) 0 m (by omega) le_rfl ?_
  have h := hw 0 1 m one_pos (by omega) le_rfl
  let g : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun z => (det3 z (w 1) (w m) + det3 (w 0) (w 1) z) / det3 (w 0) (w 1) (w m)
      map_add' := fun x y => by simp only [det3, PiLp.add_apply]; ring
      map_smul' := fun r x => by
        simp only [det3, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨g, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
  · change (det3 (w 0) (w 1) (w m) + det3 (w 0) (w 1) (w 0)) / _ = 1
    rw [det3_same, add_zero, div_self h.ne']
  · change (det3 (w m) (w 1) (w m) + det3 (w 0) (w 1) (w m)) / _ = 1
    rw [det3_same, zero_add, div_self h.ne']

/-! ### The surface -/

/-- The vertex after `l` in cyclic order. -/
def nx (m l : ℕ) : ℕ := (l + 1) % (m + 1)

theorem nx_of_lt {l : ℕ} (h : l < m) : nx m l = l + 1 := Nat.mod_eq_of_lt (by omega)

theorem nx_self : nx m m = 0 := Nat.mod_self _

theorem nx_le (l : ℕ) : nx m l ≤ m := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))

/-- All vertices are on one side of a face at the apex. -/
theorem Cone.flap_pos (hw : Cone m w) {l x : ℕ} (hl : l ≤ m) (hx : x ≤ m) (h1 : x ≠ l)
    (h2 : x ≠ nx m l) : 0 < det3 (w l) (w (nx m l)) (w x) := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [nx_self] at h2 ⊢; exact hw.cyc le_rfl (by omega) hx (by omega)
  · rw [nx_of_lt hl] at h2 ⊢; exact hw.cyc hl.le (by omega) hx (by omega)

theorem det3_same_left (x y : E3) : det3 x y y = 0 := by simp only [det3]; ring

theorem Cone.flap_nonneg (hw : Cone m w) {l x : ℕ} (hl : l ≤ m) (hx : x ≤ m) :
    0 ≤ det3 (w l) (w (nx m l)) (w x) := by
  by_cases h1 : x = l
  · rw [h1, det3_same]
  by_cases h2 : x = nx m l
  · rw [h2, det3_same']
  exact (hw.flap_pos hl hx h1 h2).le

/-- The functional `z ↦ det3 x y z`. -/
noncomputable def detf (x y : E3) : E3 →ₗ[ℝ] ℝ where
  toFun z := det3 x y z
  map_add' u v := by simp only [det3, PiLp.add_apply]; ring
  map_smul' r u := by simp only [det3, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The polytope: the convex hull of the apex and the other vertices. -/
def starHull (m : ℕ) (w : ℕ → E3) : Set E3 := convexHull ℝ (insert 0 (w '' Iic m))

/-- The triangles of the list `T`, and the triangles at the apex. -/
def starSurface (m : ℕ) (D : E3) (w : ℕ → E3) (T : List (ℕ × ℕ × ℕ)) : Set E3 :=
  (⋃ t ∈ T, convexHull ℝ {w t.1, w t.2.1, w t.2.2}) ∪
    ⋃ l ∈ Iic m, convexHull ℝ {w l, D, w (nx m l)}

theorem isClosed_starHull : IsClosed (starHull m w) :=
  ((((finite_Iic m).image w).insert 0).isCompact_convexHull ℝ).isClosed

theorem le_of_mem_starHull {f : E3 →ₗ[ℝ] ℝ} {M : ℝ} (h0 : 0 ≤ M) (h : ∀ x ≤ m, f (w x) ≤ M)
    {z : E3} (hz : z ∈ starHull m w) : f z ≤ M := by
  refine convexHull_min ?_ (convex_halfSpace_le f.isLinear M) hz
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · simpa using h0
  · exact h x hx

/-- Points where a functional is maximal are not interior. -/
theorem not_mem_interior {f : E3 →ₗ[ℝ] ℝ} (hf : f ≠ 0) {M : ℝ} {s : Set E3}
    (h : ∀ z ∈ s, f z ≤ M) {p : E3} (hp : f p = M) : p ∉ interior s := by
  intro hint
  obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
    by_contra hc
    push Not at hc
    refine hf (LinearMap.ext fun v => le_antisymm (hc v) ?_)
    have := hc (-v)
    rw [map_neg] at this; simpa using this
  have tend : Filter.Tendsto (fun s : ℝ => p + s • v) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun s : ℝ => p + s • v := by fun_prop
    have h := this.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs'⟩ := ((tend.eventually (isOpen_interior.mem_nhds hint)).and
    self_mem_nhdsWithin).exists
  have := h _ (interior_subset hs)
  rw [map_add, map_smul, hp, smul_eq_mul] at this
  have := mul_pos (show 0 < s from hs') hv
  linarith

theorem starHull_interior_nonempty (hm : 2 ≤ m) (hw : Cone m w) :
    (interior (starHull m w)).Nonempty := by
  have h := hw 0 1 2 one_pos one_lt_two hm
  -- a small neighbourhood of the centre of the tetrahedron `0, w 0, w 1, w 2`
  let c (x y z : E3) : E3 → ℝ := fun q => det3 x y z / det3 (w 0) (w 1) (w 2) + 0 * q 0
  have co (i : Fin 3) : Continuous fun q : E3 => q i := by fun_prop
  let f₀ : E3 → ℝ := fun q => det3 q (w 1) (w 2) / det3 (w 0) (w 1) (w 2)
  let f₁ : E3 → ℝ := fun q => det3 (w 0) q (w 2) / det3 (w 0) (w 1) (w 2)
  let f₂ : E3 → ℝ := fun q => det3 (w 0) (w 1) q / det3 (w 0) (w 1) (w 2)
  have c₀ : Continuous f₀ := by unfold f₀ det3; fun_prop
  have c₁ : Continuous f₁ := by unfold f₁ det3; fun_prop
  have c₂ : Continuous f₂ := by unfold f₂ det3; fun_prop
  have e (q : E3) : q = f₀ q • w 0 + f₁ q • w 1 + f₂ q • w 2 := by
    have := cramer (w 0) (w 1) (w 2) q
    simp only [f₀, f₁, f₂, div_eq_inv_mul, mul_smul, ← smul_add]
    rw [← this, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  refine ⟨(1 / 4 : ℝ) • w 0 + (1 / 4 : ℝ) • w 1 + (1 / 4 : ℝ) • w 2, mem_interior.2
    ⟨{q | 0 < f₀ q} ∩ {q | 0 < f₁ q} ∩ {q | 0 < f₂ q} ∩ {q | f₀ q + f₁ q + f₂ q < 1}, ?_,
      (((isOpen_lt continuous_const c₀).inter (isOpen_lt continuous_const c₁)).inter
      (isOpen_lt continuous_const c₂)).inter (isOpen_lt ((c₀.add c₁).add c₂) continuous_const), ?_⟩⟩
  · rintro q ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1 : 0 < f₀ q := h1
    have h2 : 0 < f₁ q := h2
    have h3 : 0 < f₂ q := h3
    have h4 : f₀ q + f₁ q + f₂ q < 1 := h4
    have mem (i : ℕ) (hi : i ≤ m) : w i ∈ starHull m w :=
      subset_convexHull ℝ _ (Or.inr ⟨i, hi, rfl⟩)
    have := (convex_convexHull ℝ (insert 0 (w '' Iic m))).sum_mem (t := Finset.univ)
      (w := ![f₀ q, f₁ q, f₂ q, 1 - (f₀ q + f₁ q + f₂ q)]) (z := ![w 0, w 1, w 2, 0])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_four])
      (by
        intro i _
        fin_cases i
        exacts [mem 0 (by omega), mem 1 (by omega), mem 2 hm,
          subset_convexHull ℝ _ (Or.inl rfl)])
    rw [e q, starHull]
    simpa [Fin.sum_univ_four] using this
  · have v₀ : f₀ ((1 / 4 : ℝ) • w 0 + (1 / 4 : ℝ) • w 1 + (1 / 4 : ℝ) • w 2) = 1 / 4 := by
      simp only [f₀]; rw [div_eq_iff h.ne']
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have v₁ : f₁ ((1 / 4 : ℝ) • w 0 + (1 / 4 : ℝ) • w 1 + (1 / 4 : ℝ) • w 2) = 1 / 4 := by
      simp only [f₁]; rw [div_eq_iff h.ne']
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have v₂ : f₂ ((1 / 4 : ℝ) • w 0 + (1 / 4 : ℝ) • w 1 + (1 / 4 : ℝ) • w 2) = 1 / 4 := by
      simp only [f₂]; rw [div_eq_iff h.ne']
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp only [mem_inter_iff, mem_ofPred_eq, v₀, v₁, v₂]
    norm_num

/-- A point of the polytope in the plane of a face at the apex belongs to this face. -/
theorem mem_flap (hw : Cone m w) {l : ℕ} (hl : l ≤ m) {z : E3} (hz : z ∈ starHull m w)
    (h : det3 (w l) (w (nx m l)) z ≤ 0) : z ∈ convexHull ℝ {w l, 0, w (nx m l)} := by
  have h0 : (-detf (w l) (w (nx m l))) 0 ≤ 0 := by rw [map_zero]
  have hle : ∀ v ∈ insert 0 (w '' Iic m), (-detf (w l) (w (nx m l))) v ≤ 0 := by
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact h0
    · exact neg_nonpos.2 (hw.flap_nonneg hl hx)
  obtain ⟨h1, h2⟩ := convexHull_face hle hz
  have h3 : (-detf (w l) (w (nx m l))) z = 0 := le_antisymm h1 (neg_nonneg.2 h)
  refine convexHull_mono ?_ (h2 h3)
  rintro _ ⟨rfl | ⟨x, hx, rfl⟩, h4⟩
  · simp
  · by_cases h5 : x = l
    · simp [h5]
    by_cases h6 : x = nx m l
    · simp [h6]
    · have := hw.flap_pos hl hx h5 h6
      have h4 : -det3 (w l) (w (nx m l)) (w x) = 0 := h4
      linarith

/-- The cones over the triangles cover the cone over the polygon. -/
theorem Triang.cover {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T) (hw : Cone m w)
    (hb : b ≤ m) {z : E3} (h : ∀ x, a ≤ x → x < b → 0 ≤ det3 (w x) (w (x + 1)) z)
    (h' : 0 ≤ det3 (w b) (w a) z) : (∃ l < m, det3 (w l) (w (l + 1)) z ≤ 0) ∨
      ∃ t ∈ T, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        z = α • w t.1 + β • w t.2.1 + γ • w t.2.2 := by
  have sw (x y : E3) : det3 y x z = -det3 x y z := by simp only [det3]; ring
  induction hT with
  | edge a => exact Or.inl ⟨a, by omega, by rw [sw]; linarith⟩
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    rcases le_or_gt 0 (det3 (w k) (w a) z) with h1 | h1
    · rcases ih1 (by omega) (fun x h2 h3 => h x h2 (by omega)) h1 with h2 | ⟨t, ht, h2⟩
      exacts [Or.inl h2, Or.inr ⟨t, by simp [ht], h2⟩]
    rcases le_or_gt 0 (det3 (w b) (w k) z) with h2 | h2
    · rcases ih2 hb (fun x h3 h4 => h x (by omega) h4) h2 with h3 | ⟨t, ht, h3⟩
      exacts [Or.inl h3, Or.inr ⟨t, by simp [ht], h3⟩]
    have hd := hw a k b ak kb hb
    rw [sw] at h1 h2
    refine Or.inr ⟨(a, k, b), List.mem_cons_self, det3 z (w k) (w b) / det3 (w a) (w k) (w b),
      det3 (w a) z (w b) / det3 (w a) (w k) (w b), det3 (w a) (w k) z / det3 (w a) (w k) (w b),
      div_nonneg ?_ hd.le, div_nonneg ?_ hd.le, div_nonneg (by linarith) hd.le, ?_⟩
    · rw [← det3_rotate]; linarith
    · rw [← det3_rotate, ← det3_rotate]; exact h'
    · have := cramer (w a) (w k) (w b) z
      simp only [div_eq_inv_mul, mul_smul, ← smul_add]
      rw [← this, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]

/-- A functional that vanishes at the apex and at three other vertices is zero. -/
theorem Cone.functional_zero (hw : Cone m w) {f : E3 →ₗ[ℝ] ℝ} {i j k : ℕ} (hij : i < j)
    (hjk : j < k) (hk : k ≤ m) (fi : f (w i) = 0) (fj : f (w j) = 0) (fk : f (w k) = 0) :
    f = 0 := by
  refine LinearMap.ext fun z => ?_
  have := congrArg f (cramer (w i) (w j) (w k) z)
  simp only [map_add, map_smul, fi, fj, fk, smul_eq_mul, mul_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (hw i j k hij hjk hk).ne'

/-- **The triangles are the whole surface.** -/
theorem frontier_eq_star (hm : 2 ≤ m) (hw : Cone m w) {T : List (ℕ × ℕ × ℕ)} (hT : Triang 0 m T)
    (hF : Faces m w T) : frontier (starHull m w) = starSurface m 0 w T := by
  rw [isClosed_starHull.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp, hp'⟩
    have flap {l : ℕ} (hl : l ≤ m) (h : det3 (w l) (w (nx m l)) p ≤ 0) : p ∈ starSurface m 0 w T :=
      Or.inr (mem_iUnion₂.2 ⟨l, hl, mem_flap hw hl hp h⟩)
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
      isOpen_interior hp'
    have hle : ∀ q ∈ starHull m w, f q ≤ f p := by
      have h1 : closure (interior (starHull m w)) ⊆ {q | f q ≤ f p} :=
        closure_minimal (fun q hq => (hf q hq).le) (isClosed_le f.continuous continuous_const)
      rw [starHull, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
        (starHull_interior_nonempty hm hw)] at h1
      exact fun q hq => h1 (subset_closure hq)
    have mem (i : ℕ) (hi : i ≤ m) : w i ∈ starHull m w :=
      subset_convexHull ℝ _ (Or.inr ⟨i, hi, rfl⟩)
    have f0 : (f : E3 →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := starHull_interior_nonempty hm hw
      have := hf q hq
      have z (x : E3) : f x = 0 := LinearMap.congr_fun h0 x
      rw [z, z] at this; exact this.false
    have hp0 : 0 ≤ f p := by
      have := hle 0 (subset_convexHull ℝ _ (Or.inl rfl)); rwa [map_zero] at this
    rcases hp0.eq_or_lt with h0 | h0
    · -- the supporting plane contains the apex
      have hle' (x : ℕ) (hx : x ≤ m) : f (w x) ≤ 0 := h0 ▸ hle _ (mem x hx)
      have face := (convexHull_face (f := (f : E3 →ₗ[ℝ] ℝ)) (m := 0)
        (by
          rintro _ (rfl | ⟨l, hl, rfl⟩)
          · exact (map_zero f).le
          · exact hle' l hl) hp).2 h0.symm
      suffices ∃ l ≤ m, ∀ x ≤ m, f (w x) = 0 → x = l ∨ x = nx m l by
        obtain ⟨l, hl, h1⟩ := this
        refine Or.inr (mem_iUnion₂.2 ⟨l, hl, convexHull_mono ?_ face⟩)
        rintro _ ⟨rfl | ⟨x, hx, rfl⟩, h2⟩
        · simp
        · rcases h1 x hx h2 with rfl | rfl <;> simp
      by_cases h1 : ∃ i j, i < j ∧ j ≤ m ∧ f (w i) = 0 ∧ f (w j) = 0
      · obtain ⟨i, j, hij, hj, fi, fj⟩ := h1
        have only (x : ℕ) (hx : x ≤ m) (fx : f (w x) = 0) : x = i ∨ x = j := by
          by_contra hc
          push Not at hc
          rcases lt_trichotomy x i with h2 | h2 | h2
          · exact f0 (hw.functional_zero h2 hij hj fx fi fj)
          · exact hc.1 h2
          rcases lt_trichotomy x j with h3 | h3 | h3
          · exact f0 (hw.functional_zero h2 h3 hj fi fx fj)
          · exact hc.2 h3
          · exact f0 (hw.functional_zero hij h3 hx fi fj fx)
        by_cases h2 : j = i + 1
        · exact ⟨i, by omega, by rw [nx_of_lt (by omega), ← h2]; exact only⟩
        by_cases h3 : i = 0 ∧ j = m
        · refine ⟨m, le_rfl, fun x hx fx => ?_⟩
          rw [nx_self]; have := only x hx fx; omega
        -- otherwise there are vertices on both sides of the plane
        obtain ⟨y, hy, hy'⟩ : ∃ y ≤ m, y < i ∨ j < y := by
          by_cases h4 : 0 < i
          · exact ⟨0, by omega, Or.inl h4⟩
          · exact ⟨m, le_rfl, Or.inr (by omega)⟩
        have a1 : det3 (w i) (w j) (w (i + 1)) < 0 :=
          hw.acyc (by omega) hj (by omega) (by omega)
        have a2 : 0 < det3 (w i) (w j) (w y) := hw.cyc (by omega) hj hy (by omega)
        have rel : det3 (w i) (w j) (w (i + 1)) * f (w y) =
            det3 (w i) (w j) (w y) * f (w (i + 1)) := by
          have := congrArg f (cramer (w i) (w j) (w (i + 1)) (w y))
          simp only [map_add, map_smul, fi, fj, smul_eq_mul, mul_zero, zero_add] at this
          exact this
        have b1 := mul_nonneg_of_nonpos_of_nonpos a1.le (hle' y hy)
        have b2 := mul_nonpos_of_nonneg_of_nonpos a2.le (hle' (i + 1) (by omega))
        have : f (w (i + 1)) = 0 := (mul_eq_zero.1 (by linarith :
          det3 (w i) (w j) (w y) * f (w (i + 1)) = 0)).resolve_left a2.ne'
        have := only (i + 1) (by omega) this
        omega
      · push Not at h1
        by_cases h2 : ∃ l ≤ m, f (w l) = 0
        · obtain ⟨l, hl, fl⟩ := h2
          refine ⟨l, hl, fun x hx fx => Or.inl ?_⟩
          rcases lt_trichotomy x l with h3 | h3 | h3
          · exact absurd fl (h1 x l h3 hl fx)
          · exact h3
          · exact absurd fx (h1 l x h3 hx fl)
        · push Not at h2
          exact ⟨0, by omega, fun x hx fx => absurd fx (h2 x hx)⟩
    · -- the supporting plane does not contain the apex
      have nn (x y : ℕ) (hxy : ∀ v ≤ m, 0 ≤ det3 (w x) (w y) (w v)) : 0 ≤ det3 (w x) (w y) p :=
        neg_nonpos.1 (le_of_mem_starHull (f := -detf (w x) (w y)) le_rfl
          (fun v hv => neg_nonpos.2 (hxy v hv)) hp)
      rcases hT.cover hw le_rfl
        (fun x _ h2 => nn x (x + 1) fun v hv => by
          have := hw.flap_nonneg (l := x) h2.le hv; rwa [nx_of_lt h2] at this)
        (nn m 0 fun v hv => by
          have := hw.flap_nonneg (l := m) le_rfl hv; rwa [nx_self] at this) with
        ⟨l, hl, h1⟩ | ⟨⟨a, k, b⟩, ht, α, β, γ, h1, h2, h3, h4⟩
      · exact flap hl.le (by rw [nx_of_lt hl]; exact h1)
      · obtain ⟨g, M, hM, ga, gk, gb, hg⟩ := hF a k b ht
        have hmem := hT.mem_lt ht
        have s1 : α + β + γ ≤ 1 := by
          have := le_of_mem_starHull hM.le (fun x hx => hg _ ⟨x, hx, rfl⟩) hp
          rw [h4] at this
          simp only [map_add, map_smul, ga, gk, gb, smul_eq_mul] at this
          exact le_of_mul_le_mul_right (by linarith) hM
        have s2 : 1 ≤ α + β + γ := by
          have e : f p = α * f (w a) + β * f (w k) + γ * f (w b) := by
            conv_lhs => rw [h4]
            simp
          have a1 := mul_le_mul_of_nonneg_left (hle _ (mem a (by omega))) h1
          have a2 := mul_le_mul_of_nonneg_left (hle _ (mem k (by omega))) h2
          have a3 := mul_le_mul_of_nonneg_left (hle _ (mem b (by omega))) h3
          exact le_of_mul_le_mul_right (by linarith) h0
        refine Or.inl (mem_iUnion₂.2 ⟨(a, k, b), ht, ?_⟩)
        have := (convex_convexHull ℝ {w a, w k, w b}).sum_mem (t := Finset.univ)
          (w := ![α, β, γ]) (z := ![w a, w k, w b])
          (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three]; linarith)
          (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
        rw [h4]; simpa [Fin.sum_univ_three] using this
  · have val {f : E3 →ₗ[ℝ] ℝ} {M : ℝ} {x y z p : E3} (h1 : f x = M) (h2 : f y = M) (h3 : f z = M)
        (hp : p ∈ convexHull ℝ {x, y, z}) : f p = M := by
      refine convexHull_min (t := {p | f p = M}) ?_ (convex_hyperplane f.isLinear M) hp
      rintro _ (rfl | rfl | rfl) <;> assumption
    have sub {x y z : E3} (h : ({x, y, z} : Set E3) ⊆ insert 0 (w '' Iic m)) :
        convexHull ℝ {x, y, z} ⊆ starHull m w := convexHull_mono h
    rintro p (hp | hp)
    · obtain ⟨⟨a, k, b⟩, ht, h⟩ := mem_iUnion₂.1 hp
      have hmem := hT.mem_lt ht
      obtain ⟨g, M, hM, ga, gk, gb, hg⟩ := hF a k b ht
      refine ⟨sub ?_ h, not_mem_interior (f := g) ?_
        (fun z hz => le_of_mem_starHull hM.le (fun x hx => hg _ ⟨x, hx, rfl⟩) hz)
        (val ga gk gb h)⟩
      · rintro _ (rfl | rfl | rfl)
        exacts [Or.inr ⟨a, mem_Iic.2 (by omega), rfl⟩, Or.inr ⟨k, mem_Iic.2 (by omega), rfl⟩,
          Or.inr ⟨b, mem_Iic.2 (by omega), rfl⟩]
      · rintro rfl
        rw [LinearMap.zero_apply] at ga
        exact hM.ne ga
    · obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 hp
      rw [mem_Iic] at hl
      refine ⟨sub ?_ h, not_mem_interior (f := -detf (w l) (w (nx m l))) (M := 0) ?_
        (fun z hz => le_of_mem_starHull le_rfl
          (fun x hx => neg_nonpos.2 (hw.flap_nonneg hl hx)) hz)
        (val (neg_eq_zero.2 (det3_same _ _)) (map_zero _) (neg_eq_zero.2 (det3_same' _ _)) h)⟩
      · rintro _ (rfl | rfl | rfl)
        exacts [Or.inr ⟨l, hl, rfl⟩, Or.inl rfl, Or.inr ⟨_, nx_le l, rfl⟩]
      · intro h0
        -- a third vertex is not in the plane
        obtain ⟨x, hx, h1, h2⟩ : ∃ x ≤ m, x ≠ l ∧ x ≠ nx m l := by
          by_contra hc
          push Not at hc
          have := hc 0 (by omega)
          have := hc 1 (by omega)
          have := hc 2 hm
          omega
        have h3 : -det3 (w l) (w (nx m l)) (w x) = 0 := LinearMap.congr_fun h0 (w x)
        linarith [hw.flap_pos hl hx h1 h2]

end CyclicUnfolding
