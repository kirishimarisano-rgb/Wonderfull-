module

public import CyclicUnfolding.StarArc

/-!
# Distances in a star unfolding

The vertices `w 0, …, w m` are listed in cyclic order around the apex, which is the origin. The
faces that do not contain the apex are triangulated by `Triang`. We follow the arcs of `StarArc`
through the triangulation. The result is that no distance between vertices decreases in the
unfolding (`expand_vertex`), and that this also holds for the distance from a vertex to every image
of the apex (`expand_flap`, `expand_root`).
-/

@[expose] public section

open Real InnerProductGeometry Set

namespace CyclicUnfolding

/-- `T` is a list of triangles that triangulates the polygon with vertices `a, a + 1, …, b`. -/
inductive Triang : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop
  | edge (a : ℕ) : Triang a (a + 1) []
  | glue {a k b : ℕ} {T₁ T₂ : List (ℕ × ℕ × ℕ)} : Triang a k T₁ → Triang k b T₂ →
      Triang a b ((a, k, b) :: (T₁ ++ T₂))

theorem Triang.lt {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (h : Triang a b T) : a < b := by
  induction h with
  | edge a => exact Nat.lt_succ_self a
  | glue _ _ h1 h2 => exact h1.trans h2

/-- The rays from the origin through `w 0, …, w m` are the edges of a convex cone, in this cyclic
order. -/
def Cone (m : ℕ) (w : ℕ → E3) : Prop :=
  ∀ i j k, i < j → j < k → k ≤ m → 0 < det3 (w i) (w j) (w k)

variable {m : ℕ} {w : ℕ → E3} {W : ℕ → ℂ} {n p q : E3} {p' : ℂ}

theorem Cone.cyc (hw : Cone m w) {x y z : ℕ} (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (h : x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y) : 0 < det3 (w x) (w y) (w z) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hw x y z h1 h2 hz
  · rw [← det3_rotate]; exact hw y z x h1 h2 hx
  · rw [← det3_rotate, ← det3_rotate]; exact hw z x y h1 h2 hy

theorem Cone.acyc (hw : Cone m w) {x y z : ℕ} (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (h : x < z ∧ z < y ∨ z < y ∧ y < x ∨ y < x ∧ x < z) : det3 (w x) (w y) (w z) < 0 := by
  have := hw.cyc hx hz hy h
  simp only [det3] at this ⊢; linarith

theorem det3_same (x y : E3) : det3 x y x = 0 := by simp only [det3]; ring

theorem det3_same' (x y : E3) : det3 x y y = 0 := by simp only [det3]; ring

/-- Every triangle of the list is congruent to its planar copy `W`, which runs counterclockwise,
and lies in a supporting plane that does not contain the origin. -/
def Good (m : ℕ) (w : ℕ → E3) (W : ℕ → ℂ) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ a k b, (a, k, b) ∈ T → Cong (w a) (w k) (w b) (W a) (W k) (W b) ∧
    Supp (w '' Iic m) (w a) (w k) (w b)

theorem mem_verts {i : ℕ} (h : i ≤ m) : w i ∈ w '' Iic m := ⟨i, h, rfl⟩

/-- The arc starts inside the polygon `a, …, b` and leaves it through the edge `a b`.

It starts at the vertex `c₀ + 1 = c₁ - 1`, or in the image of the apex over the edge from `c₀` to
`c₁ = c₀ + 1`. -/
theorem Triang.up {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T) (hw : Cone m w)
    (hG : Good m w W T) (hb : b ≤ m) (np : inner ℝ n p = 0) (nq : inner ℝ n q = 0) {c₀ c₁ : ℕ}
    (start : (c₁ = c₀ + 2 ∧ p = w (c₀ + 1) ∧ p' = W (c₀ + 1)) ∨
      (c₁ = c₀ + 1 ∧ p = 0 ∧ Cong (w c₀) p (w c₁) (W c₀) p' (W c₁)))
    (h0 : a ≤ c₀) (h1 : c₁ ≤ b) (hL : ∀ x, a ≤ x → x ≤ c₀ → 0 < inner ℝ n (w x))
    (hR : ∀ y, c₁ ≤ y → y ≤ b → inner ℝ n (w y) < 0)
    (hq : ∀ x y, a ≤ x → x < y → y ≤ b → 0 < det3 (w y) q (w x))
    (hp : ∀ x y, a ≤ x → x ≤ c₀ → c₁ ≤ y → y ≤ b → 0 ≤ det3 (w x) p (w y)) :
    St (w '' Iic m) n p q p' (w b) (w a) (W b) (W a) := by
  induction hT with
  | edge a =>
    rcases start with ⟨h, -⟩ | ⟨h, h2, h3⟩
    · omega
    obtain rfl : c₀ = a := by omega
    subst h
    exact St.start (hR _ le_rfl le_rfl) (hL _ le_rfl le_rfl) np h3 (Or.inl h2)
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    obtain ⟨hc, hs⟩ := hG a k b List.mem_cons_self
    have hd := hw a k b ak kb hb
    have g1 : Good m w W T₁ := fun x y z h => hG x y z (by simp [h])
    have g2 : Good m w W T₂ := fun x y z h => hG x y z (by simp [h])
    rcases le_or_gt c₁ k with h | h
    · -- it starts in the part `a, …, k`
      have := ih1 g1 (by omega) h0 h hL (fun y h1 h2 => hR y h1 (by omega))
        (fun x y h1 h2 h3 => hq x y h1 h2 (by omega))
        (fun x y h1 h2 h3 h4 => hp x y h1 h2 h3 (by omega))
      exact this.right (hL a le_rfl h0) np nq (hq a k le_rfl ak kb.le) (hp a k le_rfl h0 h kb.le)
        hc.rotate (by rw [det3_rotate]; exact hd) hs.rotate (mem_verts (by omega)) (mem_verts hb)
        (mem_verts (by omega)) (hR b h1 le_rfl)
    rcases le_or_gt k c₀ with h' | h'
    · -- it starts in the part `k, …, b`
      have := ih2 g2 hb h' h1 (fun x h1 h2 => hL x (by omega) h2) hR
        (fun x y h1 h2 h3 => hq x y (by omega) h2 h3)
        (fun x y h1 h2 h3 h4 => hp x y (by omega) h2 h3 h4)
      exact this.left (hL k ak.le h') (hR b h1 le_rfl) np nq (hq k b ak.le kb le_rfl)
        (hp k b ak.le h' h1 le_rfl) hc.rotate.rotate (by rw [det3_rotate, det3_rotate]; exact hd)
        hs.rotate.rotate (mem_verts hb) (mem_verts (by omega)) (mem_verts (by omega))
        (hL a le_rfl h0)
    · -- it starts at the vertex `k`
      rcases start with ⟨h2, rfl, rfl⟩ | ⟨h2, -⟩
      · obtain rfl : k = c₀ + 1 := by omega
        exact St.start (hR b h1 le_rfl) (hL a le_rfl h0) np hc (Or.inr ⟨hd, hs⟩)
      · omega

/-- The arc enters the polygon `a, …, b` through the edge `a b` and ends at its vertex `j`. -/
theorem Triang.down {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T) (hw : Cone m w)
    (hG : Good m w W T) (hb : b ≤ m) (np : inner ℝ n p = 0) {j : ℕ} (nq : inner ℝ n (w j) = 0)
    (h0 : a < j) (h1 : j < b) (hL : ∀ x, a ≤ x → x < j → inner ℝ n (w x) < 0)
    (hR : ∀ y, j < y → y ≤ b → 0 < inner ℝ n (w y))
    (hp : ∀ x y, a ≤ x → x < j → j < y → y ≤ b → 0 ≤ det3 (w y) p (w x))
    (h : St (w '' Iic m) n p (w j) p' (w a) (w b) (W a) (W b)) : ‖w j - p‖ ≤ ‖W j - p'‖ := by
  induction hT with
  | edge a => omega
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    obtain ⟨hc, hs⟩ := hG a k b List.mem_cons_self
    have hd := hw a k b ak kb hb
    have g1 : Good m w W T₁ := fun x y z h => hG x y z (by simp [h])
    have g2 : Good m w W T₂ := fun x y z h => hG x y z (by simp [h])
    have hq := hw a j b h0 h1 hb
    have hp' := hp a b le_rfl h0 h1 le_rfl
    have nb := hR b h1 le_rfl
    have na := hL a le_rfl h0
    have ma : w a ∈ w '' Iic m := mem_verts (by omega)
    have mk : w k ∈ w '' Iic m := mem_verts (by omega)
    rcases lt_trichotomy j k with h2 | rfl | h2
    · exact ih1 g1 (by omega) h0 h2 hL (fun y h3 h4 => hR y h3 (by omega))
        (fun x y h3 h4 h5 h6 => hp x y h3 h4 h5 (by omega))
        (h.left nb na np nq hq hp' hc hd hs ma mk (mem_verts hb) (hR k h2 kb.le))
    · exact h.finish nb np nq hq hp' hc ma mk (mem_verts hb)
    · exact ih2 g2 hb h2 h1 (fun x h3 h4 => hL x (by omega) h4) hR
        (fun x y h3 h4 h5 h6 => hp x y (by omega) h4 h5 h6)
        (h.right nb np nq hq hp' hc hd hs ma mk (mem_verts hb) (hL k ak.le h2))

/-- **Distances between vertices do not decrease in the unfolding.** -/
theorem Triang.expand_vertex {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T)
    (hw : Cone m w) (hG : Good m w W T) (hb : b ≤ m) (hab : ‖W b - W a‖ = ‖w b - w a‖) {i j : ℕ}
    (hi : a ≤ i) (hij : i < j) (hj : j ≤ b) : ‖w j - w i‖ ≤ ‖W j - W i‖ := by
  induction hT with
  | edge a =>
    obtain rfl : i = a := by omega
    obtain rfl : j = i + 1 := by omega
    exact hab.ge
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    obtain ⟨hc, hs⟩ := hG a k b List.mem_cons_self
    have hd := hw a k b ak kb hb
    have g1 : Good m w W T₁ := fun x y z h => hG x y z (by simp [h])
    have g2 : Good m w W T₂ := fun x y z h => hG x y z (by simp [h])
    have ma : w a ∈ w '' Iic m := mem_verts (by omega)
    have mk : w k ∈ w '' Iic m := mem_verts (by omega)
    have mb : w b ∈ w '' Iic m := mem_verts hb
    rcases le_or_gt j k with h1 | h1
    · exact ih1 g1 (by omega) (by rw [norm_sub_rev, hc.ak, norm_sub_rev]) hi h1
    rcases le_or_gt k i with h2 | h2
    · exact ih2 g2 hb (by rw [norm_sub_rev, hc.kb, norm_sub_rev]) h2 hj
    rcases hi.eq_or_lt with rfl | hi
    · rcases hj.eq_or_lt with rfl | hj
      · exact hab.ge
      -- from `j` upwards, to the vertex `a`
      obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
      have np : inner ℝ (crossp (w (c + 1)) (w a)) (w (c + 1)) = 0 := by
        rw [inner_crossp, det3_same]
      have nq : inner ℝ (crossp (w (c + 1)) (w a)) (w a) = 0 := by rw [inner_crossp, det3_same']
      have st := t2.up (p := w (c + 1)) (p' := W (c + 1)) (c₀ := c) (c₁ := c + 2) hw g2 hb np nq
        (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by omega)
        (fun x h3 h4 => by
          rw [inner_crossp]; exact hw.cyc (by omega) (by omega) (by omega) (by omega))
        (fun y h3 h4 => by
          rw [inner_crossp]; exact hw.acyc (by omega) (by omega) (by omega) (by omega))
        (fun x y h3 h4 h5 => hw.cyc (by omega) (by omega) (by omega) (by omega))
        (fun x y h3 h4 h5 h6 => (hw.cyc (by omega) (by omega) (by omega) (by omega)).le)
      have := st.finish
        (by rw [inner_crossp]; exact hw.cyc (by omega) (by omega) (by omega) (by omega)) np nq
        (by rw [det3_rotate, det3_rotate]; exact hd)
        (hw.cyc (by omega) (by omega) (by omega) (by omega)).le hc.rotate.rotate mb ma mk
      rwa [norm_sub_rev, norm_sub_rev (W (c + 1))]
    · -- from `i` upwards
      obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
      have np : inner ℝ (crossp (w (c + 1)) (w j)) (w (c + 1)) = 0 := by
        rw [inner_crossp, det3_same]
      have nq : inner ℝ (crossp (w (c + 1)) (w j)) (w j) = 0 := by rw [inner_crossp, det3_same']
      have st := t1.up (p := w (c + 1)) (p' := W (c + 1)) (c₀ := c) (c₁ := c + 2) hw g1 (by omega)
        np nq (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by omega)
        (fun x h3 h4 => by
          rw [inner_crossp]; exact hw.cyc (by omega) (by omega) (by omega) (by omega))
        (fun y h3 h4 => by
          rw [inner_crossp]; exact hw.acyc (by omega) (by omega) (by omega) (by omega))
        (fun x y h3 h4 h5 => hw.cyc (by omega) (by omega) (by omega) (by omega))
        (fun x y h3 h4 h5 h6 => (hw.cyc (by omega) (by omega) (by omega) (by omega)).le)
      have na : 0 < inner ℝ (crossp (w (c + 1)) (w j)) (w a) := by
        rw [inner_crossp]; exact hw.cyc (by omega) (by omega) (by omega) (by omega)
      have nk : inner ℝ (crossp (w (c + 1)) (w j)) (w k) < 0 := by
        rw [inner_crossp]; exact hw.acyc (by omega) (by omega) (by omega) (by omega)
      have hq : 0 < det3 (w k) (w j) (w a) :=
        hw.cyc (by omega) (by omega) (by omega) (by omega)
      have hp := (hw.cyc (x := a) (y := c + 1) (z := k) (by omega) (by omega) (by omega)
        (by omega)).le
      rcases hj.eq_or_lt with rfl | hj
      · exact st.finish na np nq hq hp hc.rotate mk mb ma
      · refine t2.down hw g2 hb np nq h1 hj (fun x h3 h4 => ?_) (fun y h3 h4 => ?_)
          (fun x y h3 h4 h5 h6 => (hw.cyc (by omega) (by omega) (by omega) (by omega)).le)
          (st.left na nk np nq hq hp hc.rotate (by rw [det3_rotate]; exact hd) hs.rotate mk mb ma
            ?_)
        · rw [inner_crossp]; exact hw.acyc (by omega) (by omega) (by omega) (by omega)
        · rw [inner_crossp]; exact hw.cyc (by omega) (by omega) (by omega) (by omega)
        · rw [inner_crossp]; exact hw.cyc (by omega) (by omega) (by omega) (by omega)

theorem inner_crossp_add (P P' Q x : E3) :
    inner ℝ (crossp (P + P') Q) x = det3 P Q x + det3 P' Q x := by
  rw [inner_crossp]; simp only [det3, PiLp.add_apply]; ring

/-- **The images of the apex over the edges `l, l + 1` keep their distance from all vertices.** -/
theorem Triang.expand_flap {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T) (hw : Cone m w)
    (hG : Good m w W T) (hb : b ≤ m) {l j : ℕ} {X : ℂ} (hl : a ≤ l) (hl' : l < b)
    (hX : Cong (w l) 0 (w (l + 1)) (W l) X (W (l + 1))) (hj : a ≤ j) (hj' : j ≤ b) :
    ‖w j‖ ≤ ‖W j - X‖ := by
  have ends (h : j = l ∨ j = l + 1) : ‖w j‖ ≤ ‖W j - X‖ := by
    rcases h with rfl | rfl
    · rw [hX.ak, sub_zero]
    · rw [norm_sub_rev, hX.kb, zero_sub, norm_neg]
  induction hT with
  | edge a => exact ends (by omega)
  | @glue a k b T₁ T₂ t1 t2 ih1 ih2 =>
    have ak := t1.lt
    have kb := t2.lt
    obtain ⟨hc, hs⟩ := hG a k b List.mem_cons_self
    have hd := hw a k b ak kb hb
    have g1 : Good m w W T₁ := fun x y z h => hG x y z (by simp [h])
    have g2 : Good m w W T₂ := fun x y z h => hG x y z (by simp [h])
    have ma : w a ∈ w '' Iic m := mem_verts (by omega)
    have mk : w k ∈ w '' Iic m := mem_verts (by omega)
    have mb : w b ∈ w '' Iic m := mem_verts hb
    by_cases he : j = l ∨ j = l + 1
    · exact ends he
    have np : inner ℝ (crossp (w l + w (l + 1)) (w j)) (0 : E3) = 0 := inner_zero_right _
    have nq : inner ℝ (crossp (w l + w (l + 1)) (w j)) (w j) = 0 := by
      rw [inner_crossp, det3_same']
    have z3 (x y : E3) : (0 : ℝ) ≤ det3 x 0 y := by simp [det3]
    -- the signs of the other vertices with respect to the plane of the arc
    have pos {x : ℕ} (hx : x ≤ m) (h1 : x = l ∨ l < j ∧ j < x ∨ j < x ∧ x < l ∨ x < l ∧ l < j) :
        0 < inner ℝ (crossp (w l + w (l + 1)) (w j)) (w x) := by
      rw [inner_crossp_add]
      rcases eq_or_ne x l with rfl | h2
      · rw [det3_same, zero_add]
        exact hw.cyc (by omega) (by omega) (by omega) (by omega)
      · exact add_pos (hw.cyc (by omega) (by omega) (by omega) (by omega))
          (hw.cyc (by omega) (by omega) (by omega) (by omega))
    have neg {x : ℕ} (hx : x ≤ m) (h0 : x ≠ l)
        (h1 : x = l + 1 ∨ l < x ∧ x < j ∨ x < j ∧ j < l ∨ j < l ∧ l < x) :
        inner ℝ (crossp (w l + w (l + 1)) (w j)) (w x) < 0 := by
      rw [inner_crossp_add]
      rcases eq_or_ne x (l + 1) with rfl | h2
      · rw [det3_same, add_zero]
        exact hw.acyc (by omega) (by omega) (by omega) (by omega)
      · exact add_neg (hw.acyc (by omega) (by omega) (by omega) (by omega))
          (hw.acyc (by omega) (by omega) (by omega) (by omega))
    rcases lt_or_ge l k with h1 | h1
    · rcases le_or_gt j k with h2 | h2
      · exact ih1 g1 (by omega) hl h1 hj h2
      have st := t1.up (c₀ := l) (c₁ := l + 1) hw g1 (by omega) np nq (Or.inr ⟨rfl, rfl, hX⟩) hl h1
        (fun x h3 h4 => pos (by omega) (by omega)) (fun y h3 h4 => neg (by omega) (by omega)
          (by omega))
        (fun x y h3 h4 h5 => hw.cyc (by omega) (by omega) (by omega) (by omega))
        (fun _ _ _ _ _ _ => z3 _ _)
      have na := pos (x := a) (by omega) (by omega)
      have hq : 0 < det3 (w k) (w j) (w a) :=
        hw.cyc (by omega) (by omega) (by omega) (by omega)
      rw [← sub_zero (w j)]
      rcases hj'.eq_or_lt with rfl | hj'
      · exact st.finish na np nq hq (z3 _ _) hc.rotate mk mb ma
      · exact t2.down hw g2 hb np nq h2 hj' (fun x h3 h4 => neg (by omega) (by omega) (by omega))
          (fun y h3 h4 => pos (by omega) (by omega)) (fun _ _ _ _ _ _ => z3 _ _)
          (st.left na (neg (by omega) (by omega) (by omega)) np nq hq (z3 _ _) hc.rotate
            (by rw [det3_rotate]; exact hd) hs.rotate mk mb ma (pos hb (by omega)))
    · rcases le_or_gt k j with h2 | h2
      · exact ih2 g2 hb h1 hl' h2 hj'
      have st := t2.up (c₀ := l) (c₁ := l + 1) hw g2 hb np nq (Or.inr ⟨rfl, rfl, hX⟩) h1 hl'
        (fun x h3 h4 => pos (by omega) (by omega)) (fun y h3 h4 => neg (by omega) (by omega)
          (by omega))
        (fun x y h3 h4 h5 => hw.cyc (by omega) (by omega) (by omega) (by omega))
        (fun _ _ _ _ _ _ => z3 _ _)
      have nk := pos (x := k) (by omega) (by omega)
      have hq : 0 < det3 (w b) (w j) (w k) :=
        hw.cyc (by omega) (by omega) (by omega) (by omega)
      rw [← sub_zero (w j)]
      rcases hj.eq_or_lt with rfl | hj
      · exact st.finish nk np nq hq (z3 _ _) hc.rotate.rotate mb ma mk
      · exact t1.down hw g1 (by omega) np nq hj h2 (fun x h3 h4 => neg (by omega) (by omega)
          (by omega)) (fun y h3 h4 => pos (by omega) (by omega)) (fun _ _ _ _ _ _ => z3 _ _)
          (st.right nk np nq hq (z3 _ _) hc.rotate.rotate
            (by rw [det3_rotate, det3_rotate]; exact hd) hs.rotate.rotate mb ma mk
            (neg (by omega) (by omega) (by omega)))

/-- **The image of the apex over the edge `b a` keeps its distance from all vertices.** -/
theorem Triang.expand_root {a b : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : Triang a b T) (hw : Cone m w)
    (hG : Good m w W T) (hb : b ≤ m) {j : ℕ} {X : ℂ}
    (hX : Cong (w b) 0 (w a) (W b) X (W a)) (hj : a ≤ j) (hj' : j ≤ b) : ‖w j‖ ≤ ‖W j - X‖ := by
  rcases hj.eq_or_lt with rfl | hj
  · rw [norm_sub_rev, hX.kb, zero_sub, norm_neg]
  rcases hj'.eq_or_lt with rfl | hj'
  · rw [hX.ak, sub_zero]
  have np : inner ℝ (crossp (w a + w b) (w j)) (0 : E3) = 0 := inner_zero_right _
  have nq : inner ℝ (crossp (w a + w b) (w j)) (w j) = 0 := by rw [inner_crossp, det3_same']
  have z3 (x y : E3) : (0 : ℝ) ≤ det3 x 0 y := by simp [det3]
  have hL (x : ℕ) (h1 : a ≤ x) (h2 : x < j) : inner ℝ (crossp (w a + w b) (w j)) (w x) < 0 := by
    rw [inner_crossp_add]
    have h3 := hw.acyc (x := b) (y := j) (z := x) hb (by omega) (by omega) (by omega)
    rcases h1.eq_or_lt with rfl | h1
    · rwa [det3_same, zero_add]
    · exact add_neg (hw.acyc (by omega) (by omega) (by omega) (by omega)) h3
  have hR (y : ℕ) (h1 : j < y) (h2 : y ≤ b) : 0 < inner ℝ (crossp (w a + w b) (w j)) (w y) := by
    rw [inner_crossp_add]
    have h3 := hw.cyc (x := a) (y := j) (z := y) (by omega) (by omega) (by omega) (by omega)
    rcases h2.eq_or_lt with rfl | h2
    · rwa [det3_same, add_zero]
    · exact add_pos h3 (hw.cyc (by omega) (by omega) (by omega) (by omega))
  have := hT.down hw hG hb np nq hj hj' hL hR (fun _ _ _ _ _ _ => z3 _ _)
    (St.start (hL a le_rfl hj) (hR b hj' le_rfl) np hX (Or.inl rfl))
  rwa [sub_zero] at this

end CyclicUnfolding
