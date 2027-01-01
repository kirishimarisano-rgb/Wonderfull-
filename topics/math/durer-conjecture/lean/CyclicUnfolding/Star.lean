module

public import CyclicUnfolding.StarNet
public import Mathlib.Data.Finset.Sort

/-!
# The Spanning Star Lemma

If a vertex `D` of a convex polyhedron is adjacent to all other vertices, then cutting all edges at
`D` gives an unfolding without overlap. `AdjacentToAll` is the hypothesis, `exists_cyclic_order`
lists the other vertices in cyclic order around `D`, and `spanning_star` is the result.
-/

@[expose] public section

open Set Topology

namespace CyclicUnfolding

/-- The vertex `D` of the convex hull of `D` and `V` is adjacent to every point of `V`: for every
`x` in `V`, the segment from `D` to `x` is an edge, so some functional is maximal over all vertices
exactly at `D` and `x`. -/
def AdjacentToAll (D : E3) (V : Finset E3) : Prop :=
  ∀ x ∈ V, ∃ f : E3 →ₗ[ℝ] ℝ, f x = f D ∧ ∀ y ∈ V, y ≠ x → f y < f D

variable {D : E3} {V : Finset E3}

/-! ### The cyclic order -/

theorem signs {p q β γ : ℝ} (hp : p < 0) (hq : q < 0) (h : β * p + γ * q = 0) :
    (0 < γ → β < 0) ∧ (γ < 0 → 0 < β) := by
  constructor <;> intro h1 <;> by_contra h2 <;> push Not at h2
  · have := mul_nonpos_of_nonneg_of_nonpos h2 hp.le
    have := mul_neg_of_pos_of_neg h1 hq
    linarith
  · have := mul_nonneg_of_nonpos_of_nonpos h2 hp.le
    have := mul_pos_of_neg_of_neg h1 hq
    linarith

theorem signs_zero {p q p' q' p'' q'' α β γ : ℝ} (hp : p < 0) (hq : q < 0) (hp' : p' < 0)
    (hq' : q' < 0) (hp'' : p'' < 0) (hq'' : q'' < 0) (h : β * p + γ * q = 0)
    (h' : α * p' + γ * q' = 0) (h'' : α * p'' + β * q'' = 0) : γ = 0 := by
  rcases lt_trichotomy γ 0 with h1 | h1 | h1
  · exact absurd ((signs hp'' hq'' h'').1 ((signs hp hq h).2 h1)) ((signs hp' hq' h').2 h1).not_gt
  · exact h1
  · exact absurd ((signs hp'' hq'' h'').2 ((signs hp hq h).1 h1)) ((signs hp' hq' h').1 h1).not_gt

/-- No plane through `D` contains three other vertices. -/
theorem AdjacentToAll.det_ne_zero (h : AdjacentToAll D V) {x y z : E3} (hx : x ∈ V) (hy : y ∈ V)
    (hz : z ∈ V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    det3 (x - D) (y - D) (z - D) ≠ 0 := by
  intro h0
  obtain ⟨f, f1, f2⟩ := h x hx
  obtain ⟨g, g1, g2⟩ := h y hy
  obtain ⟨k, k1, k2⟩ := h z hz
  have neg {f : E3 →ₗ[ℝ] ℝ} {x : E3} (h : f x < f D) : f (x - D) < 0 := by
    rw [map_sub]; linarith
  have zero {f : E3 →ₗ[ℝ] ℝ} {x : E3} (h : f x = f D) : f (x - D) = 0 := by
    rw [map_sub, h, sub_self]
  -- all determinants with `x` and `y` vanish
  have all (p : E3) : det3 (x - D) (y - D) p = 0 := by
    have c (f : E3 →ₗ[ℝ] ℝ) := congrArg f (cramer (x - D) (y - D) (z - D) p)
    simp only [h0, map_add, map_smul, smul_eq_mul, zero_mul] at c
    have c1 := c f
    have c2 := c g
    have c3 := c k
    rw [zero f1, mul_zero, zero_add] at c1
    rw [zero g1, mul_zero, add_zero] at c2
    rw [zero k1, mul_zero, add_zero] at c3
    exact signs_zero (neg (f2 y hy hxy.symm)) (neg (f2 z hz hxz.symm)) (neg (g2 x hx hxy))
      (neg (g2 z hz hyz.symm)) (neg (k2 x hx hxz)) (neg (k2 y hy hyz)) c1.symm c2.symm c3.symm
  -- so `x - D` and `y - D` are parallel
  have par (i : Fin 3) : (x - D) i • (y - D) = (y - D) i • (x - D) := by
    have a0 := all !₂[1, 0, 0]
    have a1 := all !₂[0, 1, 0]
    have a2 := all !₂[0, 0, 1]
    simp only [det3, Matrix.cons_val] at a0 a1 a2
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;> linarith
  have x0 : x - D = 0 := by
    ext i
    have := congrArg f (par i)
    rw [map_smul, map_smul, zero f1, smul_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (neg (f2 y hy hxy.symm)).ne
  have := neg (g2 x hx hxy)
  rw [x0, map_zero] at this; exact this.false

/-- The order around `D`, seen from the vertex `o`, is transitive. -/
theorem AdjacentToAll.det_trans (h : AdjacentToAll D V) {o x y z : E3} (ho : o ∈ V) (hx : x ∈ V)
    (hy : y ∈ V) (hz : z ∈ V) (ox : x ≠ o) (oy : y ≠ o) (oz : z ≠ o)
    (h1 : 0 < det3 (o - D) (x - D) (y - D)) (h2 : 0 < det3 (o - D) (y - D) (z - D)) :
    0 < det3 (o - D) (x - D) (z - D) := by
  obtain ⟨f, f1, f2⟩ := h o ho
  have neg {x : E3} (h : f x < f D) : f (x - D) < 0 := by rw [map_sub]; linarith
  have c := congrArg f (cramer (o - D) (x - D) (z - D) (y - D))
  have f0 : f (o - D) = 0 := by rw [map_sub, f1, sub_self]
  simp only [map_add, map_smul, f0, smul_eq_mul, mul_zero, zero_add] at c
  have a1 := mul_neg_of_pos_of_neg h2 (neg (f2 x hx ox))
  have a2 := mul_neg_of_pos_of_neg h1 (neg (f2 z hz oz))
  have a3 := neg (f2 y hy oy)
  by_contra hc
  have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) a3.le
  linarith

/-- Three vertices that are in order as seen from `o` are in cyclic order. -/
theorem AdjacentToAll.det_pos (h : AdjacentToAll D V) {o x y z : E3} (ho : o ∈ V) (hx : x ∈ V)
    (hy : y ∈ V) (hz : z ∈ V) (oy : y ≠ o) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (h1 : 0 < det3 (o - D) (x - D) (y - D)) (h2 : 0 < det3 (o - D) (y - D) (z - D)) :
    0 < det3 (x - D) (y - D) (z - D) := by
  refine (h.det_ne_zero hx hy hz xy yz xz).lt_or_gt.resolve_left fun hc => ?_
  obtain ⟨f, f1, f2⟩ := h y hy
  have neg {x : E3} (h : f x < f D) : f (x - D) < 0 := by rw [map_sub]; linarith
  have c := congrArg f (cramer (o - D) (x - D) (z - D) (y - D))
  have f0 : f (y - D) = 0 := by rw [map_sub, f1, sub_self]
  simp only [map_add, map_smul, f0, smul_eq_mul, mul_zero] at c
  have e : det3 (y - D) (x - D) (z - D) = -det3 (x - D) (y - D) (z - D) := by
    simp only [det3]; ring
  have a1 := mul_neg_of_pos_of_neg (show 0 < det3 (y - D) (x - D) (z - D) by rw [e]; linarith)
    (neg (f2 o ho oy.symm))
  have a2 := mul_neg_of_pos_of_neg h2 (neg (f2 x hx xy))
  have a3 := mul_neg_of_pos_of_neg h1 (neg (f2 z hz yz.symm))
  linarith

/-- **The neighbours of `D` have a cyclic order.** -/
theorem exists_cyclic_order (hV : 3 ≤ V.card) (h : AdjacentToAll D V) :
    ∃ (m : ℕ) (w : ℕ → E3), 2 ≤ m ∧ w '' Iic m = V ∧ InjOn w (Iic m) ∧
      Cone m fun i => w i - D := by
  classical
  obtain ⟨o, ho⟩ : V.Nonempty := Finset.card_pos.1 (by omega)
  let r : {x // x ∈ V.erase o} → {x // x ∈ V.erase o} → Prop := fun x y =>
    x = y ∨ 0 < det3 (o - D) (x - D) (y - D)
  have mem (x : {x // x ∈ V.erase o}) : (x : E3) ≠ o ∧ (x : E3) ∈ V := Finset.mem_erase.1 x.2
  have sw (x y : E3) : det3 (o - D) (y - D) (x - D) = -det3 (o - D) (x - D) (y - D) := by
    simp only [det3]; ring
  have : IsTrans _ r := ⟨by
    rintro x y z (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (h.det_trans ho (mem x).2 (mem y).2 (mem z).2 (mem x).1 (mem y).1 (mem z).1
        h1 h2)⟩
  have : Std.Antisymm r := ⟨by
    rintro x y (h1 | h1) (h2 | h2)
    · exact h1
    · exact h1
    · exact h2.symm
    · rw [sw] at h2; linarith⟩
  have : Std.Total r := ⟨by
    intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    have hxy' : (x : E3) ≠ y := fun h => hxy (Subtype.ext h)
    rcases (h.det_ne_zero ho (mem x).2 (mem y).2 (mem x).1.symm hxy'
      (mem y).1.symm).lt_or_gt with h1 | h1
    · refine Or.inr (Or.inr ?_); rw [sw]; linarith
    · exact Or.inl (Or.inr h1)⟩
  let L := (Finset.univ : Finset {x // x ∈ V.erase o}).sort r
  have hL : L.length = V.card - 1 := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem ho]
  have nodup : L.Nodup := Finset.sort_nodup _ _
  have pw : L.Pairwise r := Finset.pairwise_sort _ _
  have hlt {i j : ℕ} (hij : i < j) (hj : j < L.length) :
      (L[i] : E3) ≠ L[j] ∧ 0 < det3 (o - D) (L[i] - D) (L[j] - D) := by
    have ne : L[i] ≠ L[j] := fun h => hij.ne ((nodup.getElem_inj_iff).1 h)
    exact ⟨fun h => ne (Subtype.ext h),
      ((List.pairwise_iff_getElem.1 pw) i j (by omega) hj hij).resolve_left ne⟩
  let w : ℕ → E3 := fun i => if h : 0 < i ∧ i - 1 < L.length then L[i - 1] else o
  have w0 : w 0 = o := by simp [w]
  have ws {i : ℕ} (hi : i < L.length) : w (i + 1) = L[i] := by simp [w, hi]
  refine ⟨V.card - 1, w, by omega, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_Iic] at hi
      rcases i with _ | i
      · rw [w0]; exact ho
      · rw [ws (by omega)]; exact (mem _).2
    · intro hx
      by_cases hxo : x = o
      · exact ⟨0, mem_Iic.2 (Nat.zero_le _), by rw [w0, hxo]⟩
      · obtain ⟨i, hi, e⟩ := List.getElem_of_mem
          ((Finset.mem_sort r).2 (Finset.mem_univ ⟨x, Finset.mem_erase.2 ⟨hxo, hx⟩⟩))
        have hi : i < L.length := hi
        exact ⟨i + 1, mem_Iic.2 (by omega), by rw [ws hi]; exact congrArg Subtype.val e⟩
  · have key {i j : ℕ} (hij : i < j) (hj : j ≤ V.card - 1) : w i ≠ w j := by
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [ws (by omega)]
      rcases i with _ | i
      · rw [w0]; exact (mem _).1.symm
      · rw [ws (by omega)]; exact (hlt (by omega) (by omega)).1
    intro i hi j hj e
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd e (key h1 hj)
    · exact h1
    · exact absurd e.symm (key h1 hi)
  · intro i j k hij hjk hk
    obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have jk := hlt (i := j) (j := k) (by omega) (by omega)
    change 0 < det3 (w i - D) (w (j + 1) - D) (w (k + 1) - D)
    rw [ws (by omega), ws (by omega)]
    rcases i with _ | i
    · rw [w0]; exact jk.2
    · rw [ws (by omega)]
      have ij := hlt (i := i) (j := j) (by omega) (by omega)
      have ik := hlt (i := i) (j := k) (by omega) (by omega)
      exact h.det_pos ho (mem _).2 (mem _).2 (mem _).2 (mem _).1 ij.1 jk.1 ik.1 ij.2 jk.2

/-! ### Moving the apex to the origin -/

variable {m : ℕ} {w : ℕ → E3} {T : List (ℕ × ℕ × ℕ)} {W X : ℕ → ℂ}

theorem Cong.translate {A K B : E3} {A' K' B' : ℂ} (D : E3) :
    Cong (A - D) (K - D) (B - D) A' K' B' ↔ Cong A K B A' K' B' := by
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · rw [sub_sub_sub_cancel_right] at h1 h2 h3; exact ⟨h1, h2, h3, h4⟩
  · exact ⟨by rwa [sub_sub_sub_cancel_right], by rwa [sub_sub_sub_cancel_right],
      by rwa [sub_sub_sub_cancel_right], h4⟩

theorem isStarUnfolding_translate :
    IsStarUnfolding m 0 (fun i => w i - D) T W X ↔ IsStarUnfolding m D w T W X := by
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨fun a k b h => (Cong.translate D).1 (h1 a k b h), fun l hl => ?_⟩
    have := h2 l hl
    rw [← sub_self D] at this
    exact (Cong.translate D).1 this
  · refine ⟨fun a k b h => (Cong.translate D).2 (h1 a k b h), fun l hl => ?_⟩
    have := (Cong.translate D).2 (h2 l hl)
    rwa [sub_self D] at this

theorem frontier_translate (h : frontier (starHull m fun i => w i - D) =
    starSurface m 0 (fun i => w i - D) T) :
    frontier (convexHull ℝ (insert D (w '' Iic m))) = starSurface m D w T := by
  have hull (S : Set E3) : (fun z => z + D) '' convexHull ℝ S =
      convexHull ℝ ((fun z => z + D) '' S) :=
    (AffineEquiv.vaddConst ℝ D).toAffineMap.image_convexHull S
  have h1 : insert D (w '' Iic m) = (fun z => z + D) '' insert 0 ((fun i => w i - D) '' Iic m) := by
    rw [image_insert_eq, image_image]; simp
  have h2 : starSurface m D w T = (fun z => z + D) '' starSurface m 0 (fun i => w i - D) T := by
    unfold starSurface
    simp only [image_union, image_iUnion, hull, image_insert_eq, image_singleton, sub_add_cancel,
      zero_add]
  rw [h1, h2, ← h, ← hull]
  exact ((Homeomorph.addRight D).image_frontier _).symm

/-! ### The Spanning Star Lemma -/

/-- The surface is cut into the triangles of `T` and the triangles at `D`, and no two of these
triangles overlap in the layout `W, X`. -/
def NoStarOverlap (m : ℕ) (T : List (ℕ × ℕ × ℕ)) (W X : ℕ → ℂ) : Prop :=
  ∀ t t', IsStarTriangle m T t → IsStarTriangle m T t' → t ≠ t' →
    Disjoint (interior (planeTri W X t)) (interior (planeTri W X t'))

/-- No two of the triangles have a common inner point in space. -/
def IsDissection (m : ℕ) (D : E3) (w : ℕ → E3) (T : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t t', IsStarTriangle m T t → IsStarTriangle m T t' → ∀ α β : Fin 3 → ℝ, (∀ i, 0 < α i) →
    (∀ i, 0 < β i) → α 0 + α 1 + α 2 = 1 → β 0 + β 1 + β 2 = 1 →
    bary α (spaceCorner D w ∘ t) = bary β (spaceCorner D w ∘ t') → t = t'

theorem isDissection (hm : 2 ≤ m) (hw : Cone m fun i => w i - D) (hT : Triang 0 m T) :
    IsDissection m D w T := by
  intro t t' ht ht' α β hα hβ sα sβ e
  have c (x : Corner) : spaceCorner 0 (fun i => w i - D) x = spaceCorner D w x - D := by
    rcases x with i | l
    · rfl
    · exact (sub_self D).symm
  have move {γ : Fin 3 → ℝ} (h : γ 0 + γ 1 + γ 2 = 1) (t : Fin 3 → Corner) :
      bary γ (spaceCorner 0 (fun i => w i - D) ∘ t) = bary γ (spaceCorner D w ∘ t) - D := by
    have g0 : γ 0 = 1 - γ 1 - γ 2 := by linarith
    simp only [bary, Function.comp, c, g0]; module
  exact space_disjoint hm hw hT ht ht' hα hβ (by rw [move sα, move sβ, e])

/-- The result for vertices that are given in cyclic order around `D`. -/
theorem cone_star (hm : 2 ≤ m) (hw : Cone m fun i => w i - D) :
    ∃ T, Triang 0 m T ∧
      frontier (convexHull ℝ (insert D (w '' Iic m))) = starSurface m D w T ∧
      IsDissection m D w T ∧ (∃ W X, IsStarUnfolding m D w T W X) ∧
      ∀ W X, IsStarUnfolding m D w T W X → NoStarOverlap m T W X := by
  obtain ⟨T, hT, hF⟩ := exists_triang hm hw
  obtain ⟨W, X, h⟩ := exists_starUnfolding hm hw hT
  exact ⟨T, hT, frontier_translate (frontier_eq_star hm hw hT hF),
    isDissection hm hw hT, ⟨W, X, isStarUnfolding_translate.1 h⟩, fun W X h t t' ht ht' hne =>
      (isStarUnfolding_translate.2 h).disjoint hm hw hT hF ht ht' hne⟩

/-- **Spanning Star Lemma.** Let the vertex `D` of a convex polyhedron be adjacent to all other
vertices, and let `V` be the set of these. Then the other vertices can be listed as `w 0, …, w m`
such that the triangles `w l, D, w (l + 1)` and a triangulation `T` of the faces that do not contain
`D` form the surface, without common inner points. After cutting all edges at `D` the surface can be
flattened, and in every such layout no two triangles overlap. -/
theorem spanning_star (hV : 3 ≤ V.card) (h : AdjacentToAll D V) :
    ∃ (m : ℕ) (w : ℕ → E3) (T : List (ℕ × ℕ × ℕ)),
      w '' Iic m = V ∧ InjOn w (Iic m) ∧ Triang 0 m T ∧
      frontier (convexHull ℝ (insert D (V : Set E3))) = starSurface m D w T ∧
      IsDissection m D w T ∧ (∃ W X, IsStarUnfolding m D w T W X) ∧
      ∀ W X, IsStarUnfolding m D w T W X → NoStarOverlap m T W X := by
  obtain ⟨m, w, hm, e, inj, hw⟩ := exists_cyclic_order hV h
  obtain ⟨T, hT, hS, h0, h1, h2⟩ := cone_star hm hw
  exact ⟨m, w, T, e, inj, hT, by rw [← e]; exact hS, h0, h1, h2⟩

end CyclicUnfolding
