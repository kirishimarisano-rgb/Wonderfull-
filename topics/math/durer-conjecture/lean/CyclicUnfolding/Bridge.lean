module

public import CyclicUnfolding.Star
public import CyclicUnfolding.Overlap

/-!
# Common convex-hull bridge separation

Cut the surface along the cycle `v 0, v 1, …, v n, v 0`, except for one edge `e`. This leaves the
fan of `v 0` and the fan of `v n`, hinged at `e`. `IsZipper.noOverlap` shows that the two fans do
not overlap if `e` is on the boundary of the convex hull of each of them. That a single fan does not
overlap itself follows from the distance theorem for star unfoldings, because each fan is a part of
the star unfolding at the other apex.
-/

@[expose] public section

open Real InnerProductGeometry Set Topology
open scoped ComplexConjugate

namespace CyclicUnfolding

/-! ### Definitions -/

/-- All ordered quadruples that contain `v 0` or `v n` have the same orientation, given by the sign
of `ε`. Then `v 0` and `v n` are adjacent to all other vertices, and the faces are the triangles
`v 0, v i, v (i + 1)` and `v i, v (i + 1), v n`, see `Bistar.frontier_eq_fans`. Every `Alternating`
sequence has this property, in particular the vertices of a cyclic polytope and of its affine
images. -/
def Bistar (n : ℕ) (ε : ℝ) (v : ℕ → E3) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l ≤ n → i = 0 ∨ l = n →
    0 < ε * vol (v i) (v j) (v k) (v l)

theorem Alternating.bistar {n : ℕ} {ε : ℝ} {v : ℕ → E3} (hv : Alternating n ε v) :
    Bistar n ε v := fun i j k l h1 h2 h3 h4 _ => hv i j k l h1 h2 h3 h4

/-- `P` is a planar layout of the faces `v 0, v i, v (i + 1)` with the edges at `v 0` uncut. -/
structure IsLowerFan (n : ℕ) (v : ℕ → E3) (P : ℕ → ℂ) : Prop where
  congr : ∀ i, 1 ≤ i → i < n →
    dist (P 0) (P i) = dist (v 0) (v i) ∧
    dist (P 0) (P (i + 1)) = dist (v 0) (v (i + 1)) ∧
    dist (P i) (P (i + 1)) = dist (v i) (v (i + 1))
  /-- The triangles `i` and `i + 1` are on opposite sides of their common edge. -/
  turn : ∀ i, 1 ≤ i → i + 1 < n → Opp (P 0) (P (i + 1)) (P i) (P (i + 2))

/-- `Q` is a planar layout of the faces `v n, v i, v (i + 1)` with the edges at `v n` uncut. -/
structure IsUpperFan (n : ℕ) (v : ℕ → E3) (Q : ℕ → ℂ) : Prop where
  congr : ∀ i, i + 1 < n →
    dist (Q n) (Q i) = dist (v n) (v i) ∧
    dist (Q n) (Q (i + 1)) = dist (v n) (v (i + 1)) ∧
    dist (Q i) (Q (i + 1)) = dist (v i) (v (i + 1))
  /-- The triangles `i` and `i + 1` are on opposite sides of their common edge. -/
  turn : ∀ i, i + 2 < n → Opp (Q n) (Q (i + 1)) (Q i) (Q (i + 2))

/-- The third vertex of the lower face at the cycle edge from `k` to `nx n k`. -/
def lowerThird (n k : ℕ) : ℕ := if k = 0 then 2 else if k = n then n - 1 else 0

/-- The third vertex of the upper face at the cycle edge from `k` to `nx n k`. -/
def upperThird (n k : ℕ) : ℕ := if k = n then 1 else if k + 1 = n then n - 2 else n

/-- `P` and `Q` are the planar positions of the vertices in the two fans, after cutting all edges of
the cycle `v 0, v 1, …, v n, v 0` except the edge from `v k` to `v (nx n k)`, where `nx n k = k + 1`
for `k < n` and `nx n n = 0`. The two fans share this edge, and the two triangles at it lie on
opposite sides. -/
structure IsZipper (n : ℕ) (v : ℕ → E3) (k : ℕ) (P Q : ℕ → ℂ) : Prop where
  lower : IsLowerFan n v P
  upper : IsUpperFan n v Q
  glue : P k = Q k
  glue' : P (nx n k) = Q (nx n k)
  hinge : Opp (P k) (P (nx n k)) (P (lowerThird n k)) (Q (upperThird n k))

/-- No two of the `2 (n - 1)` triangles overlap. -/
structure NoOverlap (n : ℕ) (P Q : ℕ → ℂ) : Prop where
  lower : ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j < n → i ≠ j →
    Disjoint (interior (tri (P 0) (P i) (P (i + 1)))) (interior (tri (P 0) (P j) (P (j + 1))))
  upper : ∀ i j, i + 1 < n → j + 1 < n → i ≠ j →
    Disjoint (interior (tri (Q n) (Q i) (Q (i + 1)))) (interior (tri (Q n) (Q j) (Q (j + 1))))
  both : ∀ i j, 1 ≤ i → i < n → j + 1 < n →
    Disjoint (interior (tri (P 0) (P i) (P (i + 1)))) (interior (tri (Q n) (Q j) (Q (j + 1))))

/-- The edge from `R k` to `R (nx n k)` is on the boundary of the convex hull of the layout `R`. -/
def IsHullEdge (n : ℕ) (R : ℕ → ℂ) (k : ℕ) : Prop :=
  segment ℝ (R k) (R (nx n k)) ⊆ frontier (convexHull ℝ (R '' Iic n))

variable {n : ℕ} {ε : ℝ} {v : ℕ → E3} {P Q : ℕ → ℂ} {k : ℕ}

/-! ### One fan -/

/-- The faces `0, i, i + 1` as a triangulation of the polygon `0, …, j + 1`. -/
def fanList : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | j + 1 => (0, j + 1, j + 2) :: (fanList j ++ [])

theorem triang_fanList (j : ℕ) : Triang 0 (j + 1) (fanList j) := by
  induction j with
  | zero => exact .edge 0
  | succ j ih => exact .glue ih (.edge (j + 1))

theorem fan_mem {j i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) : (0, i, i + 1) ∈ fanList j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases h2.eq_or_lt with rfl | h2
    · simp [fanList]
    · simp only [fanList, List.append_nil, List.mem_cons]; exact Or.inr (ih (by omega))

theorem mem_fanList {j x y z : ℕ} (h : (x, y, z) ∈ fanList j) :
    x = 0 ∧ 1 ≤ y ∧ y ≤ j ∧ z = y + 1 := by
  induction j with
  | zero => simp [fanList] at h
  | succ j ih =>
    simp only [fanList, List.append_nil, List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h
    · omega
    · have := ih h; omega

/-- The other apex `v (m + 1)` is adjacent to all vertices. -/
theorem Bistar.cone {m : ℕ} (hv : Bistar (m + 1) (-1) v) :
    Cone m fun i => v i - v (m + 1) := by
  intro i j k hij hjk hk
  have h1 := hv i j k (m + 1) hij hjk (by omega) le_rfl (Or.inr rfl)
  have h2 := vol_front (v (m + 1)) (v i) (v j) (v k)
  have h3 : 0 < vol (v (m + 1)) (v i) (v j) (v k) := by linarith
  exact h3

theorem Bistar.faces {m : ℕ} (hv : Bistar (m + 1) (-1) v) :
    Faces m (fun i => v i - v (m + 1)) (fanList (m - 1)) := by
  intro a k b h
  obtain ⟨rfl, h1, h2, rfl⟩ := mem_fanList h
  obtain ⟨f, M, hf⟩ := exists_functional 1 (v 0) (v k) (v (k + 1))
  have z (a b c : E3) : vol a b c a = 0 ∧ vol a b c b = 0 ∧ vol a b c c = 0 := by
    simp only [vol, det3, PiLp.sub_apply]; refine ⟨?_, ?_, ?_⟩ <;> ring
  obtain ⟨z1, z2, z3⟩ := z (v 0) (v k) (v (k + 1))
  have e1 := hf (v 0)
  have e2 := hf (v k)
  have e3 := hf (v (k + 1))
  rw [z1, mul_zero] at e1
  rw [z2, mul_zero] at e2
  rw [z3, mul_zero] at e3
  have neg (x : ℕ) (hx : x ≤ m + 1) (h3 : x ≠ 0) (h4 : x ≠ k) (h5 : x ≠ k + 1) :
      f (v x) - M < 0 := by
    rw [hf]
    rcases lt_or_gt_of_ne h4 with h6 | h6
    · have := hv 0 x k (k + 1) (by omega) h6 (by omega) (by omega) (Or.inl rfl)
      rw [vol_second]; linarith
    · have := hv 0 k (k + 1) x h1 (by omega) (by omega) hx (Or.inl rfl)
      linarith
  have hl := neg (m + 1) le_rfl (by omega) (by omega) (by omega)
  refine ⟨f, M - f (v (m + 1)), by linarith, by rw [map_sub]; linarith,
    by rw [map_sub]; linarith, by rw [map_sub]; linarith, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_Iic] at hx
  change f (v x - v (m + 1)) ≤ _
  rw [map_sub]
  refine sub_le_sub_right ?_ _
  by_cases h3 : x = 0
  · rw [h3]; linarith
  by_cases h4 : x = k
  · rw [h4]; linarith
  by_cases h5 : x = k + 1
  · rw [h5]; linarith
  · linarith [neg x (by omega) h3 h4 h5]

/-- The two fans are the whole surface. -/
theorem Bistar.frontier_eq_fans (hn : 3 ≤ n) (hv : Bistar n ε v) :
    frontier (convexHull ℝ (v '' Iic n)) = fans n v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key {v : ℕ → E3} (hv : Bistar (m + 1) (-1) v) :
      frontier (convexHull ℝ (v '' Iic (m + 1))) = fans (m + 1) v := by
    have hT := triang_fanList (m - 1)
    rw [show m - 1 + 1 = m by omega] at hT
    have h := frontier_translate (frontier_eq_star (by omega) hv.cone hT hv.faces)
    have e : insert (v (m + 1)) (v '' Iic m) = v '' Iic (m + 1) := by
      rw [← image_insert_eq]; congr 1; ext i; simp only [mem_insert_iff, mem_Iic]; omega
    rw [e] at h
    rw [h]
    ext p
    simp only [starSurface, fans, mem_union, mem_iUnion, exists_prop]
    have c (a b c : E3) : ({a, b, c} : Set E3) = {a, c, b} := by rw [pair_comm]
    have c' (a b c : E3) : ({a, b, c} : Set E3) = {c, a, b} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    constructor
    · rintro (⟨⟨x, y, z⟩, h1, h2⟩ | ⟨l, hl, h2⟩)
      · obtain ⟨rfl, h3, h4, rfl⟩ := mem_fanList h1
        exact Or.inl ⟨y, ⟨h3, by omega⟩, h2⟩
      · rcases (mem_Iic.1 hl).eq_or_lt with rfl | hl
        · rw [nx_self, c'] at h2
          exact Or.inl ⟨l, ⟨by omega, by omega⟩, h2⟩
        · rw [nx_of_lt hl, c] at h2
          exact Or.inr ⟨l, by rw [mem_Iio]; omega, h2⟩
    · rintro (⟨i, ⟨h1, h2⟩, h3⟩ | ⟨i, h1, h2⟩)
      · rcases (show i ≤ m by omega).eq_or_lt with rfl | h4
        · exact Or.inr ⟨i, mem_Iic.2 le_rfl, by rw [nx_self, c']; exact h3⟩
        · exact Or.inl ⟨_, fan_mem h1 (by omega), h3⟩
      · rw [mem_Iio] at h1
        exact Or.inr ⟨i, by rw [mem_Iic]; omega, by rw [nx_of_lt (by omega), c]; exact h2⟩
  have h0 := hv 0 1 2 3 (by omega) (by omega) (by omega) hn (Or.inl rfl)
  rcases lt_or_ge ε 0 with h | h
  · refine key fun i j k l h1 h2 h3 h4 h5 => ?_
    have := neg_of_mul_pos_right (hv i j k l h1 h2 h3 h4 h5) h.le
    linarith
  · have h6 := frontier_eq_fans_isometry (LinearIsometryEquiv.neg ℝ)
      (key (v := fun i => -v i) fun i j k l h1 h2 h3 h4 h5 => by
        have := pos_of_mul_pos_right (hv i j k l h1 h2 h3 h4 h5) h
        have e : vol (-v i) (-v j) (-v k) (-v l) = -vol (v i) (v j) (v k) (v l) := by
          simp only [vol, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
        change 0 < -1 * vol (-v i) (-v j) (-v k) (-v l)
        rw [e]; linarith)
    simpa using h6

theorem fan_expand_aux {m : ℕ} (hm : 2 ≤ m) (hv : Bistar (m + 1) (-1) v)
    (h : ∀ i, 1 ≤ i → i ≤ m →
      Cong (v 0) (v i) (v (i + 1)) (P 0) (P i) (P (i + 1))) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m + 1) : ‖v j - v i‖ ≤ ‖P j - P i‖ := by
  have hT := triang_fanList (m - 1)
  rw [show m - 1 + 1 = m by omega] at hT
  have good : Good m (fun i => v i - v (m + 1)) P (fanList (m - 1)) := fun a k b hab => by
    refine ⟨?_, hv.faces a k b hab⟩
    obtain ⟨rfl, h1, h2, rfl⟩ := mem_fanList hab
    exact (Cong.translate _).2 (h k h1 (by omega))
  have root := (h m (by omega) le_rfl).rotate
  rcases hj.eq_or_lt with rfl | hj
  · have := hT.expand_root hv.cone good le_rfl (j := i) (X := P (m + 1))
      (by
        have := (Cong.translate (v (m + 1))).2 root
        rwa [sub_self] at this) (Nat.zero_le i) (by omega)
    rw [norm_sub_rev, norm_sub_rev (P (m + 1))]
    exact this
  · have := hT.expand_vertex hv.cone good le_rfl
      (by rw [sub_sub_sub_cancel_right]; exact root.ab) (Nat.zero_le i) hij (by omega)
    rwa [sub_sub_sub_cancel_right] at this

/-- All triangles of a fan have the same orientation. -/
theorem IsLowerFan.orient (hn : 3 ≤ n) (hP : IsLowerFan n v P) : ∃ s : ℝ, s * s = 1 ∧
    ∀ i, 1 ≤ i → i < n → 0 < s * cr (P i - P 0) (P (i + 1) - P 0) := by
  have sw (a b : ℂ) : cr b a = -cr a b := by simp only [cr]; ring
  have step {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 < n) :
      0 < cr (P i - P 0) (P (i + 1) - P 0) * cr (P (i + 1) - P 0) (P (i + 2) - P 0) := by
    have := hP.turn i h1 h2
    unfold Opp at this
    rw [sw (P i - P 0)] at this; linarith
  have ne := left_ne_zero_of_mul (step (i := 1) le_rfl (by omega)).ne'
  have all {s : ℝ} (h0 : 0 < s * cr (P 1 - P 0) (P (1 + 1) - P 0)) (i : ℕ) (h1 : 1 ≤ i) :
      i < n → 0 < s * cr (P i - P 0) (P (i + 1) - P 0) := by
    induction i, h1 using Nat.le_induction with
    | base => exact fun _ => h0
    | succ i h1 ih =>
      intro h2
      have h3 := mul_pos (ih (by omega)) (step h1 h2)
      have h4 := mul_self_pos.2 (left_ne_zero_of_mul (step h1 h2).ne')
      refine (mul_pos_iff_of_pos_left h4).1 (lt_of_lt_of_eq h3 (by ring))
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨-1, by norm_num, all (by linarith)⟩
  · exact ⟨1, by norm_num, all (by linarith)⟩

theorem cr_conj (a b : ℂ) : cr (conj a) (conj b) = -cr a b := by simp [cr]; ring

/-- **In a fan no distance between two vertices is smaller than in space.** -/
theorem IsLowerFan.expand (hn : 3 ≤ n) (hv : Bistar n ε v) (hP : IsLowerFan n v P) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : ‖v i - v j‖ ≤ ‖P i - P j‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- we may reflect the polytope and the plane
  have key {v' : ℕ → E3} {P' : ℕ → ℂ} (hv' : Bistar (m + 1) (-1) v')
      (dv : ∀ i j, ‖v' i - v' j‖ = ‖v i - v j‖) (dP : ∀ i j, ‖P' i - P' j‖ = ‖P i - P j‖)
      (or : ∀ i, 1 ≤ i → i < m + 1 → 0 < cr (P' i - P' 0) (P' (i + 1) - P' 0)) :
      ‖v i - v j‖ ≤ ‖P i - P j‖ := by
    have c (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
        Cong (v' 0) (v' i) (v' (i + 1)) (P' 0) (P' i) (P' (i + 1)) := by
      obtain ⟨a1, a2, a3⟩ := hP.congr i h1 (by omega)
      rw [dist_eq_norm, dist_eq_norm] at a1 a2 a3
      exact ⟨by rw [dv, dP, a2], by rw [dv, dP, a1], by rw [dv, dP, a3], or i h1 (by omega)⟩
    rcases lt_trichotomy i j with h | rfl | h
    · have := fan_expand_aux (by omega) hv' c h hj
      rw [dv, dP] at this; rwa [norm_sub_rev, norm_sub_rev (P i)]
    · simp
    · have := fan_expand_aux (by omega) hv' c h hi
      rwa [dv, dP] at this
  have keyP {v' : ℕ → E3} (hv' : Bistar (m + 1) (-1) v')
      (dv : ∀ i j, ‖v' i - v' j‖ = ‖v i - v j‖) : ‖v i - v j‖ ≤ ‖P i - P j‖ := by
    obtain ⟨s, hs, or⟩ := hP.orient hn
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl
    · exact key hv' dv (fun _ _ => rfl) fun i h1 h2 => by have := or i h1 h2; rwa [one_mul] at this
    · refine key (P' := fun i => conj (P i)) hv' dv (fun i j => ?_) fun i h1 h2 => ?_
      · rw [← map_sub, Complex.norm_conj]
      · rw [← map_sub, ← map_sub, cr_conj]; have := or i h1 h2; linarith
  have h0 := hv 0 1 2 3 (by omega) (by omega) (by omega) hn (Or.inl rfl)
  rcases lt_or_ge ε 0 with h | h
  · refine keyP (v' := v) (fun i j k l h1 h2 h3 h4 h5 => ?_) fun _ _ => rfl
    have := hv i j k l h1 h2 h3 h4 h5
    have := neg_of_mul_pos_right this h.le
    linarith
  · refine keyP (v' := fun i => -v i) (fun i j k l h1 h2 h3 h4 h5 => ?_) fun i j => ?_
    · have := pos_of_mul_pos_right (hv i j k l h1 h2 h3 h4 h5) h
      have e : vol (-v i) (-v j) (-v k) (-v l) = -vol (v i) (v j) (v k) (v l) := by
        simp only [vol, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      change 0 < -1 * vol (-v i) (-v j) (-v k) (-v l)
      rw [e]; linarith
    · rw [← norm_neg]; congr 1; abel

/-- An affine function at a point of a triangle. -/
theorem affine_bary {f : E3 →ₗ[ℝ] ℝ} {M : ℝ} {α : Fin 3 → ℝ} (hα : α 0 + α 1 + α 2 = 1)
    (A B C : E3) : f (bary α ![A, B, C]) - M =
      α 0 * (f A - M) + α 1 * (f B - M) + α 2 * (f C - M) := by
  rw [map_bary]
  simp only [Matrix.cons_val]
  linear_combination M * hα

/-- Two faces at `v 0` have no common inner point. -/
theorem fan_space_disjoint (hv : Bistar n ε v) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j < n) {α β : Fin 3 → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (sα : α 0 + α 1 + α 2 = 1) (sβ : β 0 + β 1 + β 2 = 1) :
    bary α ![v 0, v i, v (i + 1)] ≠ bary β ![v 0, v j, v (j + 1)] := by
  -- they are on different sides of the plane through `v 0`, `v j` and `v n`
  obtain ⟨f, M, hf⟩ := exists_functional ε (v 0) (v j) (v n)
  have z (a b : E3) : vol a b (v n) a = 0 ∧ vol a b (v n) b = 0 ∧ vol a b (v n) (v n) = 0 := by
    simp only [vol, det3, PiLp.sub_apply]; refine ⟨?_, ?_, ?_⟩ <;> ring
  obtain ⟨z1, z2, z3⟩ := z (v 0) (v j)
  have low {x : ℕ} (h1 : 0 < x) (h2 : x < j) : 0 < f (v x) - M := by
    rw [hf, vol_second]; exact hv 0 x j n h1 h2 hj le_rfl (Or.inl rfl)
  have high {x : ℕ} (h1 : j < x) (h2 : x < n) : f (v x) - M < 0 := by
    have := hv 0 j x n (by omega) h1 h2 le_rfl (Or.inl rfl)
    rw [hf, vol_third]; linarith
  intro e
  have e1 := affine_bary (f := f) (M := M) sα (v 0) (v i) (v (i + 1))
  have e2 := affine_bary (f := f) (M := M) sβ (v 0) (v j) (v (j + 1))
  rw [hf (v 0), z1, mul_zero, mul_zero, zero_add] at e1 e2
  rw [hf (v j), z2, mul_zero, mul_zero, zero_add] at e2
  have a1 := mul_pos (hα 1) (low (x := i) hi hij)
  have a2 : 0 ≤ f (v (i + 1)) - M := by
    rcases (show i + 1 ≤ j from hij).eq_or_lt with h | h
    · rw [h, hf, z2, mul_zero]
    · exact (low (by omega) h).le
  have a3 : f (v (j + 1)) - M ≤ 0 := by
    rcases (show j + 1 ≤ n from hj).eq_or_lt with h | h
    · rw [h, hf, z3, mul_zero]
    · exact (high (by omega) h).le
  have a4 := mul_nonneg (hα 2).le a2
  have a5 := mul_nonpos_of_nonneg_of_nonpos (hβ 2).le a3
  rw [e] at e1
  linarith

/-- The triangles of a fan are not degenerate. -/
theorem IsLowerFan.cr_ne (hn : 3 ≤ n) (hP : IsLowerFan n v P) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    cr (P i - P 0) (P (i + 1) - P 0) ≠ 0 := by
  obtain ⟨s, -, h⟩ := hP.orient hn
  exact right_ne_zero_of_mul (h i h1 h2).ne'

/-- **A fan does not overlap itself.** -/
theorem IsLowerFan.disjoint (hn : 3 ≤ n) (hv : Bistar n ε v) (hP : IsLowerFan n v P)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j < n) :
    Disjoint (interior (tri (P 0) (P i) (P (i + 1)))) (interior (tri (P 0) (P j) (P (j + 1)))) := by
  have sides {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) (a b : Fin 3) :
      ‖(![P 0, P i, P (i + 1)] : Fin 3 → ℂ) a - (![P 0, P i, P (i + 1)] : Fin 3 → ℂ) b‖ =
      ‖(![v 0, v i, v (i + 1)] : Fin 3 → E3) a - (![v 0, v i, v (i + 1)] : Fin 3 → E3) b‖ := by
    obtain ⟨a1, a2, a3⟩ := hP.congr i h1 h2
    have b1 := a1
    have b2 := a2
    have b3 := a3
    rw [dist_eq_norm, dist_eq_norm] at a1 a2 a3
    rw [dist_comm, dist_comm (v _), dist_eq_norm, dist_eq_norm] at b1 b2 b3
    fin_cases a <;> fin_cases b <;> first | assumption | simp
  refine disjoint_of_expand (P := ![v 0, v i, v (i + 1)]) (Q := ![v 0, v j, v (j + 1)])
    (P' := ![P 0, P i, P (i + 1)]) (Q' := ![P 0, P j, P (j + 1)]) (sides hi (by omega))
    (sides (by omega) hj) ?_ (hP.cr_ne hn hi (by omega)) (hP.cr_ne hn (by omega) hj)
    fun α β hα hβ sα sβ => fan_space_disjoint hv hi hij hj hα hβ sα sβ
  intro a b
  fin_cases a <;> fin_cases b <;> exact hP.expand hn hv (by omega) (by omega)

/-! ### The upper fan -/

theorem Bistar.reverse (hv : Bistar n ε v) : Bistar n ε fun i => v (n - i) := by
  intro i j k l h1 h2 h3 h4 h5
  have := hv (n - l) (n - k) (n - j) (n - i) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have e : vol (v (n - i)) (v (n - j)) (v (n - k)) (v (n - l)) =
      vol (v (n - l)) (v (n - k)) (v (n - j)) (v (n - i)) := by
    simp only [vol, det3, PiLp.sub_apply]; ring
  rwa [e]

theorem Opp.symm {A B X Y : ℂ} (h : Opp A B X Y) : Opp A B Y X := by
  unfold Opp at *; rwa [mul_comm]

/-- The upper fan is the lower fan for the reversed order of the vertices. -/
theorem IsUpperFan.reverse (hQ : IsUpperFan n v Q) :
    IsLowerFan n (fun i => v (n - i)) fun i => Q (n - i) := by
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = i + 1 + t := ⟨n - (i + 1), by omega⟩
    obtain ⟨a1, a2, a3⟩ := hQ.congr t (by omega)
    simp only [show i + 1 + t - 0 = i + 1 + t by omega, show i + 1 + t - i = t + 1 by omega,
      show i + 1 + t - (i + 1) = t by omega]
    exact ⟨a2, a1, by rw [dist_comm, a3, dist_comm]⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = i + 2 + t := ⟨n - (i + 2), by omega⟩
    simp only [show i + 2 + t - 0 = i + 2 + t by omega, show i + 2 + t - i = t + 2 by omega,
      show i + 2 + t - (i + 1) = t + 1 by omega, show i + 2 + t - (i + 2) = t by omega]
    exact (hQ.turn t (by omega)).symm

theorem IsUpperFan.disjoint (hn : 3 ≤ n) (hv : Bistar n ε v) (hQ : IsUpperFan n v Q)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < n) :
    Disjoint (interior (tri (Q n) (Q i) (Q (i + 1)))) (interior (tri (Q n) (Q j) (Q (j + 1)))) := by
  have := hQ.reverse.disjoint hn hv.reverse (i := n - 1 - j) (j := n - 1 - i) (by omega) (by omega)
    (by omega)
  simp only [Nat.sub_zero, show n - (n - 1 - j) = j + 1 by omega,
    show n - (n - 1 - i) = i + 1 by omega, show n - (n - 1 - j + 1) = j by omega,
    show n - (n - 1 - i + 1) = i by omega] at this
  rw [tri_swap (Q n) (Q i), tri_swap (Q n) (Q j)]
  exact this.symm

theorem IsUpperFan.cr_ne (hn : 3 ≤ n) (hQ : IsUpperFan n v Q) {i : ℕ} (h : i + 1 < n) :
    cr (Q i - Q n) (Q (i + 1) - Q n) ≠ 0 := by
  have := hQ.reverse.cr_ne hn (i := n - 1 - i) (by omega) (by omega)
  simp only [Nat.sub_zero, show n - (n - 1 - i) = i + 1 by omega,
    show n - (n - 1 - i + 1) = i by omega] at this
  exact fun h0 => this (by simp only [cr] at h0 ⊢; linarith)

/-! ### Two fans on different sides of a common edge -/

/-- All points of the layout `R` lie on one closed side of the line through `A` and `B`. -/
def OneSide (n : ℕ) (R : ℕ → ℂ) (A B : ℂ) : Prop :=
  ∃ μ : ℝ, μ ≠ 0 ∧ ∀ i ≤ n, 0 ≤ μ * cr (B - A) (R i - A)

/-- An edge on the boundary of the convex hull has the whole layout on one side. -/
theorem IsHullEdge.oneSide {R : ℕ → ℂ} (h : IsHullEdge n R k) (hk : k ≤ n)
    (hi : (interior (convexHull ℝ (R '' Iic n))).Nonempty) (hne : R k ≠ R (nx n k)) :
    OneSide n R (R k) (R (nx n k)) := by
  set A := R k
  set B := R (nx n k)
  have hM : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B ∈ segment ℝ A B :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hM' := (h hM).2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hM'
  have hle : ∀ q ∈ convexHull ℝ (R '' Iic n), f q ≤ f ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) := by
    have h1 : closure (interior (convexHull ℝ (R '' Iic n))) ⊆
        {q | f q ≤ f ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)} :=
      closure_minimal (fun q hq => (hf q hq).le) (isClosed_le f.continuous continuous_const)
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hi] at h1
    exact fun q hq => h1 (subset_closure hq)
  have mem {i : ℕ} (hi : i ≤ n) : R i ∈ convexHull ℝ (R '' Iic n) :=
    subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have fM : f ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = 1 / 2 * f A + 1 / 2 * f B := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have fA := hle A (mem hk)
  have fB := hle B (mem (nx_le k))
  rw [fM] at fA fB
  have coord (z : ℂ) : f z = z.re * f 1 + z.im * f Complex.I := by
    have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im z).symm
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have f0 : (B - A).re * f 1 + (B - A).im * f Complex.I = 0 := by
    rw [← coord, map_sub]; linarith
  have l : 0 < (B - A).re ^ 2 + (B - A).im ^ 2 := by
    have := Complex.normSq_pos.2 (sub_ne_zero.2 hne.symm)
    rw [Complex.normSq_apply] at this; linarith
  have key (z : ℂ) : ((B - A).re ^ 2 + (B - A).im ^ 2) * f z =
      ((B - A).re * f Complex.I - (B - A).im * f 1) * cr (B - A) z := by
    rw [coord z]; simp only [cr]
    linear_combination (z.re * (B - A).re + z.im * (B - A).im) * f0
  refine ⟨-((B - A).re * f Complex.I - (B - A).im * f 1), fun h0 => ?_, fun i hi' => ?_⟩
  · obtain ⟨q, hq⟩ := hi
    have z (x : ℂ) : f x = 0 := by
      have := key x
      rw [neg_eq_zero.1 h0, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left l.ne'
    have := hf q hq
    rw [z, z] at this; exact this.false
  · have h1 := hle _ (mem hi')
    have h2 : f (R i - A) ≤ 0 := by rw [map_sub]; rw [fM] at h1; linarith
    have := key (R i - A)
    have := mul_nonpos_of_nonneg_of_nonpos l.le h2
    linarith

theorem OneSide.motion {R : ℕ → ℂ} {A B : ℂ} (h : OneSide n R A B) {φ : ℂ → ℂ}
    (hφ : IsMotion φ) : OneSide n (φ ∘ R) (φ A) (φ B) := by
  obtain ⟨μ, h0, h1⟩ := h
  obtain ⟨s, hs, hc⟩ := hφ.cr_eq
  have s0 : s ≠ 0 := fun h0 => by rw [h0] at hs; norm_num at hs
  refine ⟨μ * s, mul_ne_zero h0 s0, fun i hi => ?_⟩
  change 0 ≤ μ * s * cr (φ B - φ A) (φ (R i) - φ A)
  rw [hc]
  calc 0 ≤ μ * cr (B - A) (R i - A) := h1 i hi
    _ = μ * (s * s) * cr (B - A) (R i - A) := by rw [hs, mul_one]
    _ = _ := by ring

/-- An inner point of a triangle on one side of a line is not on the line. -/
theorem side_pos {μ : ℝ} (hμ : μ ≠ 0) {A B X Y Z p : ℂ} (hAB : A ≠ B)
    (hD : cr (Y - X) (Z - X) ≠ 0) (hX : 0 ≤ μ * cr (B - A) (X - A))
    (hY : 0 ≤ μ * cr (B - A) (Y - A)) (hZ : 0 ≤ μ * cr (B - A) (Z - A))
    (hp : p ∈ interior (tri X Y Z)) : 0 < μ * cr (B - A) (p - A) := by
  obtain ⟨α, hα, sα, e⟩ := exists_bary_of_mem_interior hD hp
  have val : μ * cr (B - A) (p - A) = α 0 * (μ * cr (B - A) (X - A)) +
      α 1 * (μ * cr (B - A) (Y - A)) + α 2 * (μ * cr (B - A) (Z - A)) := by
    have a0 : α 0 = 1 - α 1 - α 2 := by linarith
    rw [e]; simp [bary, cr, a0]; ring
  have h0 := mul_nonneg (hα 0).le hX
  have h1 := mul_nonneg (hα 1).le hY
  have h2 := mul_nonneg (hα 2).le hZ
  rw [val]
  refine lt_of_le_of_ne (by positivity) fun h3 => hD ?_
  have z {a b : ℝ} (ha : 0 < a) (h : a * (μ * b) = 0) : b = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha.ne')).resolve_left hμ
  have x0 : cr (B - A) (X - A) = 0 := z (hα 0) (by linarith)
  have y0 : cr (B - A) (Y - A) = 0 := z (hα 1) (by linarith)
  have z0 : cr (B - A) (Z - A) = 0 := z (hα 2) (by linarith)
  have l : 0 < (B - A).re ^ 2 + (B - A).im ^ 2 := by
    have := Complex.normSq_pos.2 (sub_ne_zero.2 hAB.symm)
    rw [Complex.normSq_apply] at this; linarith
  refine (mul_eq_zero.1 (?_ : ((B - A).re ^ 2 + (B - A).im ^ 2) * _ = 0)).resolve_left l.ne'
  have y1 : cr (B - A) (Y - X) = 0 := by
    simp only [cr, Complex.sub_re, Complex.sub_im] at x0 y0 ⊢; linarith
  have z1 : cr (B - A) (Z - X) = 0 := by
    simp only [cr, Complex.sub_re, Complex.sub_im] at x0 z0 ⊢; linarith
  simp only [cr] at y1 z1 ⊢
  linear_combination ((B - A).re * (Y - X).re + (B - A).im * (Y - X).im) * z1 -
    ((B - A).re * (Z - X).re + (B - A).im * (Z - X).im) * y1

theorem lowerThird_le (hn : 3 ≤ n) : lowerThird n k ≤ n := by unfold lowerThird; split_ifs <;> omega

theorem upperThird_le (hn : 3 ≤ n) : upperThird n k ≤ n := by unfold upperThird; split_ifs <;> omega

theorem lowerThird_end (hk : k ≤ n) : k = 0 ∨ nx n k = 0 ∨ lowerThird n k = 0 := by
  rcases hk.eq_or_lt with rfl | h
  · exact Or.inr (Or.inl nx_self)
  · unfold lowerThird; split_ifs <;> omega

theorem upperThird_end (hk : k ≤ n) : k = n ∨ nx n k = n ∨ upperThird n k = n := by
  rcases hk.eq_or_lt with rfl | h
  · exact Or.inl rfl
  · rw [nx_of_lt h]; unfold upperThird; split_ifs <;> omega

/-- The result for layouts that lie on one side of the common edge. -/
theorem IsZipper.noOverlap_of_oneSide (hn : 3 ≤ n) (hv : Bistar n ε v)
    (h : IsZipper n v k P Q) (hP : OneSide n P (P k) (P (nx n k)))
    (hQ : OneSide n Q (Q k) (Q (nx n k))) : NoOverlap n P Q := by
  refine ⟨fun i j h1 h2 h3 h4 hij => ?_, fun i j h1 h2 hij => ?_, fun i j h1 h2 h3 => ?_⟩
  · rcases lt_or_gt_of_ne hij with h5 | h5
    · exact h.lower.disjoint hn hv h1 h5 h4
    · exact (h.lower.disjoint hn hv h3 h5 h2).symm
  · rcases lt_or_gt_of_ne hij with h5 | h5
    · exact h.upper.disjoint hn hv h5 h2
    · exact (h.upper.disjoint hn hv h5 h1).symm
  · obtain ⟨μ, μ0, hμ⟩ := hP
    obtain ⟨ν, ν0, hν⟩ := hQ
    rw [← h.glue, ← h.glue'] at hν
    have hinge := h.hinge
    have hAB : P k ≠ P (nx n k) := fun h0 => by
      unfold Opp at hinge; rw [h0, sub_self] at hinge; simp [cr] at hinge
    rw [Set.disjoint_left]
    intro p hp hp'
    have a1 := side_pos μ0 hAB (h.lower.cr_ne hn h1 h2) (hμ 0 (by omega)) (hμ i (by omega))
      (hμ (i + 1) (by omega)) hp
    have a2 := side_pos ν0 hAB (h.upper.cr_ne hn h3) (hν n le_rfl) (hν j (by omega))
      (hν (j + 1) (by omega)) hp'
    have b1 := hμ _ (lowerThird_le (k := k) hn)
    have b2 := hν _ (upperThird_le (k := k) hn)
    unfold Opp at hinge
    -- the two sides are different
    have c1 : 0 < μ * ν := by
      have := mul_pos a1 a2
      have sq := mul_self_pos.2 (right_ne_zero_of_mul a1.ne')
      refine (mul_pos_iff_of_pos_right sq).1 (lt_of_lt_of_eq this (by ring))
    have c2 := mul_nonneg b1 b2
    have c3 := mul_neg_of_pos_of_neg c1 hinge
    linarith

/-- The fans have inner points. -/
theorem hull_interior {R : ℕ → ℂ} {a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (h : cr (R b - R a) (R c - R a) ≠ 0) : (interior (convexHull ℝ (R '' Iic n))).Nonempty := by
  refine ⟨_, interior_mono (convexHull_mono ?_)
    (mem_interior_tri h (x := 1 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) rfl)⟩
  rintro _ (rfl | rfl | rfl)
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩]

/-- **Common convex-hull bridge separation.** If the uncut edge is on the boundary of the convex
hull of both fans, no two triangles of the layout overlap. -/
theorem IsZipper.noOverlap (hn : 3 ≤ n) (hv : Bistar n ε v) (hk : k ≤ n)
    (h : IsZipper n v k P Q) (hP : IsHullEdge n P k) (hQ : IsHullEdge n Q k) :
    NoOverlap n P Q := by
  have hinge := h.hinge
  have hAB : P k ≠ P (nx n k) := fun h0 => by
    unfold Opp at hinge; rw [h0, sub_self] at hinge; simp [cr] at hinge
  exact h.noOverlap_of_oneSide hn hv
    (hP.oneSide hk (hull_interior (by omega) (by omega) (by omega)
      (h.lower.cr_ne hn (i := 1) le_rfl (by omega))) hAB)
    (hQ.oneSide hk (hull_interior (by omega) (by omega) (by omega)
      (h.upper.cr_ne hn (i := 0) (by omega))) (by rwa [← h.glue, ← h.glue']))

/-! ### The hinged layout exists -/

theorem Bistar.exists_vol (hn : 3 ≤ n) (hv : Bistar n ε v) {a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hc : c ≤ n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h0 : a = 0 ∨ a = n ∨ b = 0 ∨ b = n ∨ c = 0 ∨ c = n) :
    ∃ d, vol (v a) (v b) (v c) d ≠ 0 := by
  have sorted {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ n) (h0 : i = 0 ∨ k = n) :
      ∃ d, vol (v i) (v j) (v k) d ≠ 0 := by
    have nz {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d ≤ n)
        (h5 : a = 0 ∨ d = n) : vol (v a) (v b) (v c) (v d) ≠ 0 := fun h0 => by
      have := hv a b c d h1 h2 h3 h4 h5; rw [h0, mul_zero] at this; exact this.false
    by_cases h1 : 0 < i
    · exact ⟨v 0, by rw [vol_front]; exact neg_ne_zero.2 (nz h1 hij hjk hk (Or.inl rfl))⟩
    by_cases h2 : 1 < j
    · exact ⟨v 1, by rw [vol_second]; exact nz (by omega) h2 hjk hk (by omega)⟩
    by_cases h3 : 2 < k
    · exact ⟨v 2, by rw [vol_third]; exact neg_ne_zero.2 (nz hij (by omega) h3 hk (by omega))⟩
    · exact ⟨v 3, nz hij hjk (by omega) hn (by omega)⟩
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3 <;> try omega
  · exact sorted h1 h2 hc (by omega)
  · obtain ⟨d, h⟩ := sorted h3 h2 hb (by omega)
    exact ⟨d, by rw [vol_swap]; exact neg_ne_zero.2 h⟩
  · obtain ⟨d, h⟩ := sorted h3 h1 hb (by omega)
    exact ⟨d, by rwa [← vol_rot]⟩
  · obtain ⟨d, h⟩ := sorted h1 h3 hc (by omega)
    exact ⟨d, by rw [← vol_rot, vol_outer]; exact neg_ne_zero.2 h⟩
  · obtain ⟨d, h⟩ := sorted h2 h3 ha (by omega)
    exact ⟨d, by rwa [← vol_rot, ← vol_rot]⟩
  · obtain ⟨d, h⟩ := sorted h2 h1 ha (by omega)
    exact ⟨d, by rw [vol_outer]; exact neg_ne_zero.2 h⟩

/-- The triangle of the lower fan at a cycle edge. -/
theorem IsLowerFan.third (hn : 3 ≤ n) (hP : IsLowerFan n v P) (hk : k ≤ n) :
    dist (P k) (P (nx n k)) = dist (v k) (v (nx n k)) ∧
    dist (P k) (P (lowerThird n k)) = dist (v k) (v (lowerThird n k)) ∧
    dist (P (nx n k)) (P (lowerThird n k)) = dist (v (nx n k)) (v (lowerThird n k)) ∧
    k ≠ nx n k ∧ nx n k ≠ lowerThird n k ∧ k ≠ lowerThird n k := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · obtain ⟨a1, a2, a3⟩ := hP.congr 1 le_rfl (by omega)
    rw [nx_of_lt (by omega), show lowerThird n 0 = 2 from rfl]
    exact ⟨a1, a2, a3, by omega, by omega, by omega⟩
  rcases hk.eq_or_lt with rfl | h1
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨a1, a2, a3⟩ := hP.congr m (by omega) (by omega)
    rw [nx_self, show lowerThird (m + 1) (m + 1) = m by simp [lowerThird]]
    exact ⟨by rw [dist_comm, a2, dist_comm], by rw [dist_comm, a3, dist_comm], a1, by omega,
      by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := hP.congr k h0 h1
    rw [nx_of_lt h1, show lowerThird n k = 0 by simp [lowerThird, h0.ne', h1.ne]]
    exact ⟨a3, by rw [dist_comm, a1, dist_comm], by rw [dist_comm, a2, dist_comm], by omega,
      by omega, by omega⟩

/-- The triangle of the upper fan at a cycle edge. -/
theorem IsUpperFan.third (hn : 3 ≤ n) (hQ : IsUpperFan n v Q) (hk : k ≤ n) :
    dist (Q k) (Q (nx n k)) = dist (v k) (v (nx n k)) ∧
    dist (Q k) (Q (upperThird n k)) = dist (v k) (v (upperThird n k)) ∧
    dist (Q (nx n k)) (Q (upperThird n k)) = dist (v (nx n k)) (v (upperThird n k)) ∧
    k ≠ nx n k ∧ nx n k ≠ upperThird n k ∧ k ≠ upperThird n k := by
  rcases hk.eq_or_lt with rfl | h1
  · obtain ⟨a1, a2, a3⟩ := hQ.congr 0 (by omega)
    rw [nx_self, show upperThird k k = 1 by simp [upperThird]]
    exact ⟨a1, a2, a3, by omega, by omega, by omega⟩
  rcases (show k + 1 ≤ n from h1).eq_or_lt with rfl | h2
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨a1, a2, a3⟩ := hQ.congr m (by omega)
    rw [nx_of_lt h1, show upperThird (m + 1 + 1) (m + 1) = m by simp [upperThird]]
    exact ⟨by rw [dist_comm, a2, dist_comm], by rw [dist_comm, a3, dist_comm], a1, by omega,
      by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := hQ.congr k h2
    rw [nx_of_lt h1, show upperThird n k = n by simp [upperThird, h1.ne, h2.ne]]
    exact ⟨a3, by rw [dist_comm, a1, dist_comm], by rw [dist_comm, a2, dist_comm], by omega,
      by omega, by omega⟩

theorem IsUpperFan.motion (hQ : IsUpperFan n v Q) {φ : ℂ → ℂ} (hφ : IsMotion φ) :
    IsUpperFan n v (φ ∘ Q) :=
  ⟨fun i h => by simpa only [Function.comp, hφ.dist_eq] using hQ.congr i h,
    fun i h => hφ.opp (hQ.turn i h)⟩

/-- **The two fans can be hinged at every cycle edge.** -/
theorem exists_hinge (hn : 3 ≤ n) (hv : Bistar n ε v) (hk : k ≤ n) (hP : IsLowerFan n v P)
    (hQ : IsUpperFan n v Q) : ∃ φ, IsMotion φ ∧ IsZipper n v k P (φ ∘ Q) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hP.third hn hk
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hQ.third hn hk
  obtain ⟨d, hd⟩ := hv.exists_vol hn hk (nx_le k) (lowerThird_le hn) a4 a5 a6
    (by have := lowerThird_end hk; omega)
  obtain ⟨d', hd'⟩ := hv.exists_vol hn hk (nx_le k) (upperThird_le hn) b4 b5 b6
    (by have := upperThird_end hk; omega)
  have nP := cr_ne_zero a1 a2 a3 hd
  have nQ := cr_ne_zero b1 b2 b3 hd'
  have ne : v k ≠ v (nx n k) := fun h0 => hd' (by rw [h0]; simp [vol, det3])
  have flat (r : ℝ) : v (upperThird n k) - v k ≠ r • (v (nx n k) - v k) := fun h0 => hd' (by
    unfold vol; rw [h0]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring)
  -- the position of the third vertex on the other side of the edge
  obtain ⟨K, k1, k2, k3⟩ : ∃ K, dist (P k) K = dist (v k) (v (upperThird n k)) ∧
      dist (P (nx n k)) K = dist (v (nx n k)) (v (upperThird n k)) ∧
      Opp (P k) (P (nx n k)) (P (lowerThird n k)) K := by
    rcases lt_or_gt_of_ne nP with h | h
    · obtain ⟨K, hK⟩ := exists_cong (A := v (nx n k)) (K := v (upperThird n k)) (B := v k)
        (A' := P (nx n k)) (B' := P k)
        (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, a1, dist_comm])
        (fun r h0 => flat (1 - r) (by
          rw [← sub_eq_zero] at h0 ⊢; rw [← h0]; module)) ne.symm
      refine ⟨K, by rw [dist_comm, dist_eq_norm, hK.kb, ← dist_eq_norm, dist_comm],
        by rw [dist_eq_norm, hK.ak, ← dist_eq_norm], mul_neg_of_neg_of_pos h ?_⟩
      have := hK.ccw
      simp only [cr, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
    · obtain ⟨K, hK⟩ := exists_cong (A := v k) (K := v (upperThird n k)) (B := v (nx n k))
        (A' := P k) (B' := P (nx n k)) (by rw [← dist_eq_norm, ← dist_eq_norm, a1]) flat ne
      refine ⟨K, by rw [dist_eq_norm, hK.ak, ← dist_eq_norm],
        by rw [dist_comm, dist_eq_norm, hK.kb, ← dist_eq_norm, dist_comm],
        mul_neg_of_pos_of_neg h ?_⟩
      have := hK.ccw
      simp only [cr, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
  obtain ⟨φ, hφ, c1, c2, c3⟩ := exists_motion (A := P k) (B := P (nx n k)) (X := K) (A' := Q k)
    (B' := Q (nx n k)) (X' := Q (upperThird n k)) (by rw [b1, a1]) (by rw [b2, k1])
    (by rw [b3, k2]) (right_ne_zero_of_mul k3.ne) nQ
  exact ⟨φ, hφ, hP, hQ.motion hφ, c1.symm, c2.symm, by
    change Opp _ _ _ (φ (Q (upperThird n k))); rw [c3]; exact k3⟩

/-- **Common convex-hull bridge separation, for two given fans.** Let a cycle edge be on the
boundary of the convex hull of the fan `P` and of the fan `Q`. Then `Q` can be moved so that the two
fans are hinged at this edge, and however this is done, no two triangles overlap. -/
theorem bridge_separation (hn : 3 ≤ n) (hv : Bistar n ε v) (hk : k ≤ n)
    (hP : IsLowerFan n v P) (hQ : IsUpperFan n v Q) (eP : IsHullEdge n P k)
    (eQ : IsHullEdge n Q k) : (∃ φ, IsMotion φ ∧ IsZipper n v k P (φ ∘ Q)) ∧
      ∀ φ, IsMotion φ → IsZipper n v k P (φ ∘ Q) → NoOverlap n P (φ ∘ Q) := by
  refine ⟨exists_hinge hn hv hk hP hQ, fun φ hφ h => ?_⟩
  have hinge := h.hinge
  have hAB : P k ≠ P (nx n k) := fun h0 => by
    unfold Opp at hinge; rw [h0, sub_self] at hinge; simp [cr] at hinge
  have hQ' : Q k ≠ Q (nx n k) := fun h0 => hAB (by
    rw [h.glue, h.glue']; exact congrArg φ h0)
  exact h.noOverlap_of_oneSide hn hv
    (eP.oneSide hk (hull_interior (by omega) (by omega) (by omega)
      (hP.cr_ne hn (i := 1) le_rfl (by omega))) hAB)
    ((eQ.oneSide hk (hull_interior (by omega) (by omega) (by omega)
      (hQ.cr_ne hn (i := 0) (by omega))) hQ').motion hφ)

/-- **The two fans exist.** -/
theorem exists_lowerFan (hn : 3 ≤ n) (hv : Bistar n ε v) : ∃ P, IsLowerFan n v P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key {v' : ℕ → E3} (hv' : Bistar (m + 1) (-1) v')
      (dv : ∀ i j, dist (v' i) (v' j) = dist (v i) (v j)) : ∃ P, IsLowerFan (m + 1) v P := by
    have hT := triang_fanList (m - 1)
    rw [show m - 1 + 1 = m by omega] at hT
    obtain ⟨W, X, h⟩ := exists_starUnfolding (by omega) hv'.cone hT
    rw [isStarUnfolding_translate] at h
    let P : ℕ → ℂ := fun i => if i ≤ m then W i else X m
    have e {i : ℕ} (hi : i ≤ m) : P i = W i := ite_eq_left hi
    have e' : P (m + 1) = X m := ite_eq_right (by omega)
    have c (i : ℕ) (h1 : 1 ≤ i) (h2 : i < m + 1) :
        Cong (v' 0) (v' i) (v' (i + 1)) (P 0) (P i) (P (i + 1)) := by
      rcases (show i ≤ m by omega).eq_or_lt with rfl | h3
      · have := h.flap i le_rfl
        rw [nx_self] at this
        rw [e (Nat.zero_le _), e le_rfl, e']; exact this.rotate.rotate
      · rw [e (Nat.zero_le _), e (by omega), e (by omega)]
        exact h.inner 0 i (i + 1) (fan_mem h1 (by omega))
    refine ⟨P, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · have := c i h1 h2
      rw [← dv, ← dv, ← dv]; simp only [dist_eq_norm]
      exact ⟨this.ak, this.ab, this.kb⟩
    · have a1 := (c i h1 (by omega)).ccw
      have a2 := (c (i + 1) (by omega) h2).ccw
      refine mul_neg_of_neg_of_pos ?_ a2
      simp only [cr] at a1 ⊢; linarith
  have h0 := hv 0 1 2 3 (by omega) (by omega) (by omega) hn (Or.inl rfl)
  rcases lt_or_ge ε 0 with h | h
  · refine key (v' := v) (fun i j k l h1 h2 h3 h4 h5 => ?_) fun _ _ => rfl
    have := neg_of_mul_pos_right (hv i j k l h1 h2 h3 h4 h5) h.le
    linarith
  · refine key (v' := fun i => -v i) (fun i j k l h1 h2 h3 h4 h5 => ?_) fun i j => dist_neg_neg _ _
    have := pos_of_mul_pos_right (hv i j k l h1 h2 h3 h4 h5) h
    have e : vol (-v i) (-v j) (-v k) (-v l) = -vol (v i) (v j) (v k) (v l) := by
      simp only [vol, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    change 0 < -1 * vol (-v i) (-v j) (-v k) (-v l)
    rw [e]; linarith

theorem exists_upperFan (hn : 3 ≤ n) (hv : Bistar n ε v) : ∃ Q, IsUpperFan n v Q := by
  obtain ⟨R, hR⟩ := exists_lowerFan hn hv.reverse
  refine ⟨fun i => R (n - i), fun i h => ?_, fun i h => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = i + 1 + t := ⟨n - (i + 1), by omega⟩
    obtain ⟨a1, a2, a3⟩ := hR.congr t (by omega) (by omega)
    simp only [show i + 1 + t - 0 = i + 1 + t by omega, show i + 1 + t - t = i + 1 by omega,
      show i + 1 + t - (t + 1) = i by omega] at a1 a2 a3
    simp only [show i + 1 + t - (i + 1 + t) = 0 by omega, show i + 1 + t - i = t + 1 by omega,
      show i + 1 + t - (i + 1) = t by omega]
    exact ⟨a2, a1, by rw [dist_comm, a3, dist_comm]⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = i + 2 + t := ⟨n - (i + 2), by omega⟩
    simp only [show i + 2 + t - (i + 2 + t) = 0 by omega, show i + 2 + t - i = t + 2 by omega,
      show i + 2 + t - (i + 1) = t + 1 by omega, show i + 2 + t - (i + 2) = t by omega]
    exact (hR.turn t (by omega) (by omega)).symm

end CyclicUnfolding
