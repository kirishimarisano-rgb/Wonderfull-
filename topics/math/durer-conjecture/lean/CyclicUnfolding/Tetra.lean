module

public import CyclicUnfolding.Bridge

/-!
# The Bistar-Bridge conjecture for tetrahedra

Cut a tetrahedron `v 0, v 1, v 2, v 3` along the cycle `v 0, v 1, v 2, v 3, v 0`, except for one
edge. `tetrahedron_zipper` shows that the edge can be chosen such that the unfolding is a simple
polygon. The labelling of the vertices is arbitrary, so this holds for each of the three Hamiltonian
cycles of the tetrahedron.

Each half of the surface unfolds to a quadrilateral with the vertices `0, 1, 2, 3` in this order.
Write `[i j k]` for the signed area of a triangle. The lower half is cut by the diagonal `0 2`, and
`[1 2 3] + [0 1 3]` is the area of the quadrilateral. So one of the two is positive, which puts the
edges `1 2` and `2 3`, or the edges `3 0` and `0 1`, on the boundary of the convex hull. The upper
half is cut by the diagonal `1 3`, and in the same way this gives `0 1` and `1 2`, or `2 3` and
`3 0`. In all four cases there is a common edge.
-/

@[expose] public section

open Set

namespace CyclicUnfolding

variable {ε : ℝ} {v : ℕ → E3} {P Q P' Q' : ℕ → ℂ} {k : ℕ}

/-- The two vertices of the quadrilateral `R` that are not on the edge `k` lie strictly on the same
side of this edge. -/
def Free (R : ℕ → ℂ) (k : ℕ) : Prop :=
  0 < cr (R (nx 3 k) - R k) (R (nx 3 (k + 1)) - R k) *
    cr (R (nx 3 k) - R k) (R (nx 3 (k + 2)) - R k)

/-- The four unfolded triangles form a simple polygon: the triangles of each half meet exactly in
their common edge, and the convex hulls of the two halves meet exactly in the uncut edge `k`. -/
structure IsSimpleTetraNet (k : ℕ) (P Q : ℕ → ℂ) : Prop where
  lower : tri (P 0) (P 1) (P 2) ∩ tri (P 0) (P 2) (P 3) = segment ℝ (P 0) (P 2)
  upper : tri (Q 3) (Q 0) (Q 1) ∩ tri (Q 3) (Q 1) (Q 2) = segment ℝ (Q 3) (Q 1)
  hinge : convexHull ℝ {P 0, P 1, P 2, P 3} ∩ convexHull ℝ {Q 0, Q 1, Q 2, Q 3} =
    segment ℝ (P k) (P (nx 3 k))

/-! ### A common free edge -/

/-- The signed area of a triangle does not depend on the vertex that is used as the origin, and the
two ways of cutting a quadrilateral into two triangles give the same total area. -/
theorem cr_quad (a b c d : ℂ) : cr (b - a) (c - a) + cr (c - a) (d - a) =
    cr (c - b) (d - b) + cr (b - a) (d - a) := by
  simp only [cr, Complex.sub_re, Complex.sub_im]; ring

/-- Two triangles on different sides of a common edge have the same orientation in the
quadrilateral. Then two of its edges with a common vertex are free. -/
theorem free_aux {a b c d : ℂ} (h : 0 < cr (b - a) (c - a) * cr (c - a) (d - a)) :
    (0 < cr (b - a) (c - a) * cr (c - b) (d - b) ∧ 0 < cr (c - a) (d - a) * cr (c - b) (d - b)) ∨
      0 < cr (b - a) (c - a) * cr (b - a) (d - a) ∧
        0 < cr (c - a) (d - a) * cr (b - a) (d - a) := by
  have q := cr_quad a b c d
  set x := cr (b - a) (c - a)
  set y := cr (c - a) (d - a)
  set z := cr (c - b) (d - b)
  set w := cr (b - a) (d - a)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases lt_or_ge 0 z with hz | hz
    · exact Or.inl ⟨mul_pos hx hz, mul_pos hy hz⟩
    · have hw : 0 < w := by linarith
      exact Or.inr ⟨mul_pos hx hw, mul_pos hy hw⟩
  · rcases lt_or_ge z 0 with hz | hz
    · exact Or.inl ⟨mul_pos_of_neg_of_neg hx hz, mul_pos_of_neg_of_neg hy hz⟩
    · have hw : w < 0 := by linarith
      exact Or.inr ⟨mul_pos_of_neg_of_neg hx hw, mul_pos_of_neg_of_neg hy hw⟩

theorem IsLowerFan.free (hP : IsLowerFan 3 v P) :
    (Free P 1 ∧ Free P 2) ∨ (Free P 3 ∧ Free P 0) := by
  have h := hP.turn 1 le_rfl (by norm_num)
  simp only [Opp, Nat.reduceAdd] at h
  have h' : 0 < cr (P 1 - P 0) (P 2 - P 0) * cr (P 2 - P 0) (P 3 - P 0) := by
    simp only [cr] at h ⊢; linarith
  simp only [Free, nx, Nat.reduceAdd, Nat.reduceMod]
  refine (free_aux h').imp (fun ⟨x, y⟩ => ⟨lt_of_lt_of_eq x ?_, lt_of_lt_of_eq y ?_⟩)
    fun ⟨x, y⟩ => ⟨lt_of_lt_of_eq y ?_, lt_of_lt_of_eq x ?_⟩ <;>
  simp only [cr, Complex.sub_re, Complex.sub_im] <;> ring

theorem IsUpperFan.free (hQ : IsUpperFan 3 v Q) :
    (Free Q 0 ∧ Free Q 1) ∨ (Free Q 2 ∧ Free Q 3) := by
  have h := hQ.turn 0 (by norm_num)
  simp only [Opp, Nat.reduceAdd] at h
  have h' : 0 < cr (Q 0 - Q 3) (Q 1 - Q 3) * cr (Q 1 - Q 3) (Q 2 - Q 3) := by
    simp only [cr] at h ⊢; linarith
  simp only [Free, nx, Nat.reduceAdd, Nat.reduceMod]
  refine (free_aux h').imp (fun ⟨x, y⟩ => ⟨lt_of_lt_of_eq x ?_, lt_of_lt_of_eq y ?_⟩)
    fun ⟨x, y⟩ => ⟨lt_of_lt_of_eq y ?_, lt_of_lt_of_eq x ?_⟩ <;>
  simp only [cr, Complex.sub_re, Complex.sub_im] <;> ring

/-- **The two halves of a tetrahedron have a common free edge.** -/
theorem exists_free (hP : IsLowerFan 3 v P) (hQ : IsUpperFan 3 v Q) :
    ∃ k ≤ 3, Free P k ∧ Free Q k := by
  rcases hP.free with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hQ.free with ⟨c, d⟩ | ⟨c, d⟩
  exacts [⟨1, by norm_num, a, d⟩, ⟨2, by norm_num, b, c⟩, ⟨0, by norm_num, b, c⟩,
    ⟨3, by norm_num, a, d⟩]

/-! ### The choice of the edge does not depend on the layout -/

theorem IsMotion.free {R : ℕ → ℂ} {e : ℂ → ℂ} (he : IsMotion e) (h : Free R k) :
    Free (e ∘ R) k := by
  obtain ⟨s, hs, hc⟩ := he.cr_eq
  simp only [Free, Function.comp_apply, hc] at h ⊢
  rw [mul_mul_mul_comm, hs, one_mul]
  exact h

theorem Free.congr {R R' : ℕ → ℂ} (h : Free R k) (hk : k ≤ 3) (e : ∀ i ≤ 3, R i = R' i) :
    Free R' k := by
  unfold Free at *
  rwa [← e k hk, ← e _ (nx_le k), ← e _ (nx_le (k + 1)), ← e _ (nx_le (k + 2))]

theorem IsLowerFan.free_congr (hP : IsLowerFan 3 v P) (hP' : IsLowerFan 3 v P') (hk : k ≤ 3)
    (h : Free P k) : Free P' k := by
  obtain ⟨a1, a2, a3⟩ := hP.congr 1 le_rfl (by norm_num)
  obtain ⟨b1, b2, b3⟩ := hP'.congr 1 le_rfl (by norm_num)
  obtain ⟨-, a4, a5⟩ := hP.congr 2 (by norm_num) (by norm_num)
  obtain ⟨-, b4, b5⟩ := hP'.congr 2 (by norm_num) (by norm_num)
  have t := hP.turn 1 le_rfl (by norm_num)
  have t' := hP'.turn 1 le_rfl (by norm_num)
  simp only [Nat.reduceAdd] at *
  obtain ⟨e, he, e0, e2, e1⟩ := exists_motion (A := P' 0) (B := P' 2) (X := P' 1) (A' := P 0)
    (B' := P 2) (X' := P 1) (by rw [a2, b2]) (by rw [a1, b1])
    (by rw [dist_comm, a3, dist_comm (P' 2), b3]) t'.left_ne t.left_ne
  have e3 := he.step e0 e2 e1 t' t (by rw [a4, b4]) (by rw [a5, b5])
  refine (he.free h).congr hk fun i hi => ?_
  interval_cases i
  exacts [e0, e1, e2, e3]

theorem IsUpperFan.free_congr (hQ : IsUpperFan 3 v Q) (hQ' : IsUpperFan 3 v Q') (hk : k ≤ 3)
    (h : Free Q k) : Free Q' k := by
  obtain ⟨a1, a2, a3⟩ := hQ.congr 0 (by norm_num)
  obtain ⟨b1, b2, b3⟩ := hQ'.congr 0 (by norm_num)
  obtain ⟨-, a4, a5⟩ := hQ.congr 1 (by norm_num)
  obtain ⟨-, b4, b5⟩ := hQ'.congr 1 (by norm_num)
  have t := hQ.turn 0 (by norm_num)
  have t' := hQ'.turn 0 (by norm_num)
  simp only [Nat.reduceAdd] at *
  obtain ⟨e, he, e3, e1, e0⟩ := exists_motion (A := Q' 3) (B := Q' 1) (X := Q' 0) (A' := Q 3)
    (B' := Q 1) (X' := Q 0) (by rw [a2, b2]) (by rw [a1, b1])
    (by rw [dist_comm, a3, dist_comm (Q' 1), b3]) t'.left_ne t.left_ne
  have e2 := he.step e3 e1 e0 t' t (by rw [a4, b4]) (by rw [a5, b5])
  refine (he.free h).congr hk fun i hi => ?_
  interval_cases i
  exacts [e0, e1, e2, e3]

/-! ### A free edge gives a simple net -/

/-- Two sets on different sides of a line that contain only `A` and `B` from this line. -/
theorem hull_inter {S T : Set ℂ} {A B : ℂ} (hS : {A, B} ⊆ S) (hT : {A, B} ⊆ T) (μ : ℝ)
    (h : ∀ z ∈ S, z = A ∨ z = B ∨ 0 < μ * cr (B - A) (z - A))
    (h' : ∀ z ∈ T, z = A ∨ z = B ∨ μ * cr (B - A) (z - A) < 0) :
    convexHull ℝ S ∩ convexHull ℝ T = segment ℝ A B := by
  rw [← convexHull_pair]
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono hS) (convexHull_mono hT))
  rintro p ⟨hp, hp'⟩
  have e (z : ℂ) : μ * (B - A).im * z.re + -(μ * (B - A).re) * z.im =
      μ * (B - A).im * A.re + -(μ * (B - A).re) * A.im - μ * cr (B - A) (z - A) := by
    simp only [cr, Complex.sub_re, Complex.sub_im]; ring
  have c0 : cr (B - A) (A - A) = 0 := by simp [cr]
  have c1 : cr (B - A) (B - A) = 0 := by simp only [cr]; ring
  have f1 := hull_face (a := μ * (B - A).im) (b := -(μ * (B - A).re))
    (m := μ * (B - A).im * A.re + -(μ * (B - A).re) * A.im) (fun z hz => by
      rw [e z]
      rcases h z hz with rfl | rfl | h
      · rw [c0]; linarith
      · rw [c1]; linarith
      · linarith) hp
  have f2 := (hull_face (a := -(μ * (B - A).im)) (b := μ * (B - A).re)
    (m := -(μ * (B - A).im * A.re + -(μ * (B - A).re) * A.im)) (fun z hz => by
      have := e z
      rcases h' z hz with rfl | rfl | h
      · linarith
      · rw [c1] at this; linarith
      · linarith) hp').1
  refine convexHull_mono ?_ (f1.2 (by linarith [f1.1]))
  rintro z ⟨hz, h0⟩
  rw [e z] at h0
  rcases h z hz with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · linarith

/-- Two quadrilaterals on different sides of a common free edge. -/
theorem hinge_aux {A B p q r s : ℂ} (hp : 0 < cr (B - A) (p - A) * cr (B - A) (q - A))
    (hr : 0 < cr (B - A) (r - A) * cr (B - A) (s - A)) (h : Opp A B p r) :
    convexHull ℝ {A, B, p, q} ∩ convexHull ℝ {A, B, r, s} = segment ℝ A B := by
  unfold Opp at h
  refine hull_inter (fun z hz => hz.elim Or.inl fun h => Or.inr (Or.inl h))
    (fun z hz => hz.elim Or.inl fun h => Or.inr (Or.inl h)) (cr (B - A) (p - A)) ?_ ?_
  · rintro z (rfl | rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl),
      Or.inr (Or.inr (mul_self_pos.2 (left_ne_zero_of_mul hp.ne'))), Or.inr (Or.inr hp)]
  · rintro z (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inr ?_)
      have h1 := mul_neg_of_neg_of_pos h hr
      have h2 := mul_self_pos.2 (left_ne_zero_of_mul hr.ne')
      by_contra! h3
      have := mul_nonneg h3 h2.le
      linarith

/-- If the uncut edge is free in both halves, the net is a simple polygon. -/
theorem IsZipper.isSimpleTetraNet (h : IsZipper 3 v k P Q) (hk : k ≤ 3) (hP : Free P k)
    (hQ : Free Q k) : IsSimpleTetraNet k P Q := by
  refine ⟨?_, ?_, ?_⟩
  · have t := h.lower.turn 1 le_rfl (by norm_num)
    simp only [Opp, Nat.reduceAdd] at t
    refine hull_inter (by rintro z (rfl | rfl) <;> simp) (by rintro z (rfl | rfl) <;> simp)
      (cr (P 2 - P 0) (P 1 - P 0)) ?_ ?_
    · rintro z (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inr (mul_self_pos.2 (left_ne_zero_of_mul t.ne))),
        Or.inr (Or.inl rfl)]
    · rintro z (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr t)]
  · have t := h.upper.turn 0 (by norm_num)
    simp only [Opp, Nat.reduceAdd] at t
    refine hull_inter (by rintro z (rfl | rfl) <;> simp) (by rintro z (rfl | rfl) <;> simp)
      (cr (Q 1 - Q 3) (Q 0 - Q 3)) ?_ ?_
    · rintro z (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inr (mul_self_pos.2 (left_ne_zero_of_mul t.ne))),
        Or.inr (Or.inl rfl)]
    · rintro z (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr t)]
  · have g := h.glue
    have g' := h.glue'
    have o := h.hinge
    unfold Free at hP hQ
    rw [← g, ← g'] at hQ
    have sets (R : ℕ → ℂ) {a b c d : ℕ} (e : ({0, 1, 2, 3} : Set ℕ) = {a, b, c, d}) :
        ({R 0, R 1, R 2, R 3} : Set ℂ) = {R a, R b, R c, R d} := by
      have := congrArg (R '' ·) e
      simpa only [image_insert_eq, image_singleton] using this
    interval_cases k <;> simp only [nx, lowerThird, upperThird, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, one_ne_zero,
      OfNat.ofNat_ne_zero] at hP hQ g g' o ⊢
    · rw [sets Q (a := 0) (b := 1) (c := 3) (d := 2) (by ext; simp; tauto), ← g, ← g']
      exact hinge_aux hP (by rwa [mul_comm]) o
    · rw [sets P (a := 1) (b := 2) (c := 0) (d := 3) (by ext; simp; tauto),
        sets Q (a := 1) (b := 2) (c := 3) (d := 0) (by ext; simp; tauto), ← g, ← g']
      exact hinge_aux (by rwa [mul_comm]) hQ o
    · rw [sets P (a := 2) (b := 3) (c := 0) (d := 1) (by ext; simp; tauto),
        sets Q (a := 2) (b := 3) (c := 1) (d := 0) (by ext; simp; tauto), ← g, ← g']
      exact hinge_aux hP (by rwa [mul_comm]) o
    · rw [sets P (a := 3) (b := 0) (c := 2) (d := 1) (by ext; simp; tauto),
        sets Q (a := 3) (b := 0) (c := 1) (d := 2) (by ext; simp; tauto), ← g, ← g']
      exact hinge_aux (by rwa [mul_comm]) hQ o

/-! ### The theorem -/

/-- Four affinely independent points are a bistar polyhedron. -/
theorem bistar_of_affineIndependent (hv : AffineIndependent ℝ fun i : Fin 4 => v i) :
    Bistar 3 (vol (v 0) (v 1) (v 2) (v 3)) v := by
  have h0 : vol (v 0) (v 1) (v 2) (v 3) ≠ 0 := by
    intro h
    let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (v (i + 1) - v 0) j
    have hM : M.det = 0 := by
      rw [Matrix.det_fin_three, ← h]
      simp only [M, vol, det3, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd]
      ring
    obtain ⟨c, hc, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM
    have li := ((affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)).1 hv).comp
      (fun i : Fin 3 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin 4 // x ≠ 0}))
      fun i j hij => Fin.succ_injective _ (congrArg Subtype.val hij)
    refine hc (funext (Fintype.linearIndependent_iff.1 li c ?_))
    ext j
    have := congrFun hz j
    simpa [Matrix.vecMul, dotProduct, M, Fin.sum_univ_three] using this
  intro i j k l h1 h2 h3 h4 _
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by omega
  exact mul_self_pos.2 h0

/-- **Every tetrahedron has a simple zipper net along each Hamiltonian cycle.** Cut the surface of
the tetrahedron `v 0, v 1, v 2, v 3` along the cycle `v 0, v 1, v 2, v 3, v 0`, except for the edge
`k`. For a suitable `k` this can be unfolded, and every unfolding is a simple polygon. -/
theorem tetrahedron_zipper (hv : AffineIndependent ℝ fun i : Fin 4 => v i) :
    frontier (convexHull ℝ (v '' Iic 3)) = fans 3 v ∧
      ∃ k ≤ 3, (∃ P Q, IsZipper 3 v k P Q) ∧
        ∀ P Q, IsZipper 3 v k P Q → IsSimpleTetraNet k P Q := by
  have hb := bistar_of_affineIndependent hv
  obtain ⟨P, hP⟩ := exists_lowerFan le_rfl hb
  obtain ⟨Q, hQ⟩ := exists_upperFan le_rfl hb
  obtain ⟨k, hk, fP, fQ⟩ := exists_free hP hQ
  obtain ⟨φ, -, hφ⟩ := exists_hinge le_rfl hb hk hP hQ
  exact ⟨hb.frontier_eq_fans le_rfl, k, hk, ⟨P, _, hφ⟩, fun P' Q' h =>
    h.isSimpleTetraNet hk (hP.free_congr h.lower hk fP) (hQ.free_congr h.upper hk fQ)⟩

end CyclicUnfolding
