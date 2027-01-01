module

public import CyclicUnfolding.Net

/-!
# Unfoldings that may overlap

`IsUnfolding` describes the planar layouts that arise by cutting along the path `v 0, …, v n`,
without asking that the triangles are disjoint. Such a layout is unique up to congruence, so an
overlap in one layout is an overlap in all of them.
-/

@[expose] public section

open scoped ComplexConjugate

namespace CyclicUnfolding

/-! ### Sides of a line -/

/-- Twice the signed area of the triangle `0, a, b`. -/
noncomputable def cr (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- `X` and `Y` lie strictly on opposite sides of the line through `A` and `B`. -/
def Opp (A B X Y : ℂ) : Prop := cr (B - A) (X - A) * cr (B - A) (Y - A) < 0

theorem dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- A point is determined by its distances to `A` and `B` and its side of the line `A B`. -/
theorem eq_of_same_side {A B Y Z : ℂ} (hA : dist A Y = dist A Z) (hB : dist B Y = dist B Z)
    (h : 0 < cr (B - A) (Y - A) * cr (B - A) (Z - A)) : Y = Z := by
  have h1 := congrArg (· ^ 2) hA
  have h2 := congrArg (· ^ 2) hB
  simp only [dist_sq] at h1 h2
  have hl : 0 < (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 := by
    by_contra hc
    have e1 : B.re - A.re = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    have e2 : B.im - A.im = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    simp [cr, e1, e2] at h
  -- the inner products with `B - A` agree
  have hi : (B.re - A.re) * (Y.re - Z.re) + (B.im - A.im) * (Y.im - Z.im) = 0 := by linarith
  have hs : cr (B - A) (Y - A) ^ 2 = cr (B - A) (Z - A) ^ 2 := by
    simp only [cr, Complex.sub_re, Complex.sub_im]
    linear_combination (-((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2)) * (-h1) -
      ((B.re - A.re) * (Y.re + Z.re - 2 * A.re) + (B.im - A.im) * (Y.im + Z.im - 2 * A.im)) * hi
  have hc : cr (B - A) (Y - A) = cr (B - A) (Z - A) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h' | h'
    · exact h'
    · rw [h'] at h; nlinarith [sq_nonneg (cr (B - A) (Z - A))]
  simp only [cr, Complex.sub_re, Complex.sub_im] at hc
  have e1 : ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) * (Y.re - Z.re) = 0 := by
    linear_combination (B.re - A.re) * hi - (B.im - A.im) * hc
  have e2 : ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) * (Y.im - Z.im) = 0 := by
    linear_combination (B.im - A.im) * hi + (B.re - A.re) * hc
  exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hl.ne'))
    (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hl.ne'))

/-! ### Interior points and overlaps -/

theorem mem_interior_tri {O A B p : ℂ} {x y : ℝ} (hD : cr (A - O) (B - O) ≠ 0) (hx : 0 < x)
    (hy : 0 < y) (hxy : x + y < 1) (hp : p = O + x • (A - O) + y • (B - O)) :
    p ∈ interior (tri O A B) := by
  have c1 : Continuous fun q : ℂ => cr (q - O) (B - O) / cr (A - O) (B - O) := by
    unfold cr; fun_prop
  have c2 : Continuous fun q : ℂ => cr (A - O) (q - O) / cr (A - O) (B - O) := by
    unfold cr; fun_prop
  refine mem_interior.2 ⟨{q | 0 < cr (q - O) (B - O) / cr (A - O) (B - O)} ∩
    ({q | 0 < cr (A - O) (q - O) / cr (A - O) (B - O)} ∩
    {q | cr (q - O) (B - O) / cr (A - O) (B - O) + cr (A - O) (q - O) / cr (A - O) (B - O) < 1}),
    ?_, (isOpen_lt continuous_const c1).inter ((isOpen_lt continuous_const c2).inter
      (isOpen_lt (c1.add c2) continuous_const)), ?_⟩
  · rintro q ⟨h1, h2, h3⟩
    refine mem_tri.2 ⟨_, _, le_of_lt h1, le_of_lt h2, le_of_lt h3, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      field_simp
      simp only [cr, Complex.sub_re, Complex.sub_im]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      field_simp
      simp only [cr, Complex.sub_re, Complex.sub_im]; ring
  · have e1 : cr (p - O) (B - O) / cr (A - O) (B - O) = x := by
      rw [div_eq_iff hD, hp]; simp [cr]; ring
    have e2 : cr (A - O) (p - O) / cr (A - O) (B - O) = y := by
      rw [div_eq_iff hD, hp]; simp [cr]; ring
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, e1, e2]
    exact ⟨hx, hy, hxy⟩

/-- Explicit data for a common interior point of two triangles. -/
def OverlapAt (O A B O' A' B' : ℂ) : Prop :=
  ∃ x y z w : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ 0 < z ∧ 0 < w ∧ z + w < 1 ∧
    cr (A - O) (B - O) ≠ 0 ∧ cr (A' - O') (B' - O') ≠ 0 ∧
    O + x • (A - O) + y • (B - O) = O' + z • (A' - O') + w • (B' - O')

theorem OverlapAt.nonempty {O A B O' A' B' : ℂ} (h : OverlapAt O A B O' A' B') :
    (interior (tri O A B) ∩ interior (tri O' A' B')).Nonempty := by
  obtain ⟨x, y, z, w, hx, hy, hxy, hz, hw, hzw, h1, h2, e⟩ := h
  exact ⟨_, mem_interior_tri h1 hx hy hxy rfl, mem_interior_tri h2 hz hw hzw e⟩

/-! ### Motions of the plane -/

/-- Rotations with translations, and the same after a reflection. -/
def IsMotion (e : ℂ → ℂ) : Prop :=
  ∃ c d : ℂ, c.re ^ 2 + c.im ^ 2 = 1 ∧ ((∀ z, e z = c * z + d) ∨ ∀ z, e z = c * conj z + d)

variable {e : ℂ → ℂ}

theorem IsMotion.dist_eq (he : IsMotion e) (z w : ℂ) : dist (e z) (e w) = dist z w := by
  obtain ⟨c, d, hc, h⟩ := he
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]
  rcases h with h | h <;> rw [h, h] <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im] <;>
    linear_combination ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) * hc

theorem IsMotion.cr_eq (he : IsMotion e) : ∃ s : ℝ, s * s = 1 ∧
    ∀ A B X Y, cr (e B - e A) (e Y - e X) = s * cr (B - A) (Y - X) := by
  obtain ⟨c, d, hc, h⟩ := he
  rcases h with h | h
  · refine ⟨1, one_mul 1, fun A B X Y => ?_⟩
    simp only [h, cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    linear_combination ((B.re - A.re) * (Y.im - X.im) - (B.im - A.im) * (Y.re - X.re)) * hc
  · refine ⟨-1, by norm_num, fun A B X Y => ?_⟩
    simp only [h, cr, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (-((B.re - A.re) * (Y.im - X.im) - (B.im - A.im) * (Y.re - X.re))) * hc

theorem IsMotion.opp (he : IsMotion e) {A B X Y : ℂ} (h : Opp A B X Y) :
    Opp (e A) (e B) (e X) (e Y) := by
  obtain ⟨s, hs, hc⟩ := he.cr_eq
  unfold Opp at *
  rw [hc, hc]
  calc _ = s * s * (cr (B - A) (X - A) * cr (B - A) (Y - A)) := by ring
    _ < 0 := by rwa [hs, one_mul]

theorem IsMotion.comb (he : IsMotion e) (O A B : ℂ) (x y : ℝ) :
    e (O + x • (A - O) + y • (B - O)) = e O + x • (e A - e O) + y • (e B - e O) := by
  obtain ⟨c, d, _, h | h⟩ := he <;> simp only [h, Complex.real_smul, map_add, map_mul, map_sub,
    Complex.conj_ofReal] <;> ring

theorem IsMotion.overlapAt (he : IsMotion e) {O A B O' A' B' : ℂ}
    (h : OverlapAt O A B O' A' B') : OverlapAt (e O) (e A) (e B) (e O') (e A') (e B') := by
  obtain ⟨x, y, z, w, hx, hy, hxy, hz, hw, hzw, h1, h2, h3⟩ := h
  obtain ⟨s, hs, hc⟩ := he.cr_eq
  have s0 : s ≠ 0 := fun h0 => by rw [h0] at hs; norm_num at hs
  exact ⟨x, y, z, w, hx, hy, hxy, hz, hw, hzw, by rw [hc]; exact mul_ne_zero s0 h1,
    by rw [hc]; exact mul_ne_zero s0 h2, by rw [← he.comb, ← he.comb, h3]⟩

/-- A triangle can be moved to any congruent triangle. -/
theorem exists_motion {A B X A' B' X' : ℂ} (h1 : dist A' B' = dist A B)
    (h2 : dist A' X' = dist A X) (h3 : dist B' X' = dist B X) (h : cr (B - A) (X - A) ≠ 0)
    (h' : cr (B' - A') (X' - A') ≠ 0) :
    ∃ e, IsMotion e ∧ e A' = A ∧ e B' = B ∧ e X' = X := by
  have ne : B' - A' ≠ 0 := fun h0 => h' (by simp [h0, cr])
  have ne2 : conj (B' - A') ≠ 0 := (map_ne_zero _).2 ne
  have nsq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by rw [Complex.normSq_apply]; ring
  have hl : Complex.normSq (B - A) = Complex.normSq (B' - A') := by
    have := congrArg (· ^ 2) h1
    simp only [dist_sq] at this
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; linarith
  have n0 : Complex.normSq (B' - A') ≠ 0 := by simpa using ne
  -- one of the two motions that move `A'` to `A` and `B'` to `B`
  have key {e : ℂ → ℂ} (he : IsMotion e) (hA : e A' = A) (hB : e B' = B)
      (hs : 0 < cr (B - A) (e X' - A) * cr (B - A) (X - A)) :
      ∃ e, IsMotion e ∧ e A' = A ∧ e B' = B ∧ e X' = X := by
    refine ⟨e, he, hA, hB, eq_of_same_side (A := A) (B := B) ?_ ?_ hs⟩
    · rw [← h2, ← hA, he.dist_eq]
    · rw [← h3, ← hB, he.dist_eq]
  let e₁ : ℂ → ℂ := fun z => (B - A) / (B' - A') * z + (A - (B - A) / (B' - A') * A')
  let e₂ : ℂ → ℂ := fun z =>
    (B - A) / conj (B' - A') * conj z + (A - (B - A) / conj (B' - A') * conj A')
  have m₁ : IsMotion e₁ := ⟨_, _, by rw [nsq, map_div₀, hl, div_self n0], Or.inl fun _ => rfl⟩
  have m₂ : IsMotion e₂ :=
    ⟨_, _, by rw [nsq, map_div₀, Complex.normSq_conj, hl, div_self n0], Or.inr fun _ => rfl⟩
  have a₁ : e₁ A' = A := by simp only [e₁]; ring
  have a₂ : e₂ A' = A := by simp only [e₂]; ring
  have b₁ : e₁ B' = B := by simp only [e₁]; field_simp; ring
  have b₂ : e₂ B' = B := by
    have : e₂ B' = (B - A) / conj (B' - A') * conj (B' - A') + A := by
      simp only [e₂, map_sub]; ring
    rw [this, div_mul_cancel₀ _ ne2]; ring
  have c₁ : cr (B - A) (e₁ X' - A) = cr (B' - A') (X' - A') := by
    have h0 : e₁ X' - A = (B - A) / (B' - A') * (X' - A') := by simp only [e₁]; ring
    have h1 : B - A = (B - A) / (B' - A') * (B' - A') := (div_mul_cancel₀ _ ne).symm
    have hq : ((B - A) / (B' - A')).re ^ 2 + ((B - A) / (B' - A')).im ^ 2 = 1 := by
      rw [nsq, map_div₀, hl, div_self n0]
    rw [h0]; nth_rewrite 1 [h1]
    generalize (B - A) / (B' - A') = q at hq ⊢
    simp only [cr, Complex.mul_re, Complex.mul_im]
    linear_combination ((B' - A').re * (X' - A').im - (B' - A').im * (X' - A').re) * hq
  have c₂ : cr (B - A) (e₂ X' - A) = -cr (B' - A') (X' - A') := by
    have h0 : e₂ X' - A = (B - A) / conj (B' - A') * conj (X' - A') := by
      simp only [e₂, map_sub]; ring
    have h1 : B - A = (B - A) / conj (B' - A') * conj (B' - A') := (div_mul_cancel₀ _ ne2).symm
    have hq : ((B - A) / conj (B' - A')).re ^ 2 + ((B - A) / conj (B' - A')).im ^ 2 = 1 := by
      rw [nsq, map_div₀, Complex.normSq_conj, hl, div_self n0]
    rw [h0]; nth_rewrite 1 [h1]
    generalize (B - A) / conj (B' - A') = q at hq ⊢
    simp only [cr, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (-((B' - A').re * (X' - A').im - (B' - A').im * (X' - A').re)) * hq
  rcases lt_or_gt_of_ne (mul_ne_zero h' h) with hs | hs
  · exact key m₂ a₂ b₂ (by rw [c₂]; linarith)
  · exact key m₁ a₁ b₁ (by rw [c₁]; exact hs)

/-! ### Unfoldings -/

/-- `P` and `Q` are the planar positions of the vertices `v 0, …, v n` in the lower and in the upper
fan, after cutting along the path `v 0, v 1, …, v n` and flattening the surface.

Every triangle is congruent to the corresponding face, the two fans share the edge from vertex `0`
to vertex `n`, and two triangles that are neighbours along an uncut edge lie on opposite sides of
it. Triangles that are not neighbours may overlap. -/
structure IsUnfolding (n : ℕ) (v : ℕ → E3) (P Q : ℕ → ℂ) : Prop where
  glue_zero : P 0 = Q 0
  glue_last : P n = Q n
  lower_congr : ∀ i, 1 ≤ i → i < n →
    dist (P 0) (P i) = dist (v 0) (v i) ∧
    dist (P 0) (P (i + 1)) = dist (v 0) (v (i + 1)) ∧
    dist (P i) (P (i + 1)) = dist (v i) (v (i + 1))
  upper_congr : ∀ i, i + 1 < n →
    dist (Q n) (Q i) = dist (v n) (v i) ∧
    dist (Q n) (Q (i + 1)) = dist (v n) (v (i + 1)) ∧
    dist (Q i) (Q (i + 1)) = dist (v i) (v (i + 1))
  /-- The lower triangles `i` and `i + 1` are on opposite sides of their common edge. -/
  lower_turn : ∀ i, 1 ≤ i → i + 1 < n → Opp (P 0) (P (i + 1)) (P i) (P (i + 2))
  /-- The two fans are on opposite sides of the edge from vertex `0` to vertex `n`. -/
  spine_turn : Opp (P 0) (P n) (P (n - 1)) (Q 1)
  /-- The upper triangles `i` and `i + 1` are on opposite sides of their common edge. -/
  upper_turn : ∀ i, i + 2 < n → Opp (Q n) (Q (i + 1)) (Q i) (Q (i + 2))

theorem Opp.left_ne {A B X Y : ℂ} (h : Opp A B X Y) : cr (B - A) (X - A) ≠ 0 :=
  fun h0 => by unfold Opp at h; rw [h0, zero_mul] at h; exact h.false

/-- If a motion is right for `A, B, X`, it is right for the next vertex `Y`. -/
theorem IsMotion.step (he : IsMotion e) {A B X Y A' B' X' Y' : ℂ} (hA : e A' = A) (hB : e B' = B)
    (hX : e X' = X) (h : Opp A B X Y) (h' : Opp A' B' X' Y') (d1 : dist A' Y' = dist A Y)
    (d2 : dist B' Y' = dist B Y) : e Y' = Y := by
  have h1 := he.opp h'
  rw [hA, hB, hX] at h1
  refine eq_of_same_side (A := A) (B := B) ?_ ?_ ?_
  · rw [← d1, ← hA, he.dist_eq]
  · rw [← d2, ← hB, he.dist_eq]
  · unfold Opp at h h1
    have := mul_pos_of_neg_of_neg h1 h
    have hx := mul_self_pos.2 (Opp.left_ne h)
    refine (mul_pos_iff_of_pos_left hx).1 (lt_of_lt_of_eq this (by ring))

/-- **An unfolding is unique up to congruence.** -/
theorem IsUnfolding.unique {n : ℕ} {v : ℕ → E3} {P Q P' Q' : ℕ → ℂ} (hn : 2 ≤ n)
    (h : IsUnfolding n v P Q) (h' : IsUnfolding n v P' Q') :
    ∃ e, IsMotion e ∧ (∀ i ≤ n, e (P' i) = P i) ∧ ∀ i ≤ n, e (Q' i) = Q i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have s := h.spine_turn
  have s' := h'.spine_turn
  have l (i : ℕ) (h1 : 1 ≤ i) (h2 : i < m + 2) := h.lower_congr i h1 h2
  have l' (i : ℕ) (h1 : 1 ≤ i) (h2 : i < m + 2) := h'.lower_congr i h1 h2
  have u (i : ℕ) (h1 : i + 1 < m + 2) := h.upper_congr i h1
  have u' (i : ℕ) (h1 : i + 1 < m + 2) := h'.upper_congr i h1
  rw [show m + 2 - 1 = m + 1 by omega] at s s'
  obtain ⟨e, he, e0, e1, e2⟩ := exists_motion (A := P 0) (B := P (m + 2)) (X := P (m + 1))
    (A' := P' 0) (B' := P' (m + 2)) (X' := P' (m + 1))
    (by rw [(l (m + 1) (by omega) (by omega)).2.1, (l' (m + 1) (by omega) (by omega)).2.1])
    (by rw [(l (m + 1) (by omega) (by omega)).1, (l' (m + 1) (by omega) (by omega)).1])
    (by rw [dist_comm, (l' (m + 1) (by omega) (by omega)).2.2, dist_comm (P (m + 2)),
      (l (m + 1) (by omega) (by omega)).2.2]) s.left_ne s'.left_ne
  have low (k : ℕ) : k ≤ m → e (P' (m + 1 - k)) = P (m + 1 - k) ∧
      e (P' (m + 1 - k + 1)) = P (m + 1 - k + 1) := by
    induction k with
    | zero => exact fun _ => ⟨e2, e1⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, m + 1 - k = j + 1 := ⟨m - k, by omega⟩
      rw [hj] at i1 i2
      rw [show m + 1 - (k + 1) = j by omega]
      refine ⟨he.step e0 i1 i2 ?_ ?_ ?_ ?_, i1⟩
      · have := h.lower_turn j (by omega) (by omega)
        unfold Opp at this ⊢; rwa [mul_comm]
      · have := h'.lower_turn j (by omega) (by omega)
        unfold Opp at this ⊢; rwa [mul_comm]
      · rw [(l j (by omega) (by omega)).1, (l' j (by omega) (by omega)).1]
      · rw [dist_comm, (l' j (by omega) (by omega)).2.2, dist_comm (P (j + 1)),
          (l j (by omega) (by omega)).2.2]
  have q0 : e (Q' 0) = Q 0 := by rw [← h'.glue_zero, ← h.glue_zero, e0]
  have qn : e (Q' (m + 2)) = Q (m + 2) := by rw [← h'.glue_last, ← h.glue_last, e1]
  have up (k : ℕ) : k ≤ m → e (Q' k) = Q k ∧ e (Q' (k + 1)) = Q (k + 1) := by
    induction k with
    | zero =>
      refine fun _ => ⟨q0, he.step e0 e1 e2 s s' ?_ ?_⟩
      · rw [h.glue_zero, h'.glue_zero, (u 0 (by omega)).2.2, (u' 0 (by omega)).2.2]
      · rw [h.glue_last, h'.glue_last, (u 0 (by omega)).2.1, (u' 0 (by omega)).2.1]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨i2, he.step qn i2 i1 (h.upper_turn k (by omega)) (h'.upper_turn k (by omega)) ?_ ?_⟩
      · rw [(u (k + 1) (by omega)).2.1, (u' (k + 1) (by omega)).2.1]
      · rw [(u (k + 1) (by omega)).2.2, (u' (k + 1) (by omega)).2.2]
  refine ⟨e, he, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact e0
    rcases hi.eq_or_lt with rfl | h1
    · exact e1
    · have := (low (m + 1 - i) (by omega)).1
      rwa [show m + 1 - (m + 1 - i) = i by omega] at this
  · rcases hi.eq_or_lt with rfl | h1
    · exact qn
    · rcases (show i ≤ m ∨ i = m + 1 by omega) with h2 | rfl
      · exact (up i h2).1
      · exact (up m le_rfl).2

end CyclicUnfolding
