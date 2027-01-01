module

public import CyclicUnfolding.Layout
public import CyclicUnfolding.Boundary

/-!
# Cuts that fail and bridge cuts

`PathCutFails` says that every unfolding along the path `v 0, …, v n` overlaps, and
`IsSimpleBridgeNet` describes simple nets that are glued along an inner edge of the path. A simple
net in the sense of `IsSimpleNet` is an unfolding, so a cut that fails has no simple net.
-/

@[expose] public section

namespace CyclicUnfolding

/-! ### Intersections of triangles -/

/-- The part of a convex hull where a linear function is maximal. -/
theorem hull_face {S : Set ℂ} {a b m : ℝ} (hS : ∀ z ∈ S, a * z.re + b * z.im ≤ m) {p : ℂ}
    (hp : p ∈ convexHull ℝ S) : a * p.re + b * p.im ≤ m ∧
      (a * p.re + b * p.im = m → p ∈ convexHull ℝ {z ∈ S | a * z.re + b * z.im = m}) := by
  have key : convexHull ℝ S ⊆ {p | a * p.re + b * p.im ≤ m ∧
      (a * p.re + b * p.im = m → p ∈ convexHull ℝ {z ∈ S | a * z.re + b * z.im = m})} := by
    refine convexHull_min (fun z hz => ⟨hS z hz, fun h => subset_convexHull ℝ _ ⟨hz, h⟩⟩) ?_
    intro x hx y hy c d hc hd hcd
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨y1, y2⟩ := hy
    have e : a * (c • x + d • y).re + b * (c • x + d • y).im =
        c * (a * x.re + b * x.im) + d * (a * y.re + b * y.im) := by simp; ring
    have p1 := mul_nonneg hc (sub_nonneg.2 x1)
    have p2 := mul_nonneg hd (sub_nonneg.2 y1)
    have hm : m = c * m + d * m := by rw [← add_mul, hcd, one_mul]
    refine ⟨by rw [e]; linarith, fun h => ?_⟩
    rw [e] at h
    rcases hc.eq_or_lt with rfl | hc'
    · obtain rfl : d = 1 := by linarith
      simpa using y2 (by linarith)
    rcases hd.eq_or_lt with rfl | hd'
    · obtain rfl : c = 1 := by linarith
      simpa using x2 (by linarith)
    have q1 : c * (m - (a * x.re + b * x.im)) = 0 := by linarith
    have q2 : d * (m - (a * y.re + b * y.im)) = 0 := by linarith
    exact convex_convexHull ℝ _
      (x2 (sub_eq_zero.1 ((mul_eq_zero.1 q1).resolve_left hc'.ne')).symm)
      (y2 (sub_eq_zero.1 ((mul_eq_zero.1 q2).resolve_left hd'.ne')).symm) hc hd hcd
  exact key hp

/-- If a line separates two triangles and touches the first one exactly in `U`, and `U` belongs to
both, then the triangles meet exactly in the convex hull of `U`. -/
theorem tri_inter {O A B O' A' B' : ℂ} {U : Set ℂ} (a b m : ℝ)
    (h : (a * O.re + b * O.im ≤ m ∧ a * A.re + b * A.im ≤ m ∧ a * B.re + b * B.im ≤ m) ∧
      m ≤ a * O'.re + b * O'.im ∧ m ≤ a * A'.re + b * A'.im ∧ m ≤ a * B'.re + b * B'.im)
    (h1 : (a * O.re + b * O.im = m → O ∈ U) ∧ (a * A.re + b * A.im = m → A ∈ U) ∧
      (a * B.re + b * B.im = m → B ∈ U))
    (h2 : U ⊆ {O, A, B} ∩ {O', A', B'}) :
    tri O A B ∩ tri O' A' B' = convexHull ℝ U := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono fun z hz => (h2 hz).1)
    (convexHull_mono fun z hz => (h2 hz).2))
  rintro p ⟨hp, hp'⟩
  have f1 := hull_face (a := a) (b := b) (m := m) (by rintro z (rfl | rfl | rfl); exacts
    [h.1.1, h.1.2.1, h.1.2.2]) hp
  have f2 := (hull_face (a := -a) (b := -b) (m := -m) (by
    rintro z (rfl | rfl | rfl)
    · linarith [h.2.1]
    · linarith [h.2.2.1]
    · linarith [h.2.2.2]) hp').1
  refine convexHull_mono ?_ (f1.2 (by linarith [f1.1]))
  rintro z ⟨rfl | rfl | rfl, hz⟩
  exacts [h1.1 hz, h1.2.1 hz, h1.2.2 hz]

/-! ### Simple nets are unfoldings -/

/-- The square of twice the area of a triangle, in terms of its side lengths (Heron). -/
theorem cr_sq (A B X : ℂ) : cr (B - A) (X - A) ^ 2 = dist A B ^ 2 * dist A X ^ 2 -
    ((dist A B ^ 2 + dist A X ^ 2 - dist B X ^ 2) / 2) ^ 2 := by
  simp only [dist_sq, cr, Complex.sub_re, Complex.sub_im]; ring

theorem dist_sq_E3 (a b : E3) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

theorem heron_pos {a b c d : E3} (h : vol a b c d ≠ 0) : 0 < dist a b ^ 2 * dist a c ^ 2 -
    ((dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) / 2) ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := ⟨_, rfl⟩
  have e : dist a b ^ 2 * dist a c ^ 2 -
      ((dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) / 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    simp only [dist_sq_E3, hx, hy, hz]; ring
  have hv : vol a b c d = x * (d 0 - a 0) + y * (d 1 - a 1) + z * (d 2 - a 2) := by
    simp only [vol, det3, PiLp.sub_apply, hx, hy, hz]; ring
  rw [e]
  by_contra hc
  have x0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have y0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have z0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact h (by rw [hv, x0, y0, z0]; ring)

/-- Congruent copies of faces are not degenerate. -/
theorem cr_ne_zero {A B X : ℂ} {a b c d : E3} (h1 : dist A B = dist a b) (h2 : dist A X = dist a c)
    (h3 : dist B X = dist b c) (h : vol a b c d ≠ 0) : cr (B - A) (X - A) ≠ 0 := by
  have := heron_pos h
  rw [← h1, ← h2, ← h3, ← cr_sq] at this
  exact fun h0 => by rw [h0] at this; norm_num at this

/-- Two triangles that meet only in a common edge lie on opposite sides of it. -/
theorem opp_of_inter {A B X Y : ℂ} (hX : cr (B - A) (X - A) ≠ 0) (hY : cr (B - A) (Y - A) ≠ 0)
    (h : tri A B X ∩ tri A B Y ⊆ segment ℝ A B) : Opp A B X Y := by
  by_contra hc
  have pos : 0 < cr (B - A) (X - A) / cr (B - A) (Y - A) := by
    have : 0 < cr (B - A) (X - A) * cr (B - A) (Y - A) :=
      lt_of_le_of_ne (not_lt.1 hc) (mul_ne_zero hX hY).symm
    rcases mul_pos_iff.1 this with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  obtain ⟨c, hcd⟩ : ∃ c, c = cr (X - A) (Y - A) / cr (B - A) (Y - A) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = cr (B - A) (X - A) / cr (B - A) (Y - A) := ⟨_, rfl⟩
  rw [← hd] at pos
  -- the coordinates of `X` in the frame of the other triangle
  have hx : X - A = c • (B - A) + d • (Y - A) := by
    rw [hcd, hd]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      field_simp
      simp only [cr, Complex.sub_re, Complex.sub_im]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      field_simp
      simp only [cr, Complex.sub_re, Complex.sub_im]; ring
  have hN : 0 < 2 * (1 + |c| + d) := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 * (1 + |c| + d)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε + ε * |c| + ε * d = 1 / 2 := by rw [hε]; field_simp
  have i1 := mul_nonneg ε0.le (abs_nonneg c)
  have i2 := mul_pos ε0 pos
  have i3 : ε * c ≤ ε * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ε0.le
  have i4 : -(ε * |c|) ≤ ε * c := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le c) ε0.le
  have hp : A + (1 / 2 : ℝ) • (B - A) + ε • (X - A) ∈ segment ℝ A B := by
    refine h ⟨mem_tri.2 ⟨1 / 2, ε, by norm_num, ε0.le, by linarith, rfl⟩,
      mem_tri.2 ⟨1 / 2 + ε * c, ε * d, by linarith, i2.le, by linarith, ?_⟩⟩
    rw [hx]; simp only [Complex.real_smul]; push_cast; ring
  obtain ⟨x, _, _, hx'⟩ := mem_seg.1 hp
  have h0 : cr (B - A) (A + (1 / 2 : ℝ) • (B - A) + ε • (X - A) - A) = ε * cr (B - A) (X - A) := by
    simp [cr]; ring
  rw [hx'] at h0
  have h1 : cr (B - A) (A + x • (B - A) - A) = 0 := by simp [cr]; ring
  rw [h1] at h0
  exact mul_ne_zero ε0.ne' hX h0.symm

theorem tri_swap (O A B : ℂ) : tri O A B = tri O B A := by
  unfold tri; rw [Set.pair_comm]

theorem tri_rot (O A B : ℂ) : tri O A B = tri A B O := by
  unfold tri; rw [Set.insert_comm, Set.pair_comm O B]

theorem vol_swap (a b c d : E3) : vol a c b d = -vol a b c d := by
  simp only [vol, det3, PiLp.sub_apply]; ring

theorem vol_outer (a b c d : E3) : vol c b a d = -vol a b c d := by
  simp only [vol, det3, PiLp.sub_apply]; ring

theorem vol_rot (a b c d : E3) : vol c a b d = vol a b c d := by
  simp only [vol, det3, PiLp.sub_apply]; ring

variable {n : ℕ} {ε : ℝ} {v : ℕ → E3}

/-- No four vertices are coplanar, in whatever order three of them are named. -/
theorem exists_vol_ne_zero (hn : 3 ≤ n) (hv : Alternating n ε v) {i j k : ℕ} (hij : i < j)
    (hjk : j < k) (hk : k ≤ n) : ∃ d, vol (v i) (v j) (v k) d ≠ 0 := by
  have nz {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d ≤ n) :
      vol (v a) (v b) (v c) (v d) ≠ 0 := fun h0 => by
    have := hv a b c d h1 h2 h3 h4; rw [h0, mul_zero] at this; exact this.false
  by_cases h0 : 0 < i
  · exact ⟨v 0, by rw [vol_front]; exact neg_ne_zero.2 (nz h0 hij hjk hk)⟩
  by_cases h1 : 1 < j
  · exact ⟨v 1, by rw [vol_second]; exact nz (by omega) h1 hjk hk⟩
  by_cases h2 : 2 < k
  · exact ⟨v 2, by rw [vol_third]; exact neg_ne_zero.2 (nz hij (by omega) h2 hk)⟩
  · exact ⟨v 3, nz hij hjk (by omega) hn⟩

/-- A simple net is an unfolding in the sense of `IsUnfolding`. -/
theorem IsSimpleNet.isUnfolding (hn : 3 ≤ n) (hv : Alternating n ε v) {P Q : ℕ → ℂ}
    (h : IsSimpleNet n v P Q) : IsUnfolding n v P Q := by
  have low {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) := h.lower_congr i h1 h2
  have up {i : ℕ} (h1 : i + 1 < n) := h.upper_congr i h1
  refine ⟨h.glue_zero, h.glue_last, h.lower_congr, h.upper_congr, fun i h1 h2 => ?_, ?_,
    fun i h1 => ?_⟩
  · obtain ⟨d, hd⟩ := exists_vol_ne_zero hn hv (i := 0) (j := i) (k := i + 1) h1 (by omega) h2.le
    obtain ⟨d', hd'⟩ := exists_vol_ne_zero hn hv (i := 0) (j := i + 1) (k := i + 2) (by omega)
      (by omega) (by omega)
    obtain ⟨a1, a2, a3⟩ := low h1 (by omega)
    obtain ⟨b1, b2, b3⟩ := low (i := i + 1) (by omega) h2
    refine opp_of_inter (cr_ne_zero a2 a1 (by rw [dist_comm, a3, dist_comm]) (d := d) ?_)
      (cr_ne_zero b1 b2 b3 hd') ?_
    · rw [vol_swap]; exact neg_ne_zero.2 hd
    · rw [← tri_swap (P 0) (P i), h.lower_lower i (i + 1) h1 (by omega) h2, ite_eq_left rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    obtain ⟨d, hd⟩ := exists_vol_ne_zero hn hv (i := 0) (j := m) (k := m + 1) (by omega)
      (by omega) le_rfl
    obtain ⟨d', hd'⟩ := exists_vol_ne_zero hn hv (i := 0) (j := 1) (k := m + 1) (by omega)
      (by omega) le_rfl
    obtain ⟨a1, a2, a3⟩ := low (i := m) (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := up (i := 0) (by omega)
    refine opp_of_inter (cr_ne_zero a2 a1 (by rw [dist_comm, a3, dist_comm]) (d := d) ?_)
      (cr_ne_zero (c := v 1) a2 (by rw [h.glue_zero]; exact b3) (by rw [h.glue_last]; exact b2)
        (d := d') ?_) ?_
    · rw [vol_swap]; exact neg_ne_zero.2 hd
    · rw [vol_swap]; exact neg_ne_zero.2 hd'
    · have := h.lower_upper m 0 (by omega) (by omega) (by omega)
      rw [ite_eq_left rfl, ite_eq_left rfl] at this
      rw [← tri_swap (P 0) (P m), ← this, h.glue_zero, h.glue_last, ← tri_rot (Q (m + 1)) (Q 0),
        tri_rot (Q 0) (Q (m + 1)), tri_swap (Q (m + 1)) (Q 1)]
  · obtain ⟨d, hd⟩ := exists_vol_ne_zero hn hv (i := i) (j := i + 1) (k := n) (by omega)
      (by omega) le_rfl
    obtain ⟨d', hd'⟩ := exists_vol_ne_zero hn hv (i := i + 1) (j := i + 2) (k := n) (by omega)
      (by omega) le_rfl
    obtain ⟨a1, a2, a3⟩ := up (i := i) (by omega)
    obtain ⟨b1, b2, b3⟩ := up (i := i + 1) (by omega)
    refine opp_of_inter (cr_ne_zero a2 a1 (by rw [dist_comm, a3, dist_comm]) (d := d) ?_)
      (cr_ne_zero b1 b2 b3 (d := d') ?_) ?_
    · rw [vol_outer]; exact neg_ne_zero.2 hd
    · rw [vol_rot]; exact hd'
    · rw [← tri_swap (Q n) (Q i), h.upper_upper i (i + 1) (by omega) (by omega), ite_eq_left rfl]

/-! ### Failure of the path cut, and bridge cuts -/

/-- The cut along the path `v 0, …, v n` does not give a net: the facets are the triangles of the
two fans, they make up the surface, they can be laid out in the plane, and every layout has two
triangles with a common interior point. -/
structure PathCutFails (n : ℕ) (v : ℕ → E3) : Prop where
  facets : ∀ i j k, i < j → j < k → k ≤ n →
    (IsFacet n v i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))
  surface : frontier (convexHull ℝ (v '' Set.Iic n)) = fans n v
  exists_unfolding : ∃ P Q, IsUnfolding n v P Q
  overlap : ∀ P Q, IsUnfolding n v P Q → ∃ i j, 1 ≤ i ∧ i < n ∧ j + 1 < n ∧
    (interior (tri (P 0) (P i) (P (i + 1))) ∩ interior (tri (Q n) (Q j) (Q (j + 1)))).Nonempty
  no_simple_net : ¬∃ P Q, IsSimpleNet n v P Q

/-- It is enough to find the overlap in one layout. -/
theorem pathCutFails (hn : 3 ≤ n) (hv : Alternating n ε v) {P Q : ℕ → ℂ}
    (h : IsUnfolding n v P Q) (ho : OverlapAt (P 0) (P 1) (P 2) (Q n) (Q 1) (Q 2)) :
    PathCutFails n v := by
  have key (P' Q' : ℕ → ℂ) (h' : IsUnfolding n v P' Q') :
      (interior (tri (P' 0) (P' 1) (P' 2)) ∩ interior (tri (Q' n) (Q' 1) (Q' 2))).Nonempty := by
    obtain ⟨e, he, hP, hQ⟩ := h'.unique (by omega) h
    have := (he.overlapAt ho).nonempty
    rwa [hP 0 (by omega), hP 1 (by omega), hP 2 (by omega), hQ n le_rfl, hQ 1 (by omega),
      hQ 2 (by omega)] at this
  refine ⟨fun i j k hij hjk hk => isFacet_iff hn hv hij hjk hk, frontier_eq_fans hn hv, ⟨P, Q, h⟩,
    fun P' Q' h' => ⟨1, 1, le_rfl, by omega, by omega, key P' Q' h'⟩, ?_⟩
  rintro ⟨P', Q', h'⟩
  obtain ⟨p, p1, p2⟩ := key P' Q' (h'.isUnfolding hn hv)
  have := h'.lower_upper 1 1 le_rfl (by omega) (by omega)
  rw [ite_eq_right (by omega), ite_eq_right one_ne_zero] at this
  exact (this ▸ (⟨interior_subset p1, interior_subset p2⟩ :
    p ∈ tri (P' 0) (P' 1) (P' 2) ∩ tri (Q' n) (Q' 1) (Q' 2)) : p ∈ (∅ : Set ℂ))

/-- `P` and `Q` are the planar positions of the vertices in the lower and in the upper fan, after
cutting along all edges `i, i + 1` except `k, k + 1`, and along the edge from vertex `0` to vertex
`n`. So the two fans are glued along the inner edge `k, k + 1` of the path.

Every triangle is congruent to its face, and any two triangles meet exactly in the convex hull of
the vertices that they share in the net. -/
structure IsSimpleBridgeNet (n k : ℕ) (v : ℕ → E3) (P Q : ℕ → ℂ) : Prop where
  glue_left : P k = Q k
  glue_right : P (k + 1) = Q (k + 1)
  lower_congr : ∀ i, 1 ≤ i → i < n →
    dist (P 0) (P i) = dist (v 0) (v i) ∧
    dist (P 0) (P (i + 1)) = dist (v 0) (v (i + 1)) ∧
    dist (P i) (P (i + 1)) = dist (v i) (v (i + 1))
  upper_congr : ∀ i, i + 1 < n →
    dist (Q n) (Q i) = dist (v n) (v i) ∧
    dist (Q n) (Q (i + 1)) = dist (v n) (v (i + 1)) ∧
    dist (Q i) (Q (i + 1)) = dist (v i) (v (i + 1))
  lower_lower : ∀ i j, 1 ≤ i → i < j → j < n →
    tri (P 0) (P i) (P (i + 1)) ∩ tri (P 0) (P j) (P (j + 1)) =
      if j = i + 1 then segment ℝ (P 0) (P j) else {P 0}
  upper_upper : ∀ i j, i < j → j + 1 < n →
    tri (Q n) (Q i) (Q (i + 1)) ∩ tri (Q n) (Q j) (Q (j + 1)) =
      if j = i + 1 then segment ℝ (Q n) (Q j) else {Q n}
  /-- The shared vertices of a lower and an upper triangle are those of the edge `k, k + 1` that
  belong to both. -/
  lower_upper : ∀ i j, 1 ≤ i → i < n → j + 1 < n →
    tri (P 0) (P i) (P (i + 1)) ∩ tri (Q n) (Q j) (Q (j + 1)) =
      convexHull ℝ (P '' {m | (m = k ∨ m = k + 1) ∧ (m = i ∨ m = i + 1) ∧ (m = j ∨ m = j + 1)})

theorem shared_eq {k i j : ℕ} {U : Set ℕ}
    (h : ∀ m, ((m = k ∨ m = k + 1) ∧ (m = i ∨ m = i + 1) ∧ (m = j ∨ m = j + 1)) ↔ m ∈ U) :
    {m | (m = k ∨ m = k + 1) ∧ (m = i ∨ m = i + 1) ∧ (m = j ∨ m = j + 1)} = U :=
  Set.ext h

/-- A point of space with integer coordinates. -/
noncomputable def pt (z : Fin 3 → ℤ) : E3 := !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]

theorem dist_pt {p q : ℂ} {a b : Fin 3 → ℤ} (h : (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 =
    ((a 0 : ℝ) - b 0) ^ 2 + ((a 1 : ℝ) - b 1) ^ 2 + ((a 2 : ℝ) - b 2) ^ 2) :
    dist p q = dist (pt a) (pt b) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq_E3, h]; simp [pt]

end CyclicUnfolding
