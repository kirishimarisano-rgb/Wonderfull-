module

public import CyclicUnfolding.Fan
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The unfolding is a simple net

We lay the two fans out in the plane `ℂ`, one on each side of the line through `P 0` and `P n`,
and compute the intersection of every pair of triangles.
-/

@[expose] public section

open Real
open scoped EuclideanGeometry ComplexConjugate

namespace CyclicUnfolding

/-! ### Triangles and planar fans -/

/-- The closed triangle with the given vertices. -/
noncomputable def tri (O A B : ℂ) : Set ℂ := convexHull ℝ {O, A, B}

theorem mem_tri {O A B p : ℂ} : p ∈ tri O A B ↔
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = O + x • (A - O) + y • (B - O) := by
  unfold tri
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair]
  simp only [convexJoin_singleton_left, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, ⟨a, b, ha, hb, hab, rfl⟩, ⟨c, d, hc, hd, hcd, rfl⟩⟩
    refine ⟨d * a, d * b, by positivity, by positivity, by rw [← mul_add, hab]; linarith, ?_⟩
    obtain rfl : c = 1 - d := by linarith
    obtain rfl : a = 1 - b := by linarith
    simp only [Complex.real_smul]; push_cast; ring
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    rcases (add_nonneg hx hy).eq_or_lt with h | h
    · obtain rfl : x = 0 := by linarith
      obtain rfl : y = 0 := by linarith
      exact ⟨A, left_mem_segment ℝ A B, by simpa using left_mem_segment ℝ O A⟩
    · refine ⟨(x / (x + y)) • A + (y / (x + y)) • B,
        ⟨_, _, by positivity, by positivity, by field_simp, rfl⟩,
        ⟨1 - (x + y), x + y, by linarith, h.le, by ring, ?_⟩⟩
      have h' : (x : ℂ) + y ≠ 0 := by exact_mod_cast h.ne'
      simp only [Complex.real_smul]; push_cast; field_simp; ring

theorem mem_seg {O A p : ℂ} : p ∈ segment ℝ O A ↔
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ p = O + x • (A - O) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩; exact ⟨x, h0, h1, rfl⟩
  · rintro ⟨x, h0, h1, rfl⟩; exact ⟨x, ⟨h0, h1⟩, rfl⟩

/-- The point with polar coordinates `r, θ`. -/
noncomputable def pol (r θ : ℝ) : ℂ := ⟨r * cos θ, r * sin θ⟩

/-- Signed distance to the line through `0` in direction `φ`. -/
noncomputable def side (φ : ℝ) (p : ℂ) : ℝ := p.im * cos φ - p.re * sin φ

theorem side_pol (φ r θ : ℝ) : side φ (pol r θ) = r * sin (θ - φ) := by
  unfold side pol; rw [sin_sub]; ring

theorem side_comb (φ x y : ℝ) (A B : ℂ) :
    side φ (x • A + y • B) = x * side φ A + y * side φ B := by
  unfold side; simp; ring

theorem dist_pol (r s α β : ℝ) :
    dist (pol r α) (pol s β) * dist (pol r α) (pol s β) =
      r * r + s * s - 2 * r * s * cos (α - β) := by
  rw [Complex.dist_eq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply, cos_sub]
  simp only [pol, Complex.sub_re, Complex.sub_im]
  have h1 := sin_sq_add_cos_sq α
  have h2 := sin_sq_add_cos_sq β
  linear_combination r ^ 2 * h1 + s ^ 2 * h2

/-- Two triangles of a planar fan with apex `O` meet only along the shared ray. The fan with
`σ = 1` turns clockwise around `O`; the one with `σ = -1` is turned by `π` and counterclockwise. -/
theorem fan_inter {O : ℂ} {F : ℕ → ℂ} {r θ : ℕ → ℝ} {σ : ℝ} {m M : ℕ}
    (hF : ∀ i, F i - O = pol (σ * r i) (θ i))
    (hr : ∀ i, m ≤ i → i ≤ M → 0 < r i)
    (hθ : ∀ a b, m ≤ a → a < b → b ≤ M → 0 < σ * sin (θ a - θ b))
    {i j : ℕ} (hi : m ≤ i) (hij : i < j) (hj : j + 1 ≤ M) :
    tri O (F i) (F (i + 1)) ∩ tri O (F j) (F (j + 1)) =
      if j = i + 1 then segment ℝ O (F j) else {O} := by
  have fval (k : ℕ) : side (θ (i + 1)) (F k - O) = r k * (σ * sin (θ k - θ (i + 1))) := by
    rw [hF, side_pol]; ring
  have fA : 0 < side (θ (i + 1)) (F i - O) := by
    rw [fval]; exact mul_pos (hr i hi (by omega)) (hθ _ _ hi (by omega) (by omega))
  have fB : side (θ (i + 1)) (F (i + 1) - O) = 0 := by rw [fval]; simp
  have neg {k : ℕ} (h1 : i + 1 < k) (h2 : k ≤ M) : side (θ (i + 1)) (F k - O) < 0 := by
    rw [fval, ← neg_sub, sin_neg, mul_neg, mul_neg]
    exact neg_neg_of_pos (mul_pos (hr k (by omega) h2) (hθ _ _ (by omega) h1 h2))
  -- the common points have no `F i` part on the one side and no `F (j + 1)` part on the other
  have main {p : ℂ} (h1 : p ∈ tri O (F i) (F (i + 1))) (h2 : p ∈ tri O (F j) (F (j + 1))) :
      ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ p = O + x • (F j - O) ∧ p = O + y • (F (i + 1) - O) ∧
        (j ≠ i + 1 → x = 0) := by
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := mem_tri.1 h1
    obtain ⟨z, u, hz, hu, hzu, h⟩ := mem_tri.1 h2
    have h' : x • (F i - O) + y • (F (i + 1) - O) = z • (F j - O) + u • (F (j + 1) - O) := by
      rw [add_assoc, add_assoc] at h; exact add_left_cancel h
    have e := congrArg (fun q => side (θ (i + 1)) q) h'
    simp only [side_comb] at e
    have fD := neg (show i + 1 < j + 1 by omega) hj
    have fC : side (θ (i + 1)) (F j - O) ≤ 0 := by
      rcases (show i + 1 = j ∨ i + 1 < j by omega) with rfl | h
      · exact fB.le
      · exact (neg h (by omega)).le
    have p1 := mul_nonneg hx fA.le
    have p2 := mul_nonneg hz (neg_nonneg.2 fC)
    have p3 := mul_nonneg hu (neg_nonneg.2 fD.le)
    have e' : x * (side (θ (i + 1)) (F i - O)) + z * -(side (θ (i + 1)) (F j - O)) +
        u * -(side (θ (i + 1)) (F (j + 1) - O)) = 0 := by
      linear_combination e - y * fB
    have hx0 : x = 0 := (mul_eq_zero.1 (by linarith : x * _ = 0)).resolve_right fA.ne'
    have hu0 : u = 0 := (mul_eq_zero.1 (by linarith : u * _ = 0)).resolve_right
      (neg_pos.2 fD).ne'
    refine ⟨z, y, hz, by linarith, ?_, ?_, fun hne => ?_⟩
    · rw [h, hu0, zero_smul, add_zero]
    · rw [hx0, zero_smul, add_zero]
    · exact (mul_eq_zero.1 (by linarith : z * _ = 0)).resolve_right
        (neg_pos.2 (neg (k := j) (by omega) (by omega))).ne'
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y, hx, hx1, hp, _, h0⟩ := main h1 h2
    split_ifs with h
    · exact mem_seg.2 ⟨x, hx, hx1, hp⟩
    · rw [Set.mem_singleton_iff, hp, h0 h, zero_smul, add_zero]
  · split_ifs with h
    · subst h
      intro hp
      obtain ⟨x, hx, hx1, rfl⟩ := mem_seg.1 hp
      exact ⟨mem_tri.2 ⟨0, x, le_rfl, hx, by linarith, by simp⟩,
        mem_tri.2 ⟨x, 0, hx, le_rfl, by linarith, by simp⟩⟩
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨mem_tri.2 ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩,
        mem_tri.2 ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩⟩

/-! ### The net -/

/-- `P` and `Q` are the planar positions of the vertices `γ (t 0), …, γ (t n)` in the lower and in
the upper fan, after cutting along the path `γ (t 0), γ (t 1), …, γ (t n)`.

The conditions say that every triangle is congruent to the corresponding face, that the two fans
are glued along the edge from vertex `0` to vertex `n`, and that two triangles never meet outside
the edge or the vertex that they share in the net. -/
structure IsSimpleNet (n : ℕ) (t : ℕ → ℝ) (P Q : ℕ → ℂ) : Prop where
  /-- The fans share the vertex `0` … -/
  glue_zero : P 0 = Q 0
  /-- … and the vertex `n`. -/
  glue_last : P n = Q n
  /-- The lower triangle `0, i, i + 1` is congruent to its face. -/
  lower_congr : ∀ i, 1 ≤ i → i < n →
    dist (P 0) (P i) = dist (γ (t 0)) (γ (t i)) ∧
    dist (P 0) (P (i + 1)) = dist (γ (t 0)) (γ (t (i + 1))) ∧
    dist (P i) (P (i + 1)) = dist (γ (t i)) (γ (t (i + 1)))
  /-- The upper triangle `i, i + 1, n` is congruent to its face. -/
  upper_congr : ∀ i, i + 1 < n →
    dist (Q n) (Q i) = dist (γ (t n)) (γ (t i)) ∧
    dist (Q n) (Q (i + 1)) = dist (γ (t n)) (γ (t (i + 1))) ∧
    dist (Q i) (Q (i + 1)) = dist (γ (t i)) (γ (t (i + 1)))
  /-- Lower triangles meet in their shared edge if they are neighbours, else only at the apex. -/
  lower_lower : ∀ i j, 1 ≤ i → i < j → j < n →
    tri (P 0) (P i) (P (i + 1)) ∩ tri (P 0) (P j) (P (j + 1)) =
      if j = i + 1 then segment ℝ (P 0) (P j) else {P 0}
  /-- Upper triangles meet in their shared edge if they are neighbours, else only at the apex. -/
  upper_upper : ∀ i j, i < j → j + 1 < n →
    tri (Q n) (Q i) (Q (i + 1)) ∩ tri (Q n) (Q j) (Q (j + 1)) =
      if j = i + 1 then segment ℝ (Q n) (Q j) else {Q n}
  /-- A lower and an upper triangle meet in the edge `0 n` if both contain it, and otherwise at
  most in one of its end points. -/
  lower_upper : ∀ i j, 1 ≤ i → i < n → j + 1 < n →
    tri (P 0) (P i) (P (i + 1)) ∩ tri (Q n) (Q j) (Q (j + 1)) =
      if i + 1 = n then (if j = 0 then segment ℝ (P 0) (P n) else {P n})
      else (if j = 0 then {P 0} else ∅)

end CyclicUnfolding
