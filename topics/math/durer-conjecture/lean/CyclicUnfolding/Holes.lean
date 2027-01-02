module

public import CyclicUnfolding.VertexSum

/-!
# Holes between the two halves of a polyhedron with five vertices

Cut a triangular bipyramid `v 0, …, v 4` along the cycle `v 0, v 1, v 2, v 3, v 4, v 0`. Both halves
unfold to pentagons. Let `L i` and `U i` be their angles at `v i`, so that `2 * π - L i - U i` is the
curvature at `v i`. If the halves are hinged at an edge and overlap, their boundaries enclose a
polygon, the hole, with one corner at an end `w` of the hinge. `IsHole` states what the angle sum of
this polygon says about `L` and `U`.

This file contains the arithmetic part of the theorem on five vertices: `Bistar.no_three_holes`
shows that the three nets whose faces form a chain cannot all have a hole. That an overlap leads to
a hole is proved in the paper; it is not part of this file.
-/

@[expose] public section

open Real EuclideanGeometry

namespace CyclicUnfolding

/-- The angles of the unfolded lower half `v 0 v 1 v 2, v 0 v 2 v 3, v 0 v 3 v 4`. -/
noncomputable def lowerAngle (v : ℕ → E3) : ℕ → ℝ
  | 0 => ∠ (v 1) (v 0) (v 2) + ∠ (v 2) (v 0) (v 3) + ∠ (v 3) (v 0) (v 4)
  | 1 => ∠ (v 0) (v 1) (v 2)
  | 2 => ∠ (v 0) (v 2) (v 1) + ∠ (v 0) (v 2) (v 3)
  | 3 => ∠ (v 0) (v 3) (v 2) + ∠ (v 0) (v 3) (v 4)
  | _ => ∠ (v 0) (v 4) (v 3)

/-- The angles of the unfolded upper half `v 4 v 0 v 1, v 4 v 1 v 2, v 4 v 2 v 3`. -/
noncomputable def upperAngle (v : ℕ → E3) : ℕ → ℝ
  | 0 => ∠ (v 4) (v 0) (v 1)
  | 1 => ∠ (v 4) (v 1) (v 0) + ∠ (v 4) (v 1) (v 2)
  | 2 => ∠ (v 4) (v 2) (v 1) + ∠ (v 4) (v 2) (v 3)
  | 3 => ∠ (v 4) (v 3) (v 2)
  | _ => ∠ (v 0) (v 4) (v 1) + ∠ (v 1) (v 4) (v 2) + ∠ (v 2) (v 4) (v 3)

/-- The linear relations between the angles of the two halves. -/
structure HalfAngles (L U : ℕ → ℝ) : Prop where
  lower_pos : ∀ i ≤ 4, 0 < L i
  upper_pos : ∀ i ≤ 4, 0 < U i
  curv_pos : ∀ i ≤ 4, L i + U i < 2 * π
  lower_sum : L 0 + L 1 + L 2 + L 3 + L 4 = 3 * π
  upper_sum : U 0 + U 1 + U 2 + U 3 + U 4 = 3 * π
  lower_one : L 1 < π
  lower_four : L 4 < π
  upper_zero : U 0 < π
  upper_three : U 3 < π
  lower_one_two : L 1 + L 2 < 2 * π
  lower_three_four : L 3 + L 4 < 2 * π
  upper_zero_one : U 0 + U 1 < 2 * π
  upper_two_three : U 2 + U 3 < 2 * π
  /-- From the triangle inequality for angles at `v 1` and `v 2`. -/
  upper_spherical : 2 * (U 1 + U 2) + (L 0 + U 0) + (L 3 + U 3) ≤ 8 * π
  /-- From the triangle inequality for angles at `v 3` and `v 2`. -/
  lower_spherical : 2 * (L 2 + L 3) + (L 1 + U 1) + (L 4 + U 4) ≤ 8 * π

/-- Exchange `v i` with `v (4 - i)`, and the two halves. -/
theorem HalfAngles.mirror {L U : ℕ → ℝ} (h : HalfAngles L U) :
    HalfAngles (fun i => U (4 - i)) (fun i => L (4 - i)) where
  lower_pos i _ := h.upper_pos _ (by omega)
  upper_pos i _ := h.lower_pos _ (by omega)
  curv_pos i _ := by have := h.curv_pos (4 - i) (by omega); linarith
  lower_sum := by have := h.upper_sum; norm_num; linarith
  upper_sum := by have := h.lower_sum; norm_num; linarith
  lower_one := h.upper_three
  lower_four := h.upper_zero
  upper_zero := h.lower_four
  upper_three := h.lower_one
  lower_one_two := by have := h.upper_two_three; norm_num; linarith
  lower_three_four := by have := h.upper_zero_one; norm_num; linarith
  upper_zero_one := by have := h.lower_three_four; norm_num; linarith
  upper_two_three := by have := h.lower_one_two; norm_num; linarith
  upper_spherical := by have := h.lower_spherical; norm_num; linarith
  lower_spherical := by have := h.upper_spherical; norm_num; linarith

/-- A hole with a corner at `w`, where `w, x, y, z` are consecutive vertices of the cycle. Starting
at `w`, its boundary passes the first `p` of the vertices `x, y, z` on the half with the angles `X`,
and the first `q` of them on the half with the angles `Y`, until the two boundaries meet under the
angle `δ`. At `w` the hole has the angle `2 * π - X w - Y w`, and at the other corners `2 * π` minus
the angle of the half. So it has `p + q + 2` corners and the angle sum `(p + q) * π`.

If the hole is a triangle, say `w, x, m`, then `m` lies on the edge `x y` of one half and on the edge
`w x` of the other half. The first fact gives `ℓ w x * sin (angle at w) ≤ ℓ x y * sin δ` by the law
of sines, and the second one says that the side `w m` is not longer than `w x`, so the angle at `x`
is at most `δ`. Here `ℓ i j` is the length of the edge from `v i` to `v j`. -/
def IsHole (ℓ : ℕ → ℕ → ℝ) (X Y : ℕ → ℝ) (w x y z : ℕ) : Prop :=
  ∃ p q : ℕ, p ≤ 3 ∧ q ≤ 3 ∧ ∃ δ : ℝ, 0 < δ ∧
    (2 * π - X w - Y w) + δ + (([x, y, z].take p).map fun i => 2 * π - X i).sum +
      (([x, y, z].take q).map fun i => 2 * π - Y i).sum = (p + q : ℕ) * π ∧
    (p = 1 → q = 0 → 2 * π - X x ≤ δ ∧ ℓ w x * sin (2 * π - X w - Y w) ≤ ℓ x y * sin δ) ∧
    (p = 0 → q = 1 → 2 * π - Y x ≤ δ ∧ ℓ w x * sin (2 * π - X w - Y w) ≤ ℓ x y * sin δ)

/-- The triangular holes that pass `x` on the half `X`. -/
def TypeA (ℓ : ℕ → ℕ → ℝ) (X Y : ℕ → ℝ) (w x y : ℕ) : Prop :=
  3 * π + (2 * π - X w - Y w) ≤ 2 * X x ∧
    ℓ w x * sin (2 * π - X w - Y w) ≤ ℓ x y * sin (X x - π - (2 * π - X w - Y w))

/-- The holes that pass `x` and `y` on the half `X`. -/
def TypeB (X Y : ℕ → ℝ) (w x y : ℕ) : Prop := 2 * π + (2 * π - X w - Y w) < X x + X y

/-- The holes that pass `x` on both halves, and `y` on the half `X`. -/
def TypeC (X Y : ℕ → ℝ) (w x y : ℕ) : Prop :=
  π + (2 * π - X w - Y w) + (2 * π - X x - Y x) < X y

/-- Up to symmetry there are only three types of holes. Here `o` is the other end of the hinge. -/
theorem IsHole.types {ℓ : ℕ → ℕ → ℝ} {X Y : ℕ → ℝ} {w x y z o : ℕ} (h : IsHole ℓ X Y w x y z)
    (X0 : ∀ i ∈ [w, x, y, z, o], 0 < X i) (Y0 : ∀ i ∈ [w, x, y, z, o], 0 < Y i)
    (K0 : ∀ i ∈ [w, x, y, z, o], X i + Y i < 2 * π)
    (hX : X w + X x + X y + X z + X o = 3 * π) (hY : Y w + Y x + Y y + Y z + Y o = 3 * π) :
    (TypeA ℓ X Y w x y ∨ TypeB X Y w x y ∨ TypeC X Y w x y) ∨
      (TypeA ℓ Y X w x y ∨ TypeB Y X w x y ∨ TypeC Y X w x y) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at X0 Y0 K0
  obtain ⟨a1, a2, a3, a4, a5⟩ := X0
  obtain ⟨b1, b2, b3, b4, b5⟩ := Y0
  obtain ⟨c1, c2, c3, c4, c5⟩ := K0
  obtain ⟨p, q, hp, hq, δ, hδ, h1, h2, h3⟩ := h
  have e1 : 2 * π - Y w - X w = 2 * π - X w - Y w := by ring
  simp only [TypeA, TypeB, TypeC, e1]
  interval_cases p <;> interval_cases q <;>
    simp only [List.take, List.map, List.sum_cons, List.sum_nil, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, Nat.reduceAdd] at h1 <;>
    first
    | exfalso; linarith
    | obtain ⟨h2, h4⟩ := h2 rfl rfl
      have e2 : X x - π - (2 * π - X w - Y w) = δ := by linarith
      left; left; rw [e2]; exact ⟨by linarith, h4⟩
    | obtain ⟨h3, h4⟩ := h3 rfl rfl
      have e2 : Y x - π - (2 * π - X w - Y w) = δ := by linarith
      right; left; rw [e2]; exact ⟨by linarith, h4⟩
    | left; right; left; linarith
    | left; right; right; linarith
    | right; right; left; linarith
    | right; right; right; linarith

/-- The holes that are possible at `v 0` if the halves are hinged at `v 0 v 4`. -/
theorem HalfAngles.zero_four {ℓ : ℕ → ℕ → ℝ} {L U : ℕ → ℝ} (h : HalfAngles L U)
    (h1 : IsHole ℓ L U 0 1 2 3) : TypeA ℓ U L 0 1 2 ∨ TypeB U L 0 1 2 ∨ TypeC U L 0 1 2 := by
  have a := h.lower_pos; have b := h.upper_pos; have c := h.curv_pos
  obtain ⟨-, -, -, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := h
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega)
  have a3 := a 3 (by omega); have a4 := a 4 (by omega)
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
  have b3 := b 3 (by omega); have b4 := b 4 (by omega)
  have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega)
  have c3 := c 3 (by omega); have c4 := c 4 (by omega)
  rcases h1.types (o := 4) (by simp [*]) (by simp [*]) (by simp [*]) d1 d2 with h1 | h1
  · simp only [TypeA, TypeB, TypeC] at h1
    rcases h1 with ⟨h1, -⟩ | h1 | h1 <;> exfalso <;> linarith
  · exact h1

/-- The two cases that remain if the halves hinged at `v 0 v 4` have a hole at `v 0`. -/
theorem HalfAngles.aux {ℓ : ℕ → ℕ → ℝ} {L U : ℕ → ℝ} (h : HalfAngles L U)
    (h1 : IsHole ℓ L U 0 1 2 3) (h2 : IsHole ℓ L U 0 4 3 2 ∨ IsHole ℓ L U 1 2 3 4)
    (h3 : IsHole ℓ L U 4 0 1 2 ∨ IsHole ℓ L U 3 2 1 0) :
    TypeA ℓ U L 1 2 3 ∧ TypeA ℓ U L 3 2 1 ∧ π < L 0 := by
  have h1 := h.zero_four h1
  have a := h.lower_pos; have b := h.upper_pos; have c := h.curv_pos
  obtain ⟨-, -, -, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := h
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega)
  have a3 := a 3 (by omega); have a4 := a 4 (by omega)
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
  have b3 := b 3 (by omega); have b4 := b 4 (by omega)
  have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega)
  have c3 := c 3 (by omega); have c4 := c 4 (by omega)
  clear a b c
  have h2 := h2.imp
    (IsHole.types (o := 1) · (by simp [*]) (by simp [*]) (by simp [*]) (by linarith) (by linarith))
    (IsHole.types (o := 0) · (by simp [*]) (by simp [*]) (by simp [*]) (by linarith) (by linarith))
  have h3 := h3.imp
    (IsHole.types (o := 3) · (by simp [*]) (by simp [*]) (by simp [*]) (by linarith) (by linarith))
    (IsHole.types (o := 4) · (by simp [*]) (by simp [*]) (by simp [*]) (by linarith) (by linarith))
  simp only [TypeA, TypeB, TypeC] at *
  rcases h1 with h1 | h1 | h1
  · -- type A: only a triangular hole at `v 1` that passes `v 2` on the lower half remains
    have h1 := h1.1
    have h2 : 3 * π + (2 * π - L 1 - U 1) ≤ 2 * L 2 := by
      rcases h2 with ((h2 | h2 | h2) | (h2 | h2 | h2)) | ((h2 | h2 | h2) | (h2 | h2 | h2)) <;>
        first | exact h2.1 | (have h2 := h2.1; exfalso; linarith) | (exfalso; linarith)
    rcases h3 with ((h3 | h3 | h3) | (h3 | h3 | h3)) | ((h3 | h3 | h3) | (h3 | h3 | h3)) <;>
      first | (have h3 := h3.1; exfalso; linarith) | (exfalso; linarith)
  · -- type B: only triangular holes at `v 1` and `v 3` that pass `v 2` on the upper half remain
    rcases h2 with ((h2 | h2 | h2) | (h2 | h2 | h2)) | ((h2 | h2 | h2) | (h2 | h2 | h2)) <;>
      first
      | (have h2 := h2.1; exfalso; linarith)
      | (exfalso; linarith)
      | have h2' := h2.1
        rcases h3 with ((h3 | h3 | h3) | (h3 | h3 | h3)) | ((h3 | h3 | h3) | (h3 | h3 | h3)) <;>
          first
          | (have h3 := h3.1; exfalso; linarith)
          | (exfalso; linarith)
          | exact ⟨h2, h3, by linarith⟩
  · -- type C: the net hinged at `v 3 v 4` has no hole
    rcases h3 with ((h3 | h3 | h3) | (h3 | h3 | h3)) | ((h3 | h3 | h3) | (h3 | h3 | h3)) <;>
      first | (have h3 := h3.1; exfalso; linarith) | (exfalso; linarith)

/-- Let a triangle have the angle `π - S` at one corner, and the sides `a`, `b` there. If the ray
that makes the angle `κ` with the side `a` at its other end meets the side `b`, and the ray that
makes the angle `κ'` with the side `b` at its other end meets the side `a`, then `κ + κ' ≤ S`. By the
law of sines this is a statement about sines. -/
theorem corner {S κ κ' a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < κ) (h0' : 0 < κ') (h1 : κ < S)
    (h1' : κ' < S) (hS : S < π) (h : a * sin κ ≤ b * sin (S - κ))
    (h' : b * sin κ' ≤ a * sin (S - κ')) : κ + κ' ≤ S := by
  by_contra! hc
  have p1 := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have p2 := sin_pos_of_pos_of_lt_pi h0' (by linarith)
  have p3 := sin_pos_of_pos_of_lt_pi (x := S) (by linarith) hS
  have p4 := sin_pos_of_pos_of_lt_pi (x := κ + κ' - S) (by linarith) (by linarith)
  have h2 := mul_le_mul h h' (by positivity) ((mul_pos ha p1).le.trans h)
  have h3 : sin κ * sin κ' ≤ sin (S - κ) * sin (S - κ') := by
    have hab := mul_pos ha hb
    nlinarith
  have h4 : sin κ * sin κ' - sin (S - κ) * sin (S - κ') = sin S * sin (κ + κ' - S) := by
    rw [sin_sub, sin_sub, sin_sub, sin_add, cos_add]
    linear_combination -(sin κ * sin κ') * sin_sq_add_cos_sq S
  have := mul_pos p3 p4
  linarith

/-- If there are triangular holes at `v 1` and at `v 3` that pass `v 2` on the same half, then the
curvatures at `v 1` and `v 3` are less than the angle `π` minus the angle that is missing at `v 2`. -/
theorem TypeA.corner {ℓ : ℕ → ℕ → ℝ} {X Y : ℕ → ℝ} (h : TypeA ℓ X Y 1 2 3)
    (h' : TypeA ℓ X Y 3 2 1) (hℓ : ∀ i j, ℓ i j = ℓ j i) (h12 : 0 < ℓ 1 2) (h23 : 0 < ℓ 2 3)
    (c1 : X 1 + Y 1 < 2 * π) (c3 : X 3 + Y 3 < 2 * π) (c2 : X 2 < 2 * π) :
    (2 * π - X 1 - Y 1) + (2 * π - X 3 - Y 3) + (2 * π - X 2) ≤ π := by
  obtain ⟨k1, k2⟩ := h
  obtain ⟨k3, k4⟩ := h'
  rw [hℓ 3 2, hℓ 2 1] at k4
  have := CyclicUnfolding.corner h12 h23 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) k2 k4
  linarith

theorem IsHole.swap {ℓ : ℕ → ℕ → ℝ} {X Y : ℕ → ℝ} {w x y z : ℕ} (h : IsHole ℓ X Y w x y z) :
    IsHole ℓ Y X w x y z := by
  obtain ⟨p, q, hp, hq, δ, hδ, e, k1, k2⟩ := h
  have e1 : 2 * π - Y w - X w = 2 * π - X w - Y w := by ring
  refine ⟨q, p, hq, hp, δ, hδ, by rw [add_comm q p]; linarith, ?_, ?_⟩ <;> rw [e1]
  exacts [fun a b => k2 b a, fun a b => k1 b a]

theorem IsHole.mirror {ℓ : ℕ → ℕ → ℝ} {X Y : ℕ → ℝ} {w x y z : ℕ} (h : IsHole ℓ X Y w x y z)
    (hw : w ≤ 4) (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4) :
    IsHole (fun i j => ℓ (4 - i) (4 - j)) (fun i => Y (4 - i)) (fun i => X (4 - i))
      (4 - w) (4 - x) (4 - y) (4 - z) := by
  obtain ⟨p, q, hp, hq, δ, hδ, e, k1, k2⟩ := h.swap
  refine ⟨p, q, hp, hq, δ, hδ, ?_, ?_, ?_⟩
  · interval_cases p <;> interval_cases q <;>
      simpa [Nat.sub_sub_self hw, Nat.sub_sub_self hx, Nat.sub_sub_self hy, Nat.sub_sub_self hz]
        using e
  · simpa only [Nat.sub_sub_self hw, Nat.sub_sub_self hx, Nat.sub_sub_self hy] using k1
  · simpa only [Nat.sub_sub_self hw, Nat.sub_sub_self hx, Nat.sub_sub_self hy] using k2

/-- The halves cannot have a hole for each of the three hinges `v 0 v 4`, `v 0 v 1`, `v 3 v 4`. -/
theorem HalfAngles.no_three_holes {ℓ : ℕ → ℕ → ℝ} {L U : ℕ → ℝ} (h : HalfAngles L U)
    (hℓ : ∀ i j, ℓ i j = ℓ j i) (h12 : 0 < ℓ 1 2) (h23 : 0 < ℓ 2 3)
    (h1 : IsHole ℓ L U 0 1 2 3 ∨ IsHole ℓ L U 4 3 2 1)
    (h2 : IsHole ℓ L U 0 4 3 2 ∨ IsHole ℓ L U 1 2 3 4)
    (h3 : IsHole ℓ L U 4 0 1 2 ∨ IsHole ℓ L U 3 2 1 0) : False := by
  have c1 := h.curv_pos 1 (by omega)
  have c2 := h.curv_pos 2 (by omega)
  have c3 := h.curv_pos 3 (by omega)
  have l2 := h.lower_pos 2 (by omega)
  have u2 := h.upper_pos 2 (by omega)
  rcases h1 with h1 | h1
  · obtain ⟨k1, k2, k3⟩ := h.aux h1 h2 h3
    have := k1.corner k2 hℓ h12 h23 (by linarith) (by linarith) (by linarith)
    linarith [h.lower_sum, h.upper_sum, h.lower_pos 4 (by omega), h.upper_pos 0 (by omega),
      h.upper_pos 4 (by omega)]
  · obtain ⟨k1, k2, k3⟩ := h.mirror.aux
      (h1.mirror (by omega) (by omega) (by omega) (by omega))
      (h3.imp (fun h => h.mirror (by omega) (by omega) (by omega) (by omega))
        fun h => h.mirror (by omega) (by omega) (by omega) (by omega))
      (h2.imp (fun h => h.mirror (by omega) (by omega) (by omega) (by omega))
        fun h => h.mirror (by omega) (by omega) (by omega) (by omega))
    have := TypeA.corner (ℓ := ℓ) (X := L) (Y := U) k2 k1 hℓ h12 h23 c1 c3 (by linarith)
    simp only [Nat.sub_zero] at k3
    linarith [h.lower_sum, h.upper_sum, h.upper_pos 0 (by omega), h.lower_pos 0 (by omega),
      h.lower_pos 4 (by omega)]

/-! ### The angles of an actual polyhedron -/

/-- The angles of a triangle that is a face of a tetrahedron are positive. -/
theorem triangle_angles {a b c d : E3} (h : vol a b c d ≠ 0) :
    0 < ∠ b a c ∧ 0 < ∠ a b c ∧ 0 < ∠ a c b ∧ ∠ b a c + ∠ a b c + ∠ a c b = π := by
  have key {x y z : E3} (h : det3 x y z ≠ 0) : 0 < InnerProductGeometry.angle x y := by
    have h1 := angle_lt_angle_add_angle h
    have h2 := angle_lt_angle_add_angle (x := y) (y := x) (z := z) (by
      intro h0; refine h ?_; rw [← neg_eq_zero, ← h0]; simp only [det3]; ring)
    rw [InnerProductGeometry.angle_comm y x] at h2
    linarith
  have hab : b ≠ a := by rintro rfl; exact h (by simp [vol, det3])
  have e := angle_add_angle_add_angle_eq_pi c hab
  refine ⟨key (z := d - a) h, key (z := d - b) ?_, key (z := d - c) ?_, ?_⟩
  · intro h0; refine h ?_; rw [← neg_eq_zero, ← h0]
    simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
  · intro h0; refine h ?_; rw [← h0]
    simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
  · rw [angle_comm b c a, angle_comm c a b] at e
    linarith

/-- The five points `v 0, …, v 4` span a triangular bipyramid whose surface is cut into the two
halves by the cycle `v 0 v 1 v 2 v 3 v 4`. Then the angles satisfy all the relations above. -/
theorem Bistar.halfAngles {ε : ℝ} {v : ℕ → E3} (hv : Bistar 4 ε v) :
    HalfAngles (lowerAngle v) (upperAngle v) := by
  have V0 := hv 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have V1 := hv 0 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have V2 := hv 0 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have V3 := hv 0 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have V4 := hv 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have ne {x : ℝ} (h : 0 < ε * x) : x ≠ 0 := by rintro rfl; simp at h
  -- the vertices of degree four
  have s0 : ∠ (v 1) (v 0) (v 2) + ∠ (v 2) (v 0) (v 3) + ∠ (v 3) (v 0) (v 4) +
      ∠ (v 4) (v 0) (v 1) < 2 * π := angle_sum4_lt V0 V1 V2 V3
  have s2 : ∠ (v 0) (v 2) (v 1) + ∠ (v 1) (v 2) (v 4) + ∠ (v 4) (v 2) (v 3) +
      ∠ (v 3) (v 2) (v 0) < 2 * π := by
    refine angle_sum4_lt (σ := ε) ?_ ?_ ?_ ?_
    · convert V1 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
    · convert V0 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
    · convert V3 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
    · convert V4 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
  have s4 : ∠ (v 0) (v 4) (v 1) + ∠ (v 1) (v 4) (v 2) + ∠ (v 2) (v 4) (v 3) +
      ∠ (v 3) (v 4) (v 0) < 2 * π := by
    refine angle_sum4_lt (σ := -ε) ?_ ?_ ?_ ?_
    · convert V1 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
    · convert V2 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
    · convert V3 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
    · convert V4 using 1; simp only [vol, det3, vsub_eq_sub, PiLp.sub_apply]; ring
  -- the vertices of degree three
  have d1 : det3 (v 0 - v 1) (v 2 - v 1) (v 4 - v 1) ≠ 0 := by
    have : det3 (v 0 - v 1) (v 2 - v 1) (v 4 - v 1) = -vol (v 0) (v 1) (v 2) (v 4) := by
      simp only [vol, det3, PiLp.sub_apply]; ring
    rw [this]; exact neg_ne_zero.2 (ne V1)
  have d3 : det3 (v 4 - v 3) (v 2 - v 3) (v 0 - v 3) ≠ 0 := by
    have : det3 (v 4 - v 3) (v 2 - v 3) (v 0 - v 3) = -vol (v 0) (v 2) (v 3) (v 4) := by
      simp only [vol, det3, PiLp.sub_apply]; ring
    rw [this]; exact neg_ne_zero.2 (ne V3)
  have s1 : ∠ (v 0) (v 1) (v 2) + ∠ (v 2) (v 1) (v 4) + ∠ (v 4) (v 1) (v 0) < 2 * π :=
    angle_sum3_lt d1
  have s3 : ∠ (v 4) (v 3) (v 2) + ∠ (v 2) (v 3) (v 0) + ∠ (v 0) (v 3) (v 4) < 2 * π :=
    angle_sum3_lt d3
  -- the triangle inequality for angles at `v 1`, `v 3` and `v 2`
  have t1 : ∠ (v 0) (v 1) (v 4) < ∠ (v 0) (v 1) (v 2) + ∠ (v 2) (v 1) (v 4) :=
    angle_lt_angle_add_angle d1
  have t3 : ∠ (v 4) (v 3) (v 0) < ∠ (v 4) (v 3) (v 2) + ∠ (v 2) (v 3) (v 0) :=
    angle_lt_angle_add_angle d3
  have t4 := angle_le_angle_add_angle (v 2) (v 4) (v 1) (v 3)
  have t5 := angle_le_angle_add_angle (v 2) (v 1) (v 0) (v 3)
  have t6 := angle_le_angle_add_angle (v 2) (v 0) (v 3) (v 1)
  have t7 := angle_le_angle_add_angle (v 2) (v 3) (v 4) (v 1)
  -- the angles in the six faces
  obtain ⟨a1, a2, a3, a4⟩ := triangle_angles (ne V0)
  obtain ⟨b1, b2, b3, b4⟩ := triangle_angles (ne V3)
  obtain ⟨c1, c2, c3, c4⟩ := triangle_angles (a := v 0) (b := v 3) (c := v 4) (d := v 2) (by
    have : vol (v 0) (v 3) (v 4) (v 2) = vol (v 0) (v 2) (v 3) (v 4) := by
      simp only [vol, det3, PiLp.sub_apply]; ring
    rw [this]; exact ne V3)
  obtain ⟨d1, d2, d3, d4⟩ := triangle_angles (a := v 0) (b := v 1) (c := v 4) (d := v 2) (by
    rw [vol_third]; exact neg_ne_zero.2 (ne V1))
  obtain ⟨e1, e2, e3, e4⟩ := triangle_angles (a := v 1) (b := v 2) (c := v 4) (d := v 3) (by
    rw [vol_third]; exact neg_ne_zero.2 (ne V4))
  obtain ⟨f1, f2, f3, f4⟩ := triangle_angles (a := v 2) (b := v 3) (c := v 4) (d := v 1) (by
    have : vol (v 2) (v 3) (v 4) (v 1) = -vol (v 1) (v 2) (v 3) (v 4) := by
      simp only [vol, det3, PiLp.sub_apply]; ring
    rw [this]; exact neg_ne_zero.2 (ne V4))
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  all_goals try interval_cases i
  all_goals
    simp only [lowerAngle, upperAngle, angle_comm (v 4) (v 0) (v 1), angle_comm (v 4) (v 2) (v 3),
      angle_comm (v 3) (v 4) (v 0), angle_comm (v 3) (v 2) (v 0), angle_comm (v 4) (v 1) (v 0),
      angle_comm (v 4) (v 3) (v 2), angle_comm (v 2) (v 3) (v 0), angle_comm (v 4) (v 3) (v 0),
      angle_comm (v 4) (v 1) (v 2), angle_comm (v 4) (v 2) (v 1), angle_comm (v 1) (v 2) (v 0),
      angle_comm (v 3) (v 2) (v 1)] at *
    linarith

/-- For the three hinges `v 0 v 4`, `v 0 v 1`, `v 3 v 4`, for which the six faces form a chain, the
two halves of a triangular bipyramid cannot all enclose a hole. -/
theorem Bistar.no_three_holes {ε : ℝ} {v : ℕ → E3} (hv : Bistar 4 ε v) :
    let Hole := IsHole (fun i j => dist (v i) (v j)) (lowerAngle v) (upperAngle v)
    ¬((Hole 0 1 2 3 ∨ Hole 4 3 2 1) ∧ (Hole 0 4 3 2 ∨ Hole 1 2 3 4) ∧
      (Hole 4 0 1 2 ∨ Hole 3 2 1 0)) := by
  rintro Hole ⟨h1, h2, h3⟩
  refine hv.halfAngles.no_three_holes (fun i j => dist_comm _ _) ?_ ?_ h1 h2 h3
  · refine dist_pos.2 fun h => ?_
    have h4 := hv 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 : vol (v 0) (v 2) (v 2) (v 3) = 0 := by simp only [vol, det3]; ring
    rw [h, h5, mul_zero] at h4
    exact lt_irrefl _ h4
  · refine dist_pos.2 fun h => ?_
    have h4 := hv 0 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 : vol (v 0) (v 3) (v 3) (v 4) = 0 := by simp only [vol, det3]; ring
    rw [h, h5, mul_zero] at h4
    exact lt_irrefl _ h4

end CyclicUnfolding
