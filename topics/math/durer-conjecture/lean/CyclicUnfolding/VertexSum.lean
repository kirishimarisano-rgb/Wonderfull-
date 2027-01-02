module

public import CyclicUnfolding.Bridge

/-!
# The face angles at a vertex of a convex polyhedron with five vertices

`angle_sum3_lt` and `angle_sum4_lt`: the face angles of a convex cone with three or four edges add
up to less than `2 * π`. `Bistar.curv_pos` applies this to the five vertices of a triangular
bipyramid.
-/

@[expose] public section

open Real InnerProductGeometry

namespace CyclicUnfolding

/-- The triangle inequality for angles is strict for linearly independent vectors. -/
theorem angle_lt_angle_add_angle {x y z : E3} (h : det3 x y z ≠ 0) :
    angle x z < angle x y + angle y z := by
  obtain ⟨hx, hy, hz⟩ := ne_zero_of_det3 h
  refine lt_of_le_of_ne (angle_le_angle_add_angle x y z) fun he => h ?_
  rcases (angle_eq_angle_add_angle_iff hy).1 he with h1 | h1
  · obtain ⟨_, r, _, rfl⟩ := angle_eq_pi_iff.1 h1
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h1
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, NNReal.smul_def, smul_eq_mul]; ring

theorem det3_neg_mid (x y z : E3) : det3 y (-x) z = det3 x y z := by
  simp only [det3, PiLp.neg_apply]; ring

/-- The face angles of a convex cone with three edges. -/
theorem angle_sum3_lt {x y z : E3} (h : det3 x y z ≠ 0) :
    angle x y + angle y z + angle z x < 2 * π := by
  have h1 := angle_lt_angle_add_angle (x := y) (y := -x) (z := z) (by rwa [det3_neg_mid])
  rw [angle_neg_right, angle_neg_left, angle_comm y x, angle_comm x z] at h1
  linarith

/-- The face angles of a convex cone with four edges, in cyclic order. -/
theorem angle_sum4_lt {x y z t : E3} {σ : ℝ} (h1 : 0 < σ * det3 x y z) (h2 : 0 < σ * det3 x y t)
    (h3 : 0 < σ * det3 x z t) (h4 : 0 < σ * det3 y z t) :
    angle x y + angle y z + angle z t + angle t x < 2 * π := by
  have hσ : σ ≠ 0 := by rintro rfl; simp at h1
  have n1 : det3 x y z ≠ 0 := by intro h; simp [h] at h1
  have n2 : det3 x y t ≠ 0 := by intro h; simp [h] at h2
  obtain ⟨hx, hy, hz⟩ := ne_zero_of_det3 n1
  obtain ⟨-, -, ht⟩ := ne_zero_of_det3 n2
  -- `p = (yzt) • (-x) + (xyz) • t`, and `(xyt) • z = (xzt) • y + p`
  set p : E3 := (σ * det3 y z t) • (-x) + (σ * det3 x y z) • t with hp
  have hz' : (σ * det3 x y t) • z = (σ * det3 x z t) • y + (1 : ℝ) • p := by
    have := cramer x y t z
    have h5 : σ • (det3 x y t • z) =
      σ • (det3 z y t • x + det3 x z t • y + det3 x y z • t) := by rw [this]
    have h6 : det3 z y t = -det3 y z t := by simp only [det3]; ring
    rw [hp, mul_smul, h5, h6]
    module
  have np : det3 y (-x) p ≠ 0 := by
    have : det3 y (-x) p = σ * det3 x y z * det3 x y t := by
      rw [hp]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero h1.ne' n2
  have p0 := (ne_zero_of_det3 np).2.2
  have e1 : angle y z + angle z p = angle y p := by
    have := angle_add_eq_of_between (u := y) (v := (σ * det3 x y t) • z) (w := p) h3.le
      zero_le_one (smul_ne_zero h2.ne' hz) hz'
    rwa [angle_smul_right_of_pos _ _ h2, angle_smul_left_of_pos _ _ h2] at this
  have e2 : angle (-x) p + angle p t = angle (-x) t :=
    angle_add_eq_of_between h4.le h1.le p0 hp
  have i1 := angle_lt_angle_add_angle np
  have i2 := angle_le_angle_add_angle z p t
  rw [angle_neg_right, angle_comm y x] at i1
  rw [angle_neg_left x t, angle_comm x t] at e2
  linarith

end CyclicUnfolding
