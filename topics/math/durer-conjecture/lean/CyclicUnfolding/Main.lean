module

public import CyclicUnfolding.Fan
public import CyclicUnfolding.Unfold

/-!
# The moment-curve unfolding theorem

Every three-dimensional cyclic polytope unfolds to a simple net when it is cut along the path of
its vertices in the order of the moment curve.
-/

@[expose] public section

open Real

namespace CyclicUnfolding

/-- The Vandermonde determinant. -/
theorem vol_γ (a b c d : ℝ) : vol (γ a) (γ b) (γ c) (γ d) =
    (b - a) * (c - a) * (d - a) * ((c - b) * (d - b) * (d - c)) := by
  simp [vol, det3, γ]; ring

/-- No plane contains four points of the moment curve. -/
theorem not_coplanar (f : E3 →ₗ[ℝ] ℝ) (hf : f ≠ 0) {m x y z s : ℝ} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hsx : s ≠ x) (hsy : s ≠ y) (hsz : s ≠ z)
    (hx : f (γ x) = m) (hy : f (γ y) = m) (hz : f (γ z) = m) : f (γ s) ≠ m := by
  refine not_coplanar_of_vol f hf ?_ hx hy hz
  rw [vol_γ]
  simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
  exact ⟨⟨⟨hxy.symm, hxz.symm⟩, hsx⟩, ⟨hyz.symm, hsy⟩, hsz⟩

variable {n : ℕ} {t : ℕ → ℝ}

theorem alternating_γ (ht : StrictMonoOn t (Set.Iic n)) : Alternating n 1 (fun i => γ (t i)) := by
  intro i j k l hij hjk hkl hl
  have h1 := ht (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hij
  have h2 := ht (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hjk
  have h3 := ht (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hl) hkl
  rw [one_mul, vol_γ]
  have a1 : 0 < t j - t i := by linarith
  have a2 : 0 < t k - t i := by linarith
  have a3 : 0 < t l - t i := by linarith
  have a4 : 0 < t k - t j := by linarith
  have a5 : 0 < t l - t j := by linarith
  have a6 : 0 < t l - t k := by linarith
  positivity

/-- **The moment-curve unfolding theorem** (Theorem 1 of the paper).

Let `n ≥ 3` and `t 0 < t 1 < … < t n`. Consider the cyclic polytope with the `n + 1` vertices
`γ (t 0), …, γ (t n)` on the moment curve `γ s = (s, s², s³)`.

* Its facets are exactly the triangles `0, i, i + 1` and `i, i + 1, n`.
* Its surface is the union of these triangles.
* Cutting along the path `γ (t 0), γ (t 1), …, γ (t n)` unfolds these facets to a simple net. -/
theorem moment_curve_unfolding (hn : 3 ≤ n) (ht : StrictMonoOn t (Set.Iic n)) :
    (∀ i j k, i < j → j < k → k ≤ n →
      (IsFacet n (fun i => γ (t i)) i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
    frontier (convexHull ℝ ((fun i => γ (t i)) '' Set.Iic n)) = fans n (fun i => γ (t i)) ∧
    ∃ P Q : ℕ → ℂ, IsSimpleNet n (fun i => γ (t i)) P Q :=
  unfolding_of_alternating hn (alternating_γ ht) (lower_fan_angle_lt_pi ht)
    (upper_fan_angle_lt_pi ht)

end CyclicUnfolding
