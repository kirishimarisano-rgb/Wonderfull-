module

public import CyclicUnfolding.Net
public import CyclicUnfolding.Facets

/-!
# The moment-curve unfolding theorem

Every three-dimensional cyclic polytope unfolds to a simple net when it is cut along the path of
its vertices in the order of the moment curve.
-/

@[expose] public section

open Real
open scoped EuclideanGeometry

namespace CyclicUnfolding

theorem pol_zero_left (θ : ℝ) : pol 0 θ = 0 := by
  apply Complex.ext <;> simp [pol]

theorem norm_pol (r θ : ℝ) : ‖pol r θ‖ = |r| := by
  have h := dist_pol r 0 θ 0
  rw [pol_zero_left, dist_zero_right] at h
  rw [← abs_norm]
  exact (mul_self_eq_mul_self_iff.1 (by linarith : ‖pol r θ‖ * ‖pol r θ‖ = r * r)).elim
    (fun h => by rw [h]) (fun h => by rw [h, abs_neg])

theorem γ_ne {x y : ℝ} (h : x ≠ y) : γ x ≠ γ y := fun h' =>
  h (by simpa [γ] using congrArg (fun v : E3 => v 0) h')

section
variable (n : ℕ) (t : ℕ → ℝ)

/-- Direction of the vertex `i` in the lower fan. -/
noncomputable def α (i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i n, ∠ (γ (t j)) (γ (t 0)) (γ (t (j + 1)))

/-- Direction of the vertex `i` in the upper fan, seen from the vertex `n`. -/
noncomputable def β (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, ∠ (γ (t j)) (γ (t n)) (γ (t (j + 1)))

/-- Planar position of the vertex `i` in the lower fan. -/
noncomputable def netP (i : ℕ) : ℂ := pol (dist (γ (t 0)) (γ (t i))) (α n t i)

/-- Planar position of the vertex `i` in the upper fan. -/
noncomputable def netQ (i : ℕ) : ℂ :=
  pol (dist (γ (t 0)) (γ (t n))) 0 + pol (-dist (γ (t n)) (γ (t i))) (β n t i)

end

variable {n : ℕ} {t : ℕ → ℝ}

theorem α_sub {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    α n t i - α n t j = ∑ k ∈ Finset.Ico i j, ∠ (γ (t k)) (γ (t 0)) (γ (t (k + 1))) := by
  unfold α; rw [← Finset.sum_Ico_consecutive _ hij hj]; ring

theorem β_sub {i j : ℕ} (hij : i ≤ j) :
    β n t j - β n t i = ∑ k ∈ Finset.Ico i j, ∠ (γ (t k)) (γ (t n)) (γ (t (k + 1))) := by
  unfold β; rw [Finset.sum_Ico_eq_sub _ hij]

theorem α_last : α n t n = 0 := by simp [α]

theorem β_zero : β n t 0 = 0 := by simp [β]

theorem t_ne (ht : StrictMonoOn t (Set.Iic n)) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : i ≠ j) :
    t i ≠ t j := fun h' => h (ht.injOn (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj) h')

theorem lower_step_pos (ht : StrictMonoOn t (Set.Iic n)) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) :
    0 < ∠ (γ (t k)) (γ (t 0)) (γ (t (k + 1))) := by
  have hlt {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) : t 0 < t j :=
    ht (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 hjn) hj
  rw [angle_γ_lower (hlt h1 h2.le) (hlt (by omega) h2)]
  exact angle_w_pos (t_ne ht h2.le h2 (by omega))

theorem upper_step_pos (ht : StrictMonoOn t (Set.Iic n)) {k : ℕ} (h : k + 1 < n) :
    0 < ∠ (γ (t k)) (γ (t n)) (γ (t (k + 1))) := by
  have hlt {j : ℕ} (hjn : j < n) : t j < t n :=
    ht (Set.mem_Iic.2 hjn.le) (Set.mem_Iic.2 le_rfl) hjn
  rw [angle_γ_upper (hlt (by omega)) (hlt h)]
  exact angle_w_pos (fun h' => t_ne ht (by omega) (by omega) (by omega) (neg_injective h'))

theorem sin_α_pos (ht : StrictMonoOn t (Set.Iic n)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) : 0 < sin (α n t i - α n t j) := by
  apply sin_pos_of_pos_of_lt_pi
  · rw [α_sub hij.le hj]
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_Ico.2 hij)
    rw [Finset.mem_Ico] at hk
    exact lower_step_pos ht (by omega) (by omega)
  · have h1 : α n t i < π := lower_sum_lt_pi ht hi (by omega)
    have h2 : 0 ≤ α n t j := Finset.sum_nonneg fun k _ => EuclideanGeometry.angle_nonneg _ _ _
    linarith

theorem sin_β_pos (ht : StrictMonoOn t (Set.Iic n)) {i j : ℕ} (hij : i < j) (hj : j < n) :
    0 < sin (β n t j - β n t i) := by
  apply sin_pos_of_pos_of_lt_pi
  · rw [β_sub hij.le]
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_Ico.2 hij)
    rw [Finset.mem_Ico] at hk
    exact upper_step_pos ht (by omega)
  · have h1 : β n t j < π := upper_sum_lt_pi ht hj
    have h2 : 0 ≤ β n t i := Finset.sum_nonneg fun k _ => EuclideanGeometry.angle_nonneg _ _ _
    linarith

theorem netP_zero : netP n t 0 = 0 := by unfold netP; rw [dist_self, pol_zero_left]

theorem netP_last : netP n t n = pol (dist (γ (t 0)) (γ (t n))) 0 := by unfold netP; rw [α_last]

theorem netQ_last : netQ n t n = pol (dist (γ (t 0)) (γ (t n))) 0 := by
  unfold netQ; rw [dist_self, neg_zero, pol_zero_left, add_zero]

theorem netQ_zero : netQ n t 0 = 0 := by
  unfold netQ; rw [β_zero, dist_comm (γ (t n))]
  apply Complex.ext <;> simp [pol]

theorem netQ_sub (i : ℕ) :
    netQ n t i - netQ n t n = pol (-1 * dist (γ (t n)) (γ (t i))) (β n t i) := by
  rw [netQ_last]; unfold netQ; rw [add_sub_cancel_left, neg_one_mul]

/-- Equal sides and equal included angle give an equal third side. -/
theorem dist_pol_eq {x y z : E3} {a b σ : ℝ} (hσ : σ * σ = 1) (h : cos (a - b) = cos (∠ x y z)) :
    dist (pol (σ * dist y x) a) (pol (σ * dist y z) b) = dist x z := by
  have h1 := dist_pol (σ * dist y x) (σ * dist y z) a b
  have h2 := EuclideanGeometry.law_cos x y z
  rw [dist_comm x y, dist_comm z y] at h2
  refine (mul_self_inj dist_nonneg dist_nonneg).1 ?_
  rw [h1, h2, h]
  linear_combination (dist y x * dist y x + dist y z * dist y z -
    2 * dist y x * dist y z * cos (∠ x y z)) * hσ

/-- The layout `netP`, `netQ` is a simple net. -/
theorem isSimpleNet (hn : 2 ≤ n) (ht : StrictMonoOn t (Set.Iic n)) :
    IsSimpleNet n t (netP n t) (netQ n t) := by
  have posP {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : 0 < dist (γ (t 0)) (γ (t i)) :=
    dist_pos.2 (γ_ne (t_ne ht (Nat.zero_le _) h2 (by omega)))
  have posQ {i : ℕ} (h : i < n) : 0 < dist (γ (t n)) (γ (t i)) :=
    dist_pos.2 (γ_ne (t_ne ht le_rfl h.le (by omega)))
  have imP (i : ℕ) : (netP n t i).im = dist (γ (t 0)) (γ (t i)) * sin (α n t i) := rfl
  have imQ (i : ℕ) : (netQ n t i - netQ n t n).im =
      -(dist (γ (t n)) (γ (t i)) * sin (β n t i)) := by rw [netQ_sub]; simp [pol]
  have imD : (netQ n t n).im = 0 := by rw [netQ_last]; simp [pol]
  have imP_pos {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : 0 < (netP n t i).im := by
    have := sin_α_pos ht h1 h2 le_rfl
    rw [α_last, sub_zero] at this
    rw [imP]; exact mul_pos (posP h1 h2.le) this
  have imP_last : (netP n t n).im = 0 := by rw [imP, α_last, sin_zero, mul_zero]
  have imQ_neg {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : (netQ n t i - netQ n t n).im < 0 := by
    have := sin_β_pos ht h1 h2
    rw [β_zero, sub_zero] at this
    rw [imQ]; exact neg_neg_of_pos (mul_pos (posQ h2) this)
  have imQ_zero : (netQ n t 0 - netQ n t n).im = 0 := by rw [imQ, β_zero, sin_zero]; simp
  have glast : netP n t n = netQ n t n := by rw [netP_last, netQ_last]
  have gzero : netP n t 0 = netQ n t 0 := by rw [netP_zero, netQ_zero]
  refine ⟨gzero, glast, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have d (k : ℕ) : dist (netP n t 0) (netP n t k) = dist (γ (t 0)) (γ (t k)) := by
      rw [netP_zero, dist_zero_left]; unfold netP; rw [norm_pol, abs_of_nonneg dist_nonneg]
    refine ⟨d i, d (i + 1), ?_⟩
    have := dist_pol_eq (x := γ (t i)) (y := γ (t 0)) (z := γ (t (i + 1))) (a := α n t i)
      (b := α n t (i + 1)) (σ := 1) (by norm_num)
      (by rw [α_sub (Nat.le_succ i) h2, Nat.Ico_succ_singleton, Finset.sum_singleton])
    rwa [one_mul, one_mul] at this
  · intro i h
    have d (k : ℕ) : dist (netQ n t n) (netQ n t k) = dist (γ (t n)) (γ (t k)) := by
      rw [dist_comm, dist_eq_norm, netQ_sub, norm_pol, neg_one_mul, abs_neg,
        abs_of_nonneg dist_nonneg]
    refine ⟨d i, d (i + 1), ?_⟩
    have := dist_pol_eq (x := γ (t i)) (y := γ (t n)) (z := γ (t (i + 1))) (a := β n t i)
      (b := β n t (i + 1)) (σ := -1) (by norm_num)
      (by rw [← neg_sub, cos_neg, β_sub (Nat.le_succ i), Nat.Ico_succ_singleton,
        Finset.sum_singleton])
    rwa [← netQ_sub, ← netQ_sub, dist_sub_right] at this
  · intro i j hi hij hj
    exact fan_inter (O := netP n t 0) (F := netP n t) (r := fun k => dist (γ (t 0)) (γ (t k)))
      (θ := α n t) (σ := 1) (m := 1) (M := n)
      (fun k => by rw [netP_zero, sub_zero, one_mul]; rfl) (fun k h1 h2 => posP h1 h2)
      (fun a b h1 h2 h3 => by rw [one_mul]; exact sin_α_pos ht h1 h2 h3) hi hij hj
  · intro i j hij hj
    exact fan_inter (O := netQ n t n) (F := netQ n t) (r := fun k => dist (γ (t n)) (γ (t k)))
      (θ := β n t) (σ := -1) (m := 0) (M := n - 1) netQ_sub (fun k _ h2 => posQ (by omega))
      (fun a b _ h2 h3 => by
        rw [neg_one_mul, ← sin_neg, neg_sub]; exact sin_β_pos ht h2 (by omega))
      (Nat.zero_le _) hij (by omega)
  · intro i j hi hin hj
    have hP0 : netP n t 0 = 0 := netP_zero
    have hD : netQ n t n ≠ 0 := by
      rw [netQ_last]; intro h
      have := congrArg norm h
      rw [norm_pol, norm_zero, abs_of_nonneg dist_nonneg] at this
      exact (posP (by omega) le_rfl).ne' this
    -- a common point has height `0`, which removes all vertices off the line
    have main {p : ℂ} (h1 : p ∈ tri (netP n t 0) (netP n t i) (netP n t (i + 1)))
        (h2 : p ∈ tri (netQ n t n) (netQ n t j) (netQ n t (j + 1))) :
        (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ p = y • netP n t (i + 1) ∧ (i + 1 ≠ n → y = 0)) ∧
        (∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ p = netQ n t n + x • (netQ n t j - netQ n t n) ∧
          (j ≠ 0 → x = 0)) := by
      obtain ⟨x, y, hx, hy, hxy, hp⟩ := mem_tri.1 h1
      obtain ⟨z, u, hz, hu, hzu, hp'⟩ := mem_tri.1 h2
      rw [hP0, sub_zero, sub_zero, zero_add] at hp
      have im1 : p.im = x * (netP n t i).im + y * (netP n t (i + 1)).im := by
        rw [hp]; simp
      have im2 : p.im = z * (netQ n t j - netQ n t n).im +
          u * (netQ n t (j + 1) - netQ n t n).im := by
        rw [hp', Complex.add_im, Complex.add_im, imD]
        simp only [Complex.real_smul, Complex.im_ofReal_mul]; ring
      have a1 := imP_pos hi hin
      have a2 : 0 ≤ (netP n t (i + 1)).im := by
        rcases (show i + 1 = n ∨ i + 1 < n by omega) with h | h
        · rw [h, imP_last]
        · exact (imP_pos (by omega) h).le
      have b1 := imQ_neg (show 1 ≤ j + 1 by omega) hj
      have b2 : (netQ n t j - netQ n t n).im ≤ 0 := by
        rcases (show j = 0 ∨ 1 ≤ j by omega) with h | h
        · rw [h, imQ_zero]
        · exact (imQ_neg h (by omega)).le
      have q1 := mul_nonneg hx a1.le
      have q2 := mul_nonneg hy a2
      have q3 := mul_nonneg hz (neg_nonneg.2 b2)
      have q4 := mul_nonneg hu (neg_nonneg.2 b1.le)
      have hx0 : x = 0 := (mul_eq_zero.1 (by linarith : x * (netP n t i).im = 0)).resolve_right
        a1.ne'
      have hu0 : u = 0 := (mul_eq_zero.1
        (by linarith : u * (netQ n t (j + 1) - netQ n t n).im = 0)).resolve_right b1.ne
      refine ⟨⟨y, hy, by linarith, by rw [hp, hx0, zero_smul, zero_add], fun h => ?_⟩,
        ⟨z, hz, by linarith, by rw [hp', hu0, zero_smul, add_zero], fun h => ?_⟩⟩
      · exact (mul_eq_zero.1 (by linarith : y * (netP n t (i + 1)).im = 0)).resolve_right
          (imP_pos (by omega) (by omega)).ne'
      · exact (mul_eq_zero.1 (by linarith : z * (netQ n t j - netQ n t n).im = 0)).resolve_right
          (imQ_neg (by omega) (by omega)).ne
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨y, hy, hy1, hp, hy0⟩, ⟨x, hx, hx1, hp', hx0⟩⟩ := main h1 h2
      split_ifs with c1 c2 c2
      · rw [mem_seg]; exact ⟨y, hy, hy1, by rw [hp, c1, hP0, sub_zero, zero_add]⟩
      · rw [Set.mem_singleton_iff, hp', hx0 c2, zero_smul, add_zero, glast]
      · rw [Set.mem_singleton_iff, hp, hy0 c1, zero_smul, hP0]
      · refine hD ?_
        rw [hx0 c2, zero_smul, add_zero] at hp'
        rw [← hp', hp, hy0 c1, zero_smul]
    · split_ifs with c1 c2 c2
      · subst c2
        intro h
        obtain ⟨x, hx, hx1, rfl⟩ := mem_seg.1 h
        rw [c1]
        refine ⟨mem_tri.2 ⟨0, x, le_rfl, hx, by linarith, by simp⟩,
          mem_tri.2 ⟨1 - x, 0, by linarith, le_rfl, by linarith, ?_⟩⟩
        rw [← gzero, ← glast]; simp only [Complex.real_smul]; push_cast; ring
      · intro h
        rw [Set.mem_singleton_iff] at h
        rw [h, c1]
        exact ⟨mem_tri.2 ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩,
          mem_tri.2 ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp [glast]⟩⟩
      · subst c2
        intro h
        rw [Set.mem_singleton_iff] at h
        rw [h]
        exact ⟨mem_tri.2 ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩,
          mem_tri.2 ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp [gzero]⟩⟩
      · intro h; exact absurd h (Set.notMem_empty p)

/-- **The moment-curve unfolding theorem.**

Let `n ≥ 3` and `t 0 < t 1 < … < t n`. Consider the cyclic polytope with the `n + 1` vertices
`γ (t 0), …, γ (t n)` on the moment curve `γ s = (s, s², s³)`.

* Its facets are exactly the triangles `0, i, i + 1` and `i, i + 1, n`.
* Cutting along the path `γ (t 0), γ (t 1), …, γ (t n)` unfolds these facets to a simple net. -/
theorem moment_curve_unfolding (hn : 3 ≤ n) (ht : StrictMonoOn t (Set.Iic n)) :
    (∀ i j k, i < j → j < k → k ≤ n →
      (IsFacet n t i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
    ∃ P Q : ℕ → ℂ, IsSimpleNet n t P Q :=
  ⟨fun _ _ _ h1 h2 h3 => isFacet_iff hn ht h1 h2 h3, _, _, isSimpleNet (by omega) ht⟩

end CyclicUnfolding
