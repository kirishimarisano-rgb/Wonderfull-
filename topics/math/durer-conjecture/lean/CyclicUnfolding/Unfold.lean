module

public import CyclicUnfolding.Net
public import CyclicUnfolding.Boundary

/-!
# The unfolding theorem for alternating point sequences

If all ordered quadruples of `v 0, …, v n` have the same orientation and both fan angles are less
than `π`, then cutting along the path `v 0, v 1, …, v n` unfolds the polytope to a simple net.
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

section
variable (n : ℕ) (v : ℕ → E3)

/-- Direction of the vertex `i` in the lower fan. -/
noncomputable def α (i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i n, ∠ (v j) (v 0) (v (j + 1))

/-- Direction of the vertex `i` in the upper fan, seen from the vertex `n`. -/
noncomputable def β (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, ∠ (v j) (v n) (v (j + 1))

/-- Planar position of the vertex `i` in the lower fan. -/
noncomputable def netP (i : ℕ) : ℂ := pol (dist (v 0) (v i)) (α n v i)

/-- Planar position of the vertex `i` in the upper fan. -/
noncomputable def netQ (i : ℕ) : ℂ :=
  pol (dist (v 0) (v n)) 0 + pol (-dist (v n) (v i)) (β n v i)

end

variable {n : ℕ} {v : ℕ → E3}

theorem α_sub {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    α n v i - α n v j = ∑ k ∈ Finset.Ico i j, ∠ (v k) (v 0) (v (k + 1)) := by
  unfold α; rw [← Finset.sum_Ico_consecutive _ hij hj]; ring

theorem β_sub {i j : ℕ} (hij : i ≤ j) :
    β n v j - β n v i = ∑ k ∈ Finset.Ico i j, ∠ (v k) (v n) (v (k + 1)) := by
  unfold β; rw [Finset.sum_Ico_eq_sub _ hij]

theorem α_last : α n v n = 0 := by simp [α]

theorem β_zero : β n v 0 = 0 := by simp [β]

/-- What the layout needs to know about the vertices: they are distinct, no triangle of the two fans
is degenerate, and both fan angles are less than `π`. -/
structure GoodFans (n : ℕ) (v : ℕ → E3) : Prop where
  ne : ∀ {i j : ℕ}, i ≤ n → j ≤ n → i ≠ j → v i ≠ v j
  lower_pos : ∀ {k : ℕ}, 1 ≤ k → k < n → 0 < ∠ (v k) (v 0) (v (k + 1))
  upper_pos : ∀ {k : ℕ}, k + 1 < n → 0 < ∠ (v k) (v n) (v (k + 1))
  lower_lt : ∑ j ∈ Finset.Ico 1 n, ∠ (v j) (v 0) (v (j + 1)) < π
  upper_lt : ∑ j ∈ Finset.range (n - 1), ∠ (v j) (v n) (v (j + 1)) < π

theorem sin_α_pos (ht : GoodFans n v) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) : 0 < sin (α n v i - α n v j) := by
  apply sin_pos_of_pos_of_lt_pi
  · rw [α_sub hij.le hj]
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_Ico.2 hij)
    rw [Finset.mem_Ico] at hk
    exact ht.lower_pos (by omega) (by omega)
  · have h1 : α n v i < π := lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico hi le_rfl) fun _ _ _ => EuclideanGeometry.angle_nonneg _ _ _)
      ht.lower_lt
    have h2 : 0 ≤ α n v j := Finset.sum_nonneg fun k _ => EuclideanGeometry.angle_nonneg _ _ _
    linarith

theorem sin_β_pos (ht : GoodFans n v) {i j : ℕ} (hij : i < j) (hj : j < n) :
    0 < sin (β n v j - β n v i) := by
  apply sin_pos_of_pos_of_lt_pi
  · rw [β_sub hij.le]
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_Ico.2 hij)
    rw [Finset.mem_Ico] at hk
    exact ht.upper_pos (by omega)
  · have h1 : β n v j < π := lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) fun _ _ _ => EuclideanGeometry.angle_nonneg _ _ _)
      ht.upper_lt
    have h2 : 0 ≤ β n v i := Finset.sum_nonneg fun k _ => EuclideanGeometry.angle_nonneg _ _ _
    linarith

theorem netP_zero : netP n v 0 = 0 := by unfold netP; rw [dist_self, pol_zero_left]

theorem netP_last : netP n v n = pol (dist (v 0) (v n)) 0 := by unfold netP; rw [α_last]

theorem netQ_last : netQ n v n = pol (dist (v 0) (v n)) 0 := by
  unfold netQ; rw [dist_self, neg_zero, pol_zero_left, add_zero]

theorem netQ_zero : netQ n v 0 = 0 := by
  unfold netQ; rw [β_zero, dist_comm (v n)]
  apply Complex.ext <;> simp [pol]

theorem netQ_sub (i : ℕ) :
    netQ n v i - netQ n v n = pol (-1 * dist (v n) (v i)) (β n v i) := by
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
theorem isSimpleNet (hn : 2 ≤ n) (ht : GoodFans n v) :
    IsSimpleNet n v (netP n v) (netQ n v) := by
  have posP {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : 0 < dist (v 0) (v i) :=
    dist_pos.2 (ht.ne (Nat.zero_le _) h2 (by omega))
  have posQ {i : ℕ} (h : i < n) : 0 < dist (v n) (v i) :=
    dist_pos.2 (ht.ne le_rfl h.le (by omega))
  have imP (i : ℕ) : (netP n v i).im = dist (v 0) (v i) * sin (α n v i) := rfl
  have imQ (i : ℕ) : (netQ n v i - netQ n v n).im =
      -(dist (v n) (v i) * sin (β n v i)) := by rw [netQ_sub]; simp [pol]
  have imD : (netQ n v n).im = 0 := by rw [netQ_last]; simp [pol]
  have imP_pos {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : 0 < (netP n v i).im := by
    have := sin_α_pos ht h1 h2 le_rfl
    rw [α_last, sub_zero] at this
    rw [imP]; exact mul_pos (posP h1 h2.le) this
  have imP_last : (netP n v n).im = 0 := by rw [imP, α_last, sin_zero, mul_zero]
  have imQ_neg {i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : (netQ n v i - netQ n v n).im < 0 := by
    have := sin_β_pos ht h1 h2
    rw [β_zero, sub_zero] at this
    rw [imQ]; exact neg_neg_of_pos (mul_pos (posQ h2) this)
  have imQ_zero : (netQ n v 0 - netQ n v n).im = 0 := by rw [imQ, β_zero, sin_zero]; simp
  have glast : netP n v n = netQ n v n := by rw [netP_last, netQ_last]
  have gzero : netP n v 0 = netQ n v 0 := by rw [netP_zero, netQ_zero]
  refine ⟨gzero, glast, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have d (k : ℕ) : dist (netP n v 0) (netP n v k) = dist (v 0) (v k) := by
      rw [netP_zero, dist_zero_left]; unfold netP; rw [norm_pol, abs_of_nonneg dist_nonneg]
    refine ⟨d i, d (i + 1), ?_⟩
    have := dist_pol_eq (x := v i) (y := v 0) (z := v (i + 1)) (a := α n v i)
      (b := α n v (i + 1)) (σ := 1) (by norm_num)
      (by rw [α_sub (Nat.le_succ i) h2, Nat.Ico_succ_singleton, Finset.sum_singleton])
    rwa [one_mul, one_mul] at this
  · intro i h
    have d (k : ℕ) : dist (netQ n v n) (netQ n v k) = dist (v n) (v k) := by
      rw [dist_comm, dist_eq_norm, netQ_sub, norm_pol, neg_one_mul, abs_neg,
        abs_of_nonneg dist_nonneg]
    refine ⟨d i, d (i + 1), ?_⟩
    have := dist_pol_eq (x := v i) (y := v n) (z := v (i + 1)) (a := β n v i)
      (b := β n v (i + 1)) (σ := -1) (by norm_num)
      (by rw [← neg_sub, cos_neg, β_sub (Nat.le_succ i), Nat.Ico_succ_singleton,
        Finset.sum_singleton])
    rwa [← netQ_sub, ← netQ_sub, dist_sub_right] at this
  · intro i j hi hij hj
    exact fan_inter (O := netP n v 0) (F := netP n v) (r := fun k => dist (v 0) (v k))
      (θ := α n v) (σ := 1) (m := 1) (M := n)
      (fun k => by rw [netP_zero, sub_zero, one_mul]; rfl) (fun k h1 h2 => posP h1 h2)
      (fun a b h1 h2 h3 => by rw [one_mul]; exact sin_α_pos ht h1 h2 h3) hi hij hj
  · intro i j hij hj
    exact fan_inter (O := netQ n v n) (F := netQ n v) (r := fun k => dist (v n) (v k))
      (θ := β n v) (σ := -1) (m := 0) (M := n - 1) netQ_sub (fun k _ h2 => posQ (by omega))
      (fun a b _ h2 h3 => by
        rw [neg_one_mul, ← sin_neg, neg_sub]; exact sin_β_pos ht h2 (by omega))
      (Nat.zero_le _) hij (by omega)
  · intro i j hi hin hj
    have hP0 : netP n v 0 = 0 := netP_zero
    have hD : netQ n v n ≠ 0 := by
      rw [netQ_last]; intro h
      have := congrArg norm h
      rw [norm_pol, norm_zero, abs_of_nonneg dist_nonneg] at this
      exact (posP (by omega) le_rfl).ne' this
    -- a common point has height `0`, which removes all vertices off the line
    have main {p : ℂ} (h1 : p ∈ tri (netP n v 0) (netP n v i) (netP n v (i + 1)))
        (h2 : p ∈ tri (netQ n v n) (netQ n v j) (netQ n v (j + 1))) :
        (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ p = y • netP n v (i + 1) ∧ (i + 1 ≠ n → y = 0)) ∧
        (∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ p = netQ n v n + x • (netQ n v j - netQ n v n) ∧
          (j ≠ 0 → x = 0)) := by
      obtain ⟨x, y, hx, hy, hxy, hp⟩ := mem_tri.1 h1
      obtain ⟨z, u, hz, hu, hzu, hp'⟩ := mem_tri.1 h2
      rw [hP0, sub_zero, sub_zero, zero_add] at hp
      have im1 : p.im = x * (netP n v i).im + y * (netP n v (i + 1)).im := by
        rw [hp]; simp
      have im2 : p.im = z * (netQ n v j - netQ n v n).im +
          u * (netQ n v (j + 1) - netQ n v n).im := by
        rw [hp', Complex.add_im, Complex.add_im, imD]
        simp only [Complex.real_smul, Complex.im_ofReal_mul]; ring
      have a1 := imP_pos hi hin
      have a2 : 0 ≤ (netP n v (i + 1)).im := by
        rcases (show i + 1 = n ∨ i + 1 < n by omega) with h | h
        · rw [h, imP_last]
        · exact (imP_pos (by omega) h).le
      have b1 := imQ_neg (show 1 ≤ j + 1 by omega) hj
      have b2 : (netQ n v j - netQ n v n).im ≤ 0 := by
        rcases (show j = 0 ∨ 1 ≤ j by omega) with h | h
        · rw [h, imQ_zero]
        · exact (imQ_neg h (by omega)).le
      have q1 := mul_nonneg hx a1.le
      have q2 := mul_nonneg hy a2
      have q3 := mul_nonneg hz (neg_nonneg.2 b2)
      have q4 := mul_nonneg hu (neg_nonneg.2 b1.le)
      have hx0 : x = 0 := (mul_eq_zero.1 (by linarith : x * (netP n v i).im = 0)).resolve_right
        a1.ne'
      have hu0 : u = 0 := (mul_eq_zero.1
        (by linarith : u * (netQ n v (j + 1) - netQ n v n).im = 0)).resolve_right b1.ne
      refine ⟨⟨y, hy, by linarith, by rw [hp, hx0, zero_smul, zero_add], fun h => ?_⟩,
        ⟨z, hz, by linarith, by rw [hp', hu0, zero_smul, add_zero], fun h => ?_⟩⟩
      · exact (mul_eq_zero.1 (by linarith : y * (netP n v (i + 1)).im = 0)).resolve_right
          (imP_pos (by omega) (by omega)).ne'
      · exact (mul_eq_zero.1 (by linarith : z * (netQ n v j - netQ n v n).im = 0)).resolve_right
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

/-- The three points of a flat angle span no volume. -/
theorem vol_eq_zero_of_angle {a b c : E3} (h : ∠ b a c = 0) (x : E3) : vol a b c x = 0 := by
  obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
  rw [vsub_eq_sub, vsub_eq_sub] at hr
  unfold vol; rw [hr]; simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring

theorem Alternating.goodFans (hn : 3 ≤ n) {ε : ℝ} (hv : Alternating n ε v)
    (hL : ∑ j ∈ Finset.Ico 1 n, ∠ (v j) (v 0) (v (j + 1)) < π)
    (hU : ∑ j ∈ Finset.range (n - 1), ∠ (v j) (v n) (v (j + 1)) < π) : GoodFans n v := by
  -- any three vertices span a nonzero volume with some fourth vertex
  have key {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
      ∃ x, vol (v i) (v j) (v k) x ≠ 0 := by
    rcases Nat.lt_or_ge k n with h | h
    · exact ⟨v n, fun h0 => by simpa [h0] using hv i j k n hij hjk h le_rfl⟩
    · rcases Nat.eq_zero_or_pos i with h1 | h1
      · rcases Nat.lt_or_ge (i + 1) j with h2 | h2
        · refine ⟨v 1, fun h0 => ?_⟩
          have := hv i 1 j k (by omega) (by omega) hjk hk
          rw [← vol_second, h0] at this; simp at this
        · refine ⟨v (j + 1), fun h0 => ?_⟩
          have := hv i j (j + 1) k hij (by omega) (by omega) hk
          rw [← neg_neg (vol _ _ _ _), ← vol_third, h0] at this; simp at this
      · refine ⟨v 0, fun h0 => ?_⟩
        have := hv 0 i j k h1 hij hjk hk
        rw [← neg_neg (vol _ _ _ _), ← vol_front, h0] at this; simp at this
  have pos {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
      0 < ∠ (v j) (v i) (v k) ∧ 0 < ∠ (v i) (v k) (v j) := by
    obtain ⟨x, hx⟩ := key hij hjk hk
    refine ⟨lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h => ?_,
      lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h => ?_⟩
    · exact hx (vol_eq_zero_of_angle h.symm x)
    · refine hx ?_
      have := vol_eq_zero_of_angle h.symm x
      rw [← this]; simp only [vol, det3, PiLp.sub_apply]; ring
  have ne' {i j : ℕ} (hij : i < j) (hj : j ≤ n) : v i ≠ v j := by
    intro h
    rcases Nat.lt_or_ge j n with h1 | h1
    · obtain ⟨x, hx⟩ := key hij h1 le_rfl
      exact hx (by rw [h]; simp only [vol, det3, PiLp.sub_apply]; ring)
    · rcases Nat.eq_zero_or_pos i with h2 | h2
      · obtain ⟨x, hx⟩ := key (show i < i + 1 by omega) (show i + 1 < j by omega) hj
        exact hx (by rw [h]; simp only [vol, det3, PiLp.sub_apply]; ring)
      · obtain ⟨x, hx⟩ := key h2 hij hj
        exact hx (by rw [h]; simp only [vol, det3, PiLp.sub_apply]; ring)
  refine ⟨fun {i j} hi hj hij => ?_, fun h1 h2 => (pos h1 (Nat.lt_succ_self _) h2).1,
    fun h => (pos (Nat.lt_succ_self _) h le_rfl).2, hL, hU⟩
  rcases Nat.lt_or_ge i j with h | h
  · exact ne' h hj
  · exact (ne' (by omega) hi).symm

/-- **The unfolding theorem for alternating sequences.** -/
theorem unfolding_of_alternating (hn : 3 ≤ n) {ε : ℝ} (hv : Alternating n ε v)
    (hL : ∑ j ∈ Finset.Ico 1 n, ∠ (v j) (v 0) (v (j + 1)) < π)
    (hU : ∑ j ∈ Finset.range (n - 1), ∠ (v j) (v n) (v (j + 1)) < π) :
    (∀ i j k, i < j → j < k → k ≤ n →
      (IsFacet n v i j k ↔ (i = 0 ∧ k = j + 1) ∨ (k = n ∧ j = i + 1))) ∧
    frontier (convexHull ℝ (v '' Set.Iic n)) = fans n v ∧
    ∃ P Q : ℕ → ℂ, IsSimpleNet n v P Q :=
  ⟨fun _ _ _ h1 h2 h3 => isFacet_iff hn hv h1 h2 h3, frontier_eq_fans hn hv, _, _,
    isSimpleNet (by omega) (hv.goodFans hn hL hU)⟩

end CyclicUnfolding
