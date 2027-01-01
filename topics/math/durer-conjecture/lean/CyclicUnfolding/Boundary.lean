module

public import CyclicUnfolding.Facets
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The boundary of the polytope

The boundary of the convex hull of `v 0, …, v n` is the union of the triangles of the two fans. So
the triangles in the nets are the whole surface.
-/

@[expose] public section

open Set Topology

namespace CyclicUnfolding

/-- The surface: the triangles `0, i, i + 1` and `i, i + 1, n`. -/
def fans (n : ℕ) (v : ℕ → E3) : Set E3 :=
  (⋃ i ∈ Ico 1 n, convexHull ℝ {v 0, v i, v (i + 1)}) ∪
    ⋃ i ∈ Iio (n - 1), convexHull ℝ {v i, v (i + 1), v n}

/-- The affine dependency of five points. -/
theorem radon (a b c d e : E3) : vol b c d e • a - vol a c d e • b + vol a b d e • c -
    vol a b c e • d + vol a b c d • e = 0 := by
  ext i
  fin_cases i <;> simp [vol, det3] <;> ring

theorem radon_sum (a b c d e : E3) :
    vol b c d e - vol a c d e + vol a b d e - vol a b c e + vol a b c d = 0 := by
  simp only [vol, det3, PiLp.sub_apply]; ring

/-- The part of a convex hull where a linear functional is maximal. -/
theorem convexHull_face {S : Set E3} {f : E3 →ₗ[ℝ] ℝ} {m : ℝ} (hS : ∀ z ∈ S, f z ≤ m) {p : E3}
    (hp : p ∈ convexHull ℝ S) :
    f p ≤ m ∧ (f p = m → p ∈ convexHull ℝ {z ∈ S | f z = m}) := by
  have key : convexHull ℝ S ⊆
      {p | f p ≤ m ∧ (f p = m → p ∈ convexHull ℝ {z ∈ S | f z = m})} := by
    refine convexHull_min (fun z hz => ⟨hS z hz, fun h => subset_convexHull ℝ _ ⟨hz, h⟩⟩) ?_
    intro x hx y hy c d hc hd hcd
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨y1, y2⟩ := hy
    have e : f (c • x + d • y) = c * f x + d * f y := by simp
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
    have q1 : c * (m - f x) = 0 := by linarith
    have q2 : d * (m - f y) = 0 := by linarith
    exact convex_convexHull ℝ _
      (x2 (sub_eq_zero.1 ((mul_eq_zero.1 q1).resolve_left hc'.ne')).symm)
      (y2 (sub_eq_zero.1 ((mul_eq_zero.1 q2).resolve_left hd'.ne')).symm) hc hd hcd
  exact key hp

variable {n : ℕ} {ε : ℝ} {v : ℕ → E3}

/-- The indices where a functional is maximal belong to one triangle of the fans. -/
theorem exists_triangle (hn : 3 ≤ n) (hv : Alternating n ε v) {f : E3 →ₗ[ℝ] ℝ} (hf : f ≠ 0)
    {m : ℝ} (hmax : ∀ l ≤ n, f (v l) ≤ m) {l₀ : ℕ} (h0 : l₀ ≤ n) (h0' : f (v l₀) = m) :
    (∃ i, 1 ≤ i ∧ i < n ∧ ∀ l ≤ n, f (v l) = m → l = 0 ∨ l = i ∨ l = i + 1) ∨
      ∃ i, i + 1 < n ∧ ∀ l ≤ n, f (v l) = m → l = i ∨ l = i + 1 ∨ l = n := by
  classical
  let W := (Finset.range (n + 1)).filter fun l => f (v l) = m
  have mW {l : ℕ} : l ∈ W ↔ l ≤ n ∧ f (v l) = m := by simp [W]
  have hW : W.Nonempty := ⟨l₀, mW.2 ⟨h0, h0'⟩⟩
  obtain ⟨i, hi⟩ : ∃ i, i = W.min' hW := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = W.max' hW := ⟨_, rfl⟩
  have iW := mW.1 (hi ▸ W.min'_mem hW)
  have kW := mW.1 (hk ▸ W.max'_mem hW)
  have lo {l : ℕ} (h1 : l ≤ n) (h2 : f (v l) = m) : i ≤ l := hi ▸ W.min'_le l (mW.2 ⟨h1, h2⟩)
  have up {l : ℕ} (h1 : l ≤ n) (h2 : f (v l) = m) : l ≤ k := hk ▸ W.le_max' l (mW.2 ⟨h1, h2⟩)
  by_cases hj : ∃ j ≤ n, f (v j) = m ∧ i < j ∧ j < k
  · -- three vertices: this is a facet
    obtain ⟨j, hjn, hjm, hij, hjk⟩ := hj
    have only (l : ℕ) (hl : l ≤ n) (h : f (v l) = m) : l = i ∨ l = j ∨ l = k := by
      by_contra hc
      push Not at hc
      have h1 := lo hl h
      have h2 := up hl h
      have nz : vol (v i) (v j) (v k) (v l) ≠ 0 := by
        intro hz
        rcases lt_or_gt_of_ne hc.2.1 with h3 | h3
        · have := hv i l j k (by omega) h3 hjk kW.1
          rw [← vol_second, hz, mul_zero] at this; exact this.false
        · have := hv i j l k hij h3 (by omega) kW.1
          rw [← neg_neg (vol (v i) (v j) (v l) (v k)), ← vol_third, hz, neg_zero, mul_zero] at this
          exact this.false
      exact not_coplanar_of_vol f hf nz iW.2 hjm kW.2 h
    have facet : IsFacet n v i j k := ⟨f, m, iW.2, hjm, kW.2, fun l hl h1 h2 h3 =>
      lt_of_le_of_ne (hmax l hl) fun h => by
        rcases only l hl h with h | h | h
        exacts [h1 h, h2 h, h3 h]⟩
    rcases (isFacet_iff hn hv hij hjk kW.1).1 facet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨j, hij, by omega, only⟩
    · exact Or.inr ⟨i, by omega, only⟩
  · -- at most two vertices
    have only (l : ℕ) (hl : l ≤ n) (h : f (v l) = m) : l = i ∨ l = k := by
      have h1 := lo hl h
      have h2 := up hl h
      by_contra hc
      exact hj ⟨l, hl, h, by omega, by omega⟩
    have hik : i ≤ k := lo kW.1 kW.2
    have hkn := kW.1
    by_cases c1 : i = 0
    · rcases Nat.lt_or_ge k 1 with h | h
      · exact Or.inl ⟨1, le_rfl, by omega, fun l hl h' => by have := only l hl h'; omega⟩
      rcases hkn.eq_or_lt with h' | h'
      · exact Or.inl ⟨n - 1, by omega, by omega, fun l hl h' => by have := only l hl h'; omega⟩
      · exact Or.inl ⟨k, h, h', fun l hl h' => by have := only l hl h'; omega⟩
    by_cases c2 : k = n
    · rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact Or.inr ⟨i, h, fun l hl h' => by have := only l hl h'; omega⟩
      · exact Or.inl ⟨n - 1, by omega, by omega, fun l hl h' => by have := only l hl h'; omega⟩
    by_cases c3 : k ≤ i + 1
    · exact Or.inl ⟨i, by omega, by omega, fun l hl h' => by have := only l hl h'; omega⟩
    -- the segment `i k` would cross the triangle `0, i + 1, n`
    exfalso
    have strict {l : ℕ} (hl : l ≤ n) (h1 : l ≠ i) (h2 : l ≠ k) : 0 < m - f (v l) :=
      sub_pos.2 (lt_of_le_of_ne (hmax l hl) fun h => by
        rcases only l hl h with h | h
        exacts [h1 h, h2 h])
    have e := congrArg f (radon (v 0) (v i) (v (i + 1)) (v k) (v n))
    simp only [map_add, map_sub, map_smul, smul_eq_mul, map_zero, iW.2, kW.2] at e
    have e' := radon_sum (v 0) (v i) (v (i + 1)) (v k) (v n)
    have p1 := mul_pos (hv i (i + 1) k n (by omega) (by omega) (by omega) le_rfl)
      (strict (l := 0) (by omega) (by omega) (by omega))
    have p2 := mul_pos (hv 0 i k n (by omega) (by omega) (by omega) le_rfl)
      (strict (l := i + 1) (by omega) (by omega) (by omega))
    have p3 := mul_pos (hv 0 i (i + 1) k (by omega) (by omega) (by omega) hkn)
      (strict (l := n) le_rfl (by omega) (by omega))
    have : ε * vol (v i) (v (i + 1)) (v k) (v n) * (m - f (v 0)) +
        ε * vol (v 0) (v i) (v k) (v n) * (m - f (v (i + 1))) +
        ε * vol (v 0) (v i) (v (i + 1)) (v k) * (m - f (v n)) = 0 := by
      linear_combination ε * m * e' - ε * e
    linarith

/-- The polytope has an interior point. -/
theorem interior_nonempty (hn : 3 ≤ n) (hv : Alternating n ε v) :
    (interior (convexHull ℝ (v '' Iic n))).Nonempty := by
  obtain ⟨D, hD⟩ : ∃ D, D = ε * vol (v 0) (v 1) (v 2) (v 3) := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ hv 0 1 2 3 (by omega) (by omega) (by omega) hn
  let g : Fin 4 → E3 → ℝ := ![fun q => ε * vol q (v 1) (v 2) (v 3),
    fun q => ε * vol (v 0) q (v 2) (v 3), fun q => ε * vol (v 0) (v 1) q (v 3), fun q => ε * vol (v 0) (v 1) (v 2) q]
  have gc (i : Fin 4) : Continuous (g i) := by
    fin_cases i <;> simp only [g, vol, det3, PiLp.sub_apply] <;> simp <;> fun_prop
  obtain ⟨c, hc⟩ : ∃ c : E3, c = (4⁻¹ : ℝ) • (v 0 + v 1 + v 2 + v 3) := ⟨_, rfl⟩
  refine ⟨c, mem_interior.2 ⟨⋂ i, {q | 0 < g i q}, ?_,
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (gc i), ?_⟩⟩
  · intro q hq
    rw [mem_iInter] at hq
    have q0 : 0 < ε * vol q (v 1) (v 2) (v 3) := hq 0
    have q1 : 0 < ε * vol (v 0) q (v 2) (v 3) := hq 1
    have q2 : 0 < ε * vol (v 0) (v 1) q (v 3) := hq 2
    have q3 : 0 < ε * vol (v 0) (v 1) (v 2) q := hq 3
    have sum : ε * vol q (v 1) (v 2) (v 3) + ε * vol (v 0) q (v 2) (v 3) +
        ε * vol (v 0) (v 1) q (v 3) + ε * vol (v 0) (v 1) (v 2) q = D := by
      rw [hD]; simp only [vol, det3, PiLp.sub_apply]; ring
    have mem {i : ℕ} (hi : i ≤ 3) : v i ∈ convexHull ℝ (v '' Iic n) :=
      subset_convexHull ℝ _ ⟨i, by rw [mem_Iic]; omega, rfl⟩
    have comb : q = (ε * vol q (v 1) (v 2) (v 3) / D) • v 0 +
        (ε * vol (v 0) q (v 2) (v 3) / D) • v 1 + (ε * vol (v 0) (v 1) q (v 3) / D) • v 2 +
        (ε * vol (v 0) (v 1) (v 2) q / D) • v 3 := by
      have h : D • q = (ε * vol q (v 1) (v 2) (v 3)) • v 0 +
          (ε * vol (v 0) q (v 2) (v 3)) • v 1 + (ε * vol (v 0) (v 1) q (v 3)) • v 2 +
          (ε * vol (v 0) (v 1) (v 2) q) • v 3 := by
        rw [hD]; ext i
        fin_cases i <;> simp [vol, det3] <;> ring
      have h' := congrArg (fun x => D⁻¹ • x) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ D0.ne', one_smul] at h'
      simp only [div_eq_inv_mul]; exact h'
    rw [comb]
    have hconv := convex_convexHull ℝ (v '' Iic n)
    have := hconv.sum_mem (t := Finset.univ) (w := fun i : Fin 4 => g i q / D)
      (z := fun i : Fin 4 => v i) (fun i _ => (div_pos (hq i) D0).le)
      (by rw [← Finset.sum_div, Fin.sum_univ_four, div_eq_one_iff_eq D0.ne']; exact sum)
      (fun i _ => mem (by omega))
    rwa [Fin.sum_univ_four] at this
  · rw [mem_iInter]
    have q (x : ℝ) (hx : x = 4⁻¹ * D) : 0 < x := by rw [hx]; positivity
    intro i
    fin_cases i <;> refine q _ ?_ <;> rw [hc, hD] <;> simp [g, vol, det3] <;> ring

/-- **The surface of the polytope is the union of the triangles of the two fans.** -/
theorem frontier_eq_fans (hn : 3 ≤ n) (hv : Alternating n ε v) :
    frontier (convexHull ℝ (v '' Iic n)) = fans n v := by
  have fin : (v '' Iic n).Finite := (finite_Iic n).image v
  have closed : IsClosed (convexHull ℝ (v '' Iic n)) := (fin.isCompact_convexHull ℝ).isClosed
  rw [closed.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp, hp'⟩
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
      isOpen_interior hp'
    have hle : ∀ q ∈ convexHull ℝ (v '' Iic n), f q ≤ f p := by
      have h1 : closure (interior (convexHull ℝ (v '' Iic n))) ⊆ {q | f q ≤ f p} :=
        closure_minimal (fun q hq => (hf q hq).le) (isClosed_le f.continuous continuous_const)
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
        (interior_nonempty hn hv)] at h1
      exact fun q hq => h1 (subset_closure hq)
    have f0 : (f : E3 →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := interior_nonempty hn hv
      have := hf q hq
      have z (x : E3) : f x = 0 := LinearMap.congr_fun h0 x
      rw [z, z] at this; exact this.false
    have hmax (l : ℕ) (hl : l ≤ n) : (f : E3 →ₗ[ℝ] ℝ) (v l) ≤ f p :=
      hle _ (subset_convexHull ℝ _ ⟨l, mem_Iic.2 hl, rfl⟩)
    have face := (convexHull_face (f := (f : E3 →ₗ[ℝ] ℝ)) (m := f p)
      (by rintro _ ⟨l, hl, rfl⟩; exact hmax l hl) hp).2 rfl
    obtain ⟨_, ⟨l₀, h1, rfl⟩, h2⟩ := (convexHull_nonempty_iff.1 ⟨p, face⟩)
    rcases exists_triangle hn hv f0 hmax h1 h2 with ⟨i, i1, i2, h⟩ | ⟨i, i1, h⟩
    · refine Or.inl (mem_iUnion₂.2 ⟨i, ⟨i1, i2⟩, convexHull_mono ?_ face⟩)
      rintro _ ⟨⟨l, hl, rfl⟩, hm⟩
      rcases h l hl hm with rfl | rfl | rfl <;> simp
    · refine Or.inr (mem_iUnion₂.2 ⟨i, by rw [mem_Iio]; omega, convexHull_mono ?_ face⟩)
      rintro _ ⟨⟨l, hl, rfl⟩, hm⟩
      rcases h l hl hm with rfl | rfl | rfl <;> simp
  · -- a point of a facet is not an interior point
    have key {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ n) (h : IsFacet n v i j k) :
        convexHull ℝ {v i, v j, v k} ⊆
          convexHull ℝ (v '' Iic n) \ interior (convexHull ℝ (v '' Iic n)) := by
      obtain ⟨f, m, fi, fj, fk, fl⟩ := h
      have sub : convexHull ℝ {v i, v j, v k} ⊆ convexHull ℝ (v '' Iic n) := by
        refine convexHull_mono ?_
        rintro _ (rfl | rfl | rfl)
        exacts [⟨i, mem_Iic.2 (by omega), rfl⟩, ⟨j, mem_Iic.2 (by omega), rfl⟩,
          ⟨k, mem_Iic.2 hk, rfl⟩]
      have top {q : E3} (hq : q ∈ convexHull ℝ (v '' Iic n)) : f q ≤ m := by
        refine (convexHull_face ?_ hq).1
        rintro _ ⟨l, hl, rfl⟩
        by_cases h1 : l = i
        · rw [h1, fi]
        by_cases h2 : l = j
        · rw [h2, fj]
        by_cases h3 : l = k
        · rw [h3, fk]
        exact (fl l hl h1 h2 h3).le
      intro p hp
      have pm : f p = m := by
        have h1 := (convexHull_face (f := f) (m := m)
          (by rintro _ (rfl | rfl | rfl); exacts [fi.le, fj.le, fk.le]) hp).1
        have h2 := (convexHull_face (f := -f) (m := -m)
          (by rintro _ (rfl | rfl | rfl) <;> simp [fi, fj, fk]) hp).1
        simp only [LinearMap.neg_apply] at h2
        linarith
      refine ⟨sub hp, fun hint => ?_⟩
      -- a fourth vertex gives a direction in which `f` grows
      obtain ⟨l, hl, l1, l2, l3⟩ : ∃ l ≤ n, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
        by_cases h0 : 0 < i
        · exact ⟨0, by omega, by omega, by omega, by omega⟩
        by_cases h1 : 1 < j
        · exact ⟨1, by omega, by omega, by omega, by omega⟩
        by_cases h2 : 2 < k
        · exact ⟨2, by omega, by omega, by omega, by omega⟩
        · exact ⟨3, hn, by omega, by omega, by omega⟩
      have hg : 0 < f (v i - v l) := by rw [map_sub, fi]; linarith [fl l hl l1 l2 l3]
      have tend : Filter.Tendsto (fun s : ℝ => p + s • (v i - v l)) (𝓝[>] 0) (𝓝 p) := by
        have : Continuous fun s : ℝ => p + s • (v i - v l) := by fun_prop
        have h := this.tendsto 0
        simp only [zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      obtain ⟨s, hs, hs'⟩ := ((tend.eventually (isOpen_interior.mem_nhds hint)).and
        self_mem_nhdsWithin).exists
      have := top (interior_subset hs)
      rw [map_add, map_smul, pm, smul_eq_mul] at this
      have := mul_pos (show 0 < s from hs') hg
      linarith
    rintro p (hp | hp)
    · obtain ⟨i, ⟨i1, i2⟩, h⟩ := mem_iUnion₂.1 hp
      exact key (by omega) (by omega) (by omega)
        ((isFacet_iff hn hv (by omega) (by omega) (by omega)).2 (Or.inl ⟨rfl, rfl⟩)) h
    · obtain ⟨i, i1, h⟩ := mem_iUnion₂.1 hp
      rw [mem_Iio] at i1
      exact key (by omega) (by omega) le_rfl
        ((isFacet_iff hn hv (by omega) (by omega) le_rfl).2 (Or.inr ⟨rfl, rfl⟩)) h

/-- Linear isometries preserve the statement. -/
theorem frontier_eq_fans_isometry (e : E3 ≃ₗᵢ[ℝ] E3)
    (h : frontier (convexHull ℝ (v '' Iic n)) = fans n v) :
    frontier (convexHull ℝ ((fun i => e (v i)) '' Iic n)) = fans n (fun i => e (v i)) := by
  have hull (S : Set E3) : e '' convexHull ℝ S = convexHull ℝ (e '' S) :=
    e.toLinearEquiv.toLinearMap.image_convexHull S
  have h1 : (fun i => e (v i)) '' Iic n = e '' (v '' Iic n) := (image_image _ _ _).symm
  have h2 : fans n (fun i => e (v i)) = e '' fans n v := by
    unfold fans
    simp only [image_union, image_iUnion, hull, image_insert_eq, image_singleton]
  rw [h1, h2, ← h, ← hull]
  exact (e.toHomeomorph.image_frontier _).symm

end CyclicUnfolding
