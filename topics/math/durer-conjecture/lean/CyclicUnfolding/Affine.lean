module

public import CyclicUnfolding.Overlap

/-!
# Theorem 4: the path cut is not affinely invariant

Two affine images of cyclic polytopes, with integer vertices, for which every unfolding along the
path `v 0, …, v n` overlaps. For both, the cut that is glued along the inner edge `1 2` of the path
instead of the edge `0 n` gives a simple net. All planar coordinates are rational, so that every
check is exact arithmetic.
-/

@[expose] public section

namespace CyclicUnfolding

/-! ### Four vertices -/

/-- The vertices of the tetrahedron. -/
def z₄ : ℕ → Fin 3 → ℤ
  | 0 => ![0, 0, 0]
  | 1 => ![5, 4, -3]
  | 2 => ![-4, -8, -3]
  | _ => ![7, 8, -3]

/-- Planar positions: lower fan, cut along the path. -/
noncomputable def curveP₄ : ℕ → ℂ
  | 0 => ⟨0, 0⟩
  | 1 => ⟨1, -7⟩
  | 2 => ⟨-8, 5⟩
  | _ => ⟨11, 1⟩

/-- Planar positions: upper fan, cut along the path. -/
noncomputable def curveQ₄ : ℕ → ℂ
  | 0 => ⟨0, 0⟩
  | 1 => ⟨7, -1⟩
  | 2 => ⟨-5, -10⟩
  | _ => ⟨11, 1⟩

/-- Planar positions: lower fan, glued along the edge `1 2`. -/
noncomputable def bridgeP₄ : ℕ → ℂ
  | 0 => ⟨31 / 5, 17 / 5⟩
  | 1 => ⟨0, 0⟩
  | 2 => ⟨15, 0⟩
  | _ => ⟨2 / 5, 64 / 5⟩

/-- Planar positions: upper fan, glued along the edge `1 2`. -/
noncomputable def bridgeQ₄ : ℕ → ℂ
  | 0 => ⟨5, 5⟩
  | 1 => ⟨0, 0⟩
  | 2 => ⟨15, 0⟩
  | _ => ⟨-22 / 5, -4 / 5⟩

theorem alternating₄ : Alternating 3 1 (fun i => pt (z₄ i)) := by
  intro i j k l hij hjk hkl hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by omega
  norm_num [vol, det3, pt, z₄]

theorem curve₄ : IsUnfolding 3 (fun i => pt (z₄ i)) curveP₄ curveQ₄ := by
  refine ⟨rfl, rfl, fun i h1 h2 => ?_, fun i h1 => ?_, fun i h1 h2 => ?_, ?_, fun i h1 => ?_⟩
  · interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [curveP₄, z₄]
  · have h2 : i < 2 := by omega
    interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [curveQ₄, z₄]
  · obtain rfl : i = 1 := by omega
    norm_num [Opp, cr, curveP₄]
  · norm_num [Opp, cr, curveP₄, curveQ₄]
  · have h2 : i < 1 := by omega
    obtain rfl : i = 0 := by omega
    norm_num [Opp, cr, curveQ₄]

theorem overlap₄ : OverlapAt (curveP₄ 0) (curveP₄ 1) (curveP₄ 2)
    (curveQ₄ 3) (curveQ₄ 1) (curveQ₄ 2) := by
  refine ⟨91 / 102, 5 / 102, 7 / 24, 7 / 12, ?_⟩
  norm_num [cr, curveP₄, curveQ₄, Complex.ext_iff]

theorem bridge₄_l1l2 : tri (bridgeP₄ 0) (bridgeP₄ 1) (bridgeP₄ 2) ∩
    tri (bridgeP₄ 0) (bridgeP₄ 2) (bridgeP₄ 3) = convexHull ℝ {bridgeP₄ 0, bridgeP₄ 2} := by
  refine tri_inter 17 44 255 ?_ ?_ ?_ <;>
    norm_num [bridgeP₄, Complex.ext_iff]

theorem bridge₄_l1u0 : tri (bridgeP₄ 0) (bridgeP₄ 1) (bridgeP₄ 2) ∩
    tri (bridgeQ₄ 3) (bridgeQ₄ 0) (bridgeQ₄ 1) = convexHull ℝ {bridgeP₄ 1} := by
  refine tri_inter (-3) 4 0 ?_ ?_ ?_ <;>
    norm_num [bridgeP₄, bridgeQ₄, Complex.ext_iff]

theorem bridge₄_l1u1 : tri (bridgeP₄ 0) (bridgeP₄ 1) (bridgeP₄ 2) ∩
    tri (bridgeQ₄ 3) (bridgeQ₄ 1) (bridgeQ₄ 2) = convexHull ℝ {bridgeP₄ 1, bridgeP₄ 2} := by
  refine tri_inter 0 (-1) 0 ?_ ?_ ?_ <;>
    norm_num [bridgeP₄, bridgeQ₄, Complex.ext_iff]

theorem bridge₄_l2u0 : tri (bridgeP₄ 0) (bridgeP₄ 2) (bridgeP₄ 3) ∩
    tri (bridgeQ₄ 3) (bridgeQ₄ 0) (bridgeQ₄ 1) = convexHull ℝ ∅ := by
  refine tri_inter (-8) (-5) (-66) ?_ ?_ ?_ <;>
    norm_num [bridgeP₄, bridgeQ₄, Complex.ext_iff]

theorem bridge₄_l2u1 : tri (bridgeP₄ 0) (bridgeP₄ 2) (bridgeP₄ 3) ∩
    tri (bridgeQ₄ 3) (bridgeQ₄ 1) (bridgeQ₄ 2) = convexHull ℝ {bridgeP₄ 2} := by
  refine tri_inter (-1) (-7) (-15) ?_ ?_ ?_ <;>
    norm_num [bridgeP₄, bridgeQ₄, Complex.ext_iff]

theorem bridge₄_u0u1 : tri (bridgeQ₄ 3) (bridgeQ₄ 0) (bridgeQ₄ 1) ∩
    tri (bridgeQ₄ 3) (bridgeQ₄ 1) (bridgeQ₄ 2) = convexHull ℝ {bridgeQ₄ 3, bridgeQ₄ 1} := by
  refine tri_inter 2 (-11) 0 ?_ ?_ ?_ <;>
    norm_num [bridgeQ₄, Complex.ext_iff]

theorem bridge₄ : IsSimpleBridgeNet 3 1 (fun i => pt (z₄ i)) bridgeP₄ bridgeQ₄ := by
  refine ⟨rfl, rfl, fun i h1 h2 => ?_, fun i h1 => ?_, fun i j h1 h2 h3 => ?_, fun i j h1 h2 => ?_,
    fun i j h1 h2 h3 => ?_⟩
  · interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [bridgeP₄, z₄]
  · have h2 : i < 2 := by omega
    interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [bridgeQ₄, z₄]
  · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 2 := by omega
    · simpa [convexHull_pair] using bridge₄_l1l2
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    · simpa [convexHull_pair] using bridge₄_u0u1
  · obtain ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ :
      (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 1) ∨
      (i = 2 ∧ j = 0) ∨
      (i = 2 ∧ j = 1) := by omega
    · rw [shared_eq (U := {1}) (fun m => by
        simp only [Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₄_l1u0
    · rw [shared_eq (U := {1, 2}) (fun m => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₄_l1u1
    · rw [shared_eq (U := ∅) (fun m => by
        simp only [Set.mem_empty_iff_false, iff_false]; omega)]
      simpa [Set.image_pair] using bridge₄_l2u0
    · rw [shared_eq (U := {2}) (fun m => by
        simp only [Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₄_l2u1

/-! ### Five vertices -/

/-- The vertices of the polytope with five vertices. -/
def z₅ : ℕ → Fin 3 → ℤ
  | 0 => ![0, 0, 0]
  | 1 => ![15, 4, 3]
  | 2 => ![-6, -16, 0]
  | 3 => ![-3, -12, 0]
  | _ => ![21, 8, 3]

/-- Planar positions: lower fan, cut along the path. -/
noncomputable def curveP₅ : ℕ → ℂ
  | 0 => ⟨0, 0⟩
  | 1 => ⟨123 / 17, -239 / 17⟩
  | 2 => ⟨-288 / 17, 38 / 17⟩
  | 3 => ⟨-12, 3⟩
  | _ => ⟨17, 15⟩

/-- Planar positions: upper fan, cut along the path. -/
noncomputable def curveQ₅ : ℕ → ℂ
  | 0 => ⟨0, 0⟩
  | 1 => ⟨13, 9⟩
  | 2 => ⟨2, -18⟩
  | 3 => ⟨5, -14⟩
  | _ => ⟨17, 15⟩

/-- Planar positions: lower fan, glued along the edge `1 2`. -/
noncomputable def bridgeP₅ : ℕ → ℂ
  | 0 => ⟨13, 9⟩
  | 1 => ⟨0, 0⟩
  | 2 => ⟨29, 3⟩
  | 3 => ⟨25, 6⟩
  | _ => ⟨86 / 17, 514 / 17⟩

/-- Planar positions: upper fan, glued along the edge `1 2`. -/
noncomputable def bridgeQ₅ : ℕ → ℂ
  | 0 => ⟨307 / 25, 249 / 25⟩
  | 1 => ⟨0, 0⟩
  | 2 => ⟨29, 3⟩
  | 3 => ⟨608 / 25, 31 / 25⟩
  | _ => ⟨-172 / 25, -54 / 25⟩

theorem alternating₅ : Alternating 4 1 (fun i => pt (z₅ i)) := by
  intro i j k l hij hjk hkl hl
  interval_cases l <;> interval_cases k <;> interval_cases j <;> interval_cases i <;>
    norm_num [vol, det3, pt, z₅]

theorem curve₅ : IsUnfolding 4 (fun i => pt (z₅ i)) curveP₅ curveQ₅ := by
  refine ⟨rfl, rfl, fun i h1 h2 => ?_, fun i h1 => ?_, fun i h1 h2 => ?_, ?_, fun i h1 => ?_⟩
  · interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [curveP₅, z₅]
  · have h2 : i < 3 := by omega
    interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [curveQ₅, z₅]
  · have h3 : i < 3 := by omega
    interval_cases i <;> norm_num [Opp, cr, curveP₅]
  · norm_num [Opp, cr, curveP₅, curveQ₅]
  · have h2 : i < 2 := by omega
    interval_cases i <;> norm_num [Opp, cr, curveQ₅]

theorem overlap₅ : OverlapAt (curveP₅ 0) (curveP₅ 1) (curveP₅ 2)
    (curveQ₅ 4) (curveQ₅ 1) (curveQ₅ 2) := by
  refine ⟨6407 / 7548, 155 / 1887, 1 / 14, 67 / 84, ?_⟩
  norm_num [cr, curveP₅, curveQ₅, Complex.ext_iff]

theorem bridge₅_l1l2 : tri (bridgeP₅ 0) (bridgeP₅ 1) (bridgeP₅ 2) ∩
    tri (bridgeP₅ 0) (bridgeP₅ 2) (bridgeP₅ 3) = convexHull ℝ {bridgeP₅ 0, bridgeP₅ 2} := by
  refine tri_inter 3 8 111 ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, Complex.ext_iff]

theorem bridge₅_l1l3 : tri (bridgeP₅ 0) (bridgeP₅ 1) (bridgeP₅ 2) ∩
    tri (bridgeP₅ 0) (bridgeP₅ 3) (bridgeP₅ 4) = convexHull ℝ {bridgeP₅ 0} := by
  refine tri_inter 1 3 40 ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, Complex.ext_iff]

theorem bridge₅_l1u0 : tri (bridgeP₅ 0) (bridgeP₅ 1) (bridgeP₅ 2) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 0) (bridgeQ₅ 1) = convexHull ℝ {bridgeP₅ 1} := by
  refine tri_inter (-3) 4 0 ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l1u1 : tri (bridgeP₅ 0) (bridgeP₅ 1) (bridgeP₅ 2) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 1) (bridgeQ₅ 2) = convexHull ℝ {bridgeP₅ 1, bridgeP₅ 2} := by
  refine tri_inter 3 (-29) 0 ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l1u2 : tri (bridgeP₅ 0) (bridgeP₅ 1) (bridgeP₅ 2) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 2) (bridgeQ₅ 3) = convexHull ℝ {bridgeP₅ 2} := by
  refine tri_inter 1 (-8) 5 ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l2l3 : tri (bridgeP₅ 0) (bridgeP₅ 2) (bridgeP₅ 3) ∩
    tri (bridgeP₅ 0) (bridgeP₅ 3) (bridgeP₅ 4) = convexHull ℝ {bridgeP₅ 0, bridgeP₅ 3} := by
  refine tri_inter 1 4 49 ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, Complex.ext_iff]

theorem bridge₅_l2u0 : tri (bridgeP₅ 0) (bridgeP₅ 2) (bridgeP₅ 3) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 0) (bridgeQ₅ 1) = convexHull ℝ ∅ := by
  refine tri_inter (-1) 1 (-3) ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l2u1 : tri (bridgeP₅ 0) (bridgeP₅ 2) (bridgeP₅ 3) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 1) (bridgeQ₅ 2) = convexHull ℝ {bridgeP₅ 2} := by
  refine tri_inter 0 (-1) (-3) ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l2u2 : tri (bridgeP₅ 0) (bridgeP₅ 2) (bridgeP₅ 3) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 2) (bridgeQ₅ 3) = convexHull ℝ {bridgeP₅ 2} := by
  refine tri_inter (-1) (-6) (-47) ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l3u0 : tri (bridgeP₅ 0) (bridgeP₅ 3) (bridgeP₅ 4) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 0) (bridgeQ₅ 1) = convexHull ℝ ∅ := by
  refine tri_inter (-5) (-2) (-82) ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l3u1 : tri (bridgeP₅ 0) (bridgeP₅ 3) (bridgeP₅ 4) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 1) (bridgeQ₅ 2) = convexHull ℝ ∅ := by
  refine tri_inter 0 (-1) (-5) ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_l3u2 : tri (bridgeP₅ 0) (bridgeP₅ 3) (bridgeP₅ 4) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 2) (bridgeQ₅ 3) = convexHull ℝ ∅ := by
  refine tri_inter 0 (-1) (-5) ?_ ?_ ?_ <;>
    norm_num [bridgeP₅, bridgeQ₅, Complex.ext_iff]

theorem bridge₅_u0u1 : tri (bridgeQ₅ 4) (bridgeQ₅ 0) (bridgeQ₅ 1) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 1) (bridgeQ₅ 2) = convexHull ℝ {bridgeQ₅ 4, bridgeQ₅ 1} := by
  refine tri_inter 27 (-86) 0 ?_ ?_ ?_ <;>
    norm_num [bridgeQ₅, Complex.ext_iff]

theorem bridge₅_u0u2 : tri (bridgeQ₅ 4) (bridgeQ₅ 0) (bridgeQ₅ 1) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 2) (bridgeQ₅ 3) = convexHull ℝ {bridgeQ₅ 4} := by
  refine tri_inter 1 (-5) (98 / 25) ?_ ?_ ?_ <;>
    norm_num [bridgeQ₅, Complex.ext_iff]

theorem bridge₅_u1u2 : tri (bridgeQ₅ 4) (bridgeQ₅ 1) (bridgeQ₅ 2) ∩
    tri (bridgeQ₅ 4) (bridgeQ₅ 2) (bridgeQ₅ 3) = convexHull ℝ {bridgeQ₅ 4, bridgeQ₅ 2} := by
  refine tri_inter 43 (-299) 350 ?_ ?_ ?_ <;>
    norm_num [bridgeQ₅, Complex.ext_iff]

theorem bridge₅ : IsSimpleBridgeNet 4 1 (fun i => pt (z₅ i)) bridgeP₅ bridgeQ₅ := by
  refine ⟨rfl, rfl, fun i h1 h2 => ?_, fun i h1 => ?_, fun i j h1 h2 h3 => ?_, fun i j h1 h2 => ?_,
    fun i j h1 h2 h3 => ?_⟩
  · interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [bridgeP₅, z₅]
  · have h2 : i < 3 := by omega
    interval_cases i <;> refine ⟨dist_pt ?_, dist_pt ?_, dist_pt ?_⟩ <;>
      norm_num [bridgeQ₅, z₅]
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    · simpa [convexHull_pair] using bridge₅_l1l2
    · simpa [convexHull_pair] using bridge₅_l1l3
    · simpa [convexHull_pair] using bridge₅_l2l3
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    · simpa [convexHull_pair] using bridge₅_u0u1
    · simpa [convexHull_pair] using bridge₅_u0u2
    · simpa [convexHull_pair] using bridge₅_u1u2
  · obtain ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ :
      (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 1) ∨
      (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) ∨
      (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨
      (i = 3 ∧ j = 1) ∨
      (i = 3 ∧ j = 2) := by omega
    · rw [shared_eq (U := {1}) (fun m => by
        simp only [Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₅_l1u0
    · rw [shared_eq (U := {1, 2}) (fun m => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₅_l1u1
    · rw [shared_eq (U := {2}) (fun m => by
        simp only [Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₅_l1u2
    · rw [shared_eq (U := ∅) (fun m => by
        simp only [Set.mem_empty_iff_false, iff_false]; omega)]
      simpa [Set.image_pair] using bridge₅_l2u0
    · rw [shared_eq (U := {2}) (fun m => by
        simp only [Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₅_l2u1
    · rw [shared_eq (U := {2}) (fun m => by
        simp only [Set.mem_singleton_iff]; omega)]
      simpa [Set.image_pair] using bridge₅_l2u2
    · rw [shared_eq (U := ∅) (fun m => by
        simp only [Set.mem_empty_iff_false, iff_false]; omega)]
      simpa [Set.image_pair] using bridge₅_l3u0
    · rw [shared_eq (U := ∅) (fun m => by
        simp only [Set.mem_empty_iff_false, iff_false]; omega)]
      simpa [Set.image_pair] using bridge₅_l3u1
    · rw [shared_eq (U := ∅) (fun m => by
        simp only [Set.mem_empty_iff_false, iff_false]; omega)]
      simpa [Set.image_pair] using bridge₅_l3u2

/-- **Affine breakdown with four vertices** (Theorem 4 of the paper, `n = 4`). An affine image of a
cyclic polytope, with integer vertices and positive determinant, for which the cut along the path
fails, while the cut that is glued along the edge `1 2` gives a simple net. -/
theorem affine_breakdown_four : ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℕ → ℝ) (z : ℕ → Fin 3 → ℤ),
    0 < A.det ∧ StrictMonoOn t (Set.Iic 3) ∧
    (∀ i ≤ 3, A.mulVec ![t i, t i ^ 2, t i ^ 3] = fun k => (z i k : ℝ)) ∧
    PathCutFails 3 (fun i => pt (z i)) ∧
    ∃ P Q, IsSimpleBridgeNet 3 1 (fun i => pt (z i)) P Q := by
  refine ⟨!![70 / 3, -24, 17 / 3; 80 / 3, -30, 22 / 3; -11 / 2, 3, -1 / 2],
    fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3, z₄, ?_, ?_, fun i hi => ?_,
    pathCutFails (by norm_num) alternating₄ curve₄ overlap₄, _, _, bridge₄⟩
  · rw [Matrix.det_fin_three]; norm_num
  · intro i hi j hj hij
    rw [Set.mem_Iic] at hi hj
    interval_cases j <;> interval_cases i <;> norm_num at hij ⊢
  · interval_cases i <;> ext k <;> fin_cases k <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, z₄]

/-- **Affine breakdown with five vertices** (Theorem 4 of the paper, `n = 5`). An affine image of a
cyclic polytope, with integer vertices and positive determinant, for which the cut along the path
fails, while the cut that is glued along the edge `1 2` gives a simple net. -/
theorem affine_breakdown_five : ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℕ → ℝ) (z : ℕ → Fin 3 → ℤ),
    0 < A.det ∧ StrictMonoOn t (Set.Iic 4) ∧
    (∀ i ≤ 4, A.mulVec ![t i, t i ^ 2, t i ^ 3] = fun k => (z i k : ℝ)) ∧
    PathCutFails 4 (fun i => pt (z i)) ∧
    ∃ P Q, IsSimpleBridgeNet 4 1 (fun i => pt (z i)) P Q := by
  refine ⟨!![269 / 10, -27 / 2, 8 / 5; 164 / 15, -8, 16 / 15; 5, -9 / 4, 1 / 4],
    fun i => match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | _ => 6, z₅, ?_, ?_, fun i hi => ?_,
    pathCutFails (by norm_num) alternating₅ curve₅ overlap₅, _, _, bridge₅⟩
  · rw [Matrix.det_fin_three]; norm_num
  · intro i hi j hj hij
    rw [Set.mem_Iic] at hi hj
    interval_cases j <;> interval_cases i <;> norm_num at hij ⊢
  · interval_cases i <;> ext k <;> fin_cases k <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, z₅]

end CyclicUnfolding
