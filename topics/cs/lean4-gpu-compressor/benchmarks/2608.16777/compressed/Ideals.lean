module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Jowkar, Michael Winter, "Arrow
   Operations in Categories of Lattice-valued Relations", arXiv:2608.16777,
   https://arxiv.org/abs/2608.16777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16777.Preliminaries

/-!
# Ideal Relations in Heyting Allegories

Formalizes the remainder of Section 2.1 of Jowkar and Winter (`arXiv:2608.16777`): ideal relations
`Id(A, B)`, closure of ideals under all Heyting-allegory operations, idempotent composition on
endomorphism ideals, and the Heyting algebra isomorphism between `Id(A, B)` and the relative
subalgebra of `Id(1, 1)` below `φ(⊤_{AB})`.

## Main declarations

- `IsIdeal`, `Ideal`: ideal relations `⊤_{AA} ≫ X ≫ ⊤_{BB} = X`.
- `Ideal.instHeytingAlgebra`: Heyting algebra structure on `Ideal A B`.
- `IsIdeal.comp_eq_inf`: `U ≫ V = U ⊓ V` for endomorphism ideals `U, V : A ⟶ A`.
- `Ideal.toUnit`, `Ideal.isoRelativeUnit`: Heyting algebra order isomorphism between `Ideal A B`
  and `Set.Iic (Ideal.toUnit hunit (⊤ : Ideal A B))`.
- `Ideal.toUnit_top_eq_top`, `Ideal.isoUnit`, `Ideal.isoOfUniform`: Heyting algebra order
  isomorphisms `Ideal A B ≃o Ideal unit unit` and `Ideal A B ≃o Ideal C D` under uniformity.

## Source correspondence

- `JowkarWinter.tex`, Section 2.1, `Def:Ideal`: `IsIdeal`, `Ideal`.
- `JowkarWinter.tex`, Section 2.1, `Lem:IdealProps`: `isIdeal_bot`, `isIdeal_top`,
  `IsIdeal.conv`, `IsIdeal.inf`, `IsIdeal.sup`, `IsIdeal.himp`, `IsIdeal.comp`,
  `IsIdeal.comp_eq_inf`.
- `JowkarWinter.tex`, Section 2.1, Theorem (lines 321–326): `Ideal.isoRelativeUnit` and
  `Ideal.toUnit_himp`.
- `JowkarWinter.tex`, Section 2.1 (lines 392–395) & Section 4 (lines 992–993):
  `Ideal.toUnit_top_eq_top`, `Ideal.isoUnit`, `Ideal.isoUnit_himp`, `Ideal.isoOfUniform`,
  `Ideal.isoOfUniform_himp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16777

open CategoryTheory

universe v u

namespace HeytingAllegory

section Ideals

variable {R : Type u} [HeytingAllegory.{v} R]

/-- A relation `X : A ⟶ B` in a Heyting allegory is an ideal relation iff
`⊤_{AA} ≫ X ≫ ⊤_{BB} = X` (`JowkarWinter.tex`, `Def:Ideal`). -/
@[expose]
def IsIdeal {A B : R} (X : A ⟶ B) : Prop :=
  (⊤ : A ⟶ A) ≫ X ≫ (⊤ : B ⟶ B) = X

/-- Every morphism `X : A ⟶ B` satisfies `X ≤ ⊤_{AA} ≫ X ≫ ⊤_{BB}`. -/
lemma le_top_comp_top {A B : R} (X : A ⟶ B) :
    X ≤ (⊤ : A ⟶ A) ≫ X ≫ (⊤ : B ⟶ B) := by
  calc X = 𝟙 A ≫ (X ≫ 𝟙 B) := by simp
    _ ≤ (⊤ : A ⟶ A) ≫ (X ≫ (⊤ : B ⟶ B)) :=
        le_trans (comp_mono_right (𝟙 A) (comp_mono_right X le_top)) (comp_mono_left le_top _)

/-- To prove `IsIdeal X`, it suffices to show `⊤_{AA} ≫ X ≫ ⊤_{BB} ≤ X`. -/
lemma isIdeal_of_le {A B : R} {X : A ⟶ B}
    (h : (⊤ : A ⟶ A) ≫ X ≫ (⊤ : B ⟶ B) ≤ X) : IsIdeal X :=
  le_antisymm h (le_top_comp_top X)

/-- Dual form of `inf_comp_top_comp`: `T ≫ (Q ⊓ (⊤_{BC} ≫ R')) = (T ≫ Q) ⊓ (⊤_{AC} ≫ R')`. -/
lemma comp_inf_top_comp {A B C D : R} (T : A ⟶ B) (Q : B ⟶ D) (R' : C ⟶ D) :
    T ≫ (Q ⊓ ((⊤ : B ⟶ C) ≫ R')) = (T ≫ Q) ⊓ ((⊤ : A ⟶ C) ≫ R') := by
  have h := inf_comp_top_comp (conv Q) (conv R') (conv T)
  have h' := congrArg conv h
  simpa [conv_comp, conv_inf, conv_top, conv_conv] using h'

/-- `Lem:IdealProps` (1): `⊥_{AB}` is an ideal. -/
lemma isIdeal_bot (A B : R) : IsIdeal (⊥ : A ⟶ B) := by
  simp [IsIdeal]

/-- `Lem:IdealProps` (2): `⊤_{AB}` is an ideal. -/
lemma isIdeal_top (A B : R) : IsIdeal (⊤ : A ⟶ B) := by
  simp [IsIdeal]

/-- `Lem:IdealProps` (3): if `X` is an ideal, then `conv X` is an ideal. -/
lemma IsIdeal.conv {A B : R} {X : A ⟶ B} (hX : IsIdeal X) :
    IsIdeal (HeytingAllegory.conv X) := by
  unfold IsIdeal at hX ⊢
  have h := congrArg HeytingAllegory.conv hX
  rw [conv_comp, conv_comp, conv_top, conv_top, Category.assoc] at h
  exact h

/-- `Lem:IdealProps` (4): if `X` and `Y` are ideals, then `X ⊓ Y` is an ideal. -/
lemma IsIdeal.inf {A B : R} {X Y : A ⟶ B} (hX : IsIdeal X) (hY : IsIdeal Y) :
    IsIdeal (X ⊓ Y) := by
  change (⊤ : A ⟶ A) ≫ (X ⊓ Y) ≫ (⊤ : B ⟶ B) = X ⊓ Y
  conv_lhs => rw [inf_comm, ← hX, ← Category.assoc (⊤ : A ⟶ A) X]
  rw [inf_comp_top_comp, Category.assoc, comp_inf_top_comp, hX, hY, inf_comm]

/-- `Lem:IdealProps` (5): if `X` and `Y` are ideals, then `X ⊔ Y` is an ideal. -/
lemma IsIdeal.sup {A B : R} {X Y : A ⟶ B} (hX : IsIdeal X) (hY : IsIdeal Y) :
    IsIdeal (X ⊔ Y) := by
  unfold IsIdeal at hX hY ⊢
  rw [sup_comp, comp_sup, hX, hY]

/-- `Lem:IdealProps` (6): if `X` and `Y` are ideals, then `X ⇨ Y` is an ideal. -/
lemma IsIdeal.himp {A B : R} {X Y : A ⟶ B} (hX : IsIdeal X) (hY : IsIdeal Y) :
    IsIdeal (X ⇨ Y) := by
  refine isIdeal_of_le <| le_himp_iff.mpr ?_
  have h1 : (⊤ : A ⟶ A) ≫ ((X ⇨ Y) ⊓ X) ≫ (⊤ : B ⟶ B) ≤ Y :=
    (comp_mono_right _ (comp_mono_left (inf_comm (X ⇨ Y) X ▸ inf_himp_le) _)).trans_eq hY
  have h2 : (⊤ : A ⟶ A) ≫ ((X ⇨ Y) ⊓ X) ≫ (⊤ : B ⟶ B) =
      ((⊤ : A ⟶ A) ≫ (X ⇨ Y) ≫ (⊤ : B ⟶ B)) ⊓ X := by
    conv_lhs => rw [← hX, ← Category.assoc (⊤ : A ⟶ A) X]
    rw [inf_comp_top_comp, Category.assoc, comp_inf_top_comp, hX]
  rwa [h2] at h1

/-- `Lem:IdealProps` (7): if `X : A ⟶ B` and `Z : B ⟶ C` are ideals, then `X ≫ Z` is an ideal. -/
lemma IsIdeal.comp {A B C : R} {X : A ⟶ B} {Z : B ⟶ C}
    (hX : IsIdeal X) (hZ : IsIdeal Z) : IsIdeal (X ≫ Z) := by
  change (⊤ : A ⟶ A) ≫ (X ≫ Z) ≫ (⊤ : C ⟶ C) = X ≫ Z
  rw [← hX, ← hZ]
  simp only [Category.assoc]
  rw [← Category.assoc (⊤ : A ⟶ A) (⊤ : A ⟶ A), top_comp_top_left, top_comp_top_left C C]

/-- `Lem:IdealProps` (8): for endomorphism ideals `U, V : A ⟶ A`, `U ≫ V = U ⊓ V`. -/
theorem IsIdeal.comp_eq_inf {A : R} {U V : A ⟶ A} (hU : IsIdeal U) (hV : IsIdeal V) :
    U ≫ V = U ⊓ V := by
  refine le_antisymm (le_inf ?_ ?_) (le_of_eq ?_)
  · refine (comp_mono_right U le_top).trans_eq ?_
    conv_lhs => rw [← hU]
    rw [Category.assoc, Category.assoc, top_comp_top_left, hU]
  · refine (comp_mono_left le_top V).trans_eq ?_
    conv_lhs => rw [← hV]
    rw [← Category.assoc, top_comp_top_left, hV]
  · conv_lhs => rw [← hU, ← hV, ← Category.assoc (⊤ : A ⟶ A) U]
    rw [comp_top_inf_top_comp]
    conv_rhs => rw [← hU, ← hV]
    simp only [Category.assoc]
    conv_rhs => rw [← Category.assoc (⊤ : A ⟶ A) (⊤ : A ⟶ A) (V ≫ _), top_comp_top_left]

/-- Every morphism `X : unit ⟶ unit` on a unit object is an ideal (`JowkarWinter.tex`, line 277). -/
lemma isIdeal_of_unit {unit : R} (hunit : IsUnit unit) (X : unit ⟶ unit) :
    IsIdeal X := by
  simp [IsIdeal, hunit.1]

/-- The subtype `Id(A, B)` of ideal relations from `A` to `B` (`JowkarWinter.tex`, `Def:Ideal`). -/
abbrev Ideal (A B : R) : Type v :=
  { X : A ⟶ B // IsIdeal X }

namespace Ideal

/-- The Heyting algebra structure on `Ideal A B` induced by `Lem:IdealProps`. -/
scoped instance instHeytingAlgebra (A B : R) : HeytingAlgebra (Ideal A B) where
  sup X Y := ⟨X.1 ⊔ Y.1, X.2.sup Y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf X Y := ⟨X.1 ⊓ Y.1, X.2.inf Y.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨⊤, isIdeal_top A B⟩
  le_top _ := le_top
  bot := ⟨⊥, isIdeal_bot A B⟩
  bot_le _ := bot_le
  himp X Y := ⟨X.1 ⇨ Y.1, X.2.himp Y.2⟩
  le_himp_iff _ _ _ := le_himp_iff
  compl X := ⟨X.1 ⇨ ⊥, X.2.himp (isIdeal_bot A B)⟩
  himp_bot _ := rfl

@[simp] lemma val_bot (A B : R) : ((⊥ : Ideal A B) : A ⟶ B) = ⊥ := rfl
@[simp] lemma val_top (A B : R) : ((⊤ : Ideal A B) : A ⟶ B) = ⊤ := rfl
@[simp] lemma val_inf {A B : R} (X Y : Ideal A B) : ((X ⊓ Y : Ideal A B) : A ⟶ B) = X.1 ⊓ Y.1 := rfl
@[simp] lemma val_sup {A B : R} (X Y : Ideal A B) : ((X ⊔ Y : Ideal A B) : A ⟶ B) = X.1 ⊔ Y.1 := rfl
@[simp] lemma val_himp {A B : R} (X Y : Ideal A B) :
    ((X ⇨ Y : Ideal A B) : A ⟶ B) = X.1 ⇨ Y.1 := rfl

/-- The map `φ(X) := ⊤_{unit, A} ≫ X ≫ ⊤_{B, unit}` sending `Ideal A B` into `Ideal unit unit`
(`JowkarWinter.tex`, line 324). -/
@[expose]
def toUnit {unit : R} (hunit : IsUnit unit) {A B : R} (X : Ideal A B) : Ideal unit unit :=
  ⟨(⊤ : unit ⟶ A) ≫ X.1 ≫ (⊤ : B ⟶ unit), isIdeal_of_unit hunit _⟩

/-- The inverse map `ψ(Z) := ⊤_{A, unit} ≫ Z ≫ ⊤_{unit, B}` (`JowkarWinter.tex`, line 344). -/
@[expose]
def fromUnit {A B unit : R} (Z : Ideal unit unit) : Ideal A B :=
  ⟨(⊤ : A ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ B), by
    simpa [Category.assoc] using ((isIdeal_top A unit).comp Z.2).comp (isIdeal_top unit B)⟩

lemma toUnit_le_toUnit_top {unit : R} (hunit : IsUnit unit) {A B : R} (X : Ideal A B) :
    toUnit hunit X ≤ toUnit hunit (⊤ : Ideal A B) :=
  comp_mono_right _ (comp_mono_left le_top _)

lemma fromUnit_toUnit {unit : R} (hunit : IsUnit unit) {A B : R} (X : Ideal A B) :
    fromUnit (toUnit hunit X) = X := by
  ext
  change (⊤ : A ⟶ unit) ≫ ((⊤ : unit ⟶ A) ≫ X.1 ≫ (⊤ : B ⟶ unit)) ≫ (⊤ : unit ⟶ B) = X.1
  simp only [← Category.assoc, ← top_eq_top_unit_comp hunit A A]
  rw [Category.assoc, Category.assoc, ← top_eq_top_unit_comp hunit B B, X.2]

lemma toUnit_fromUnit_of_le {unit : R} (hunit : IsUnit unit) {A B : R}
    {Z : Ideal unit unit} (hZ : Z ≤ toUnit hunit (⊤ : Ideal A B)) :
    toUnit hunit (fromUnit (A := A) (B := B) Z) = Z := by
  ext
  refine le_antisymm ?_ ?_
  · calc (⊤ : unit ⟶ A) ≫ ((⊤ : A ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ B)) ≫ (⊤ : B ⟶ unit)
        = ((⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)) ≫ Z.1 ≫ ((⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit)) := by
          simp only [Category.assoc]
      _ ≤ (⊤ : unit ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ unit) :=
          le_trans (comp_mono_left le_top _) (comp_mono_right _ (comp_mono_right _ le_top))
      _ = Z.1 := Z.2
  · have hZ2 : Z.1 ≫ Z.1 = Z.1 := by rw [Z.2.comp_eq_inf Z.2, inf_idem]
    have hL : Z.1 ≤ (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) :=
      le_trans hZ (comp_mono_right (⊤ : unit ⟶ A) le_top)
    have hR : Z.1 ≤ (⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit) :=
      le_trans hZ (by change _ ≫ _ ≫ _ ≤ _; rw [← Category.assoc]; exact comp_mono_left le_top _)
    calc Z.1 = Z.1 ≫ Z.1 ≫ Z.1 := by rw [hZ2, hZ2]
      _ ≤ ((⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit)) ≫ Z.1 ≫ ((⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit)) :=
          le_trans (comp_mono_left hL _) (comp_mono_right _ (comp_mono_right _ hR))
      _ = (⊤ : unit ⟶ A) ≫ ((⊤ : A ⟶ unit) ≫ Z.1 ≫ (⊤ : unit ⟶ B)) ≫ (⊤ : B ⟶ unit) := by
          simp only [Category.assoc]

/-- Theorem (`JowkarWinter.tex`, lines 321–326): `φ(X) := ⊤_{unit, A} ≫ X ≫ ⊤_{B, unit}` is an
order isomorphism between `Ideal A B` and the principal down-set `Set.Iic (φ ⊤_{AB})` in
`Ideal unit unit`. -/
def isoRelativeUnit {unit : R} (hunit : IsUnit unit) (A B : R) :
    Ideal A B ≃o Set.Iic (toUnit hunit (⊤ : Ideal A B)) where
  toFun X := ⟨toUnit hunit X, toUnit_le_toUnit_top hunit X⟩
  invFun Z := fromUnit Z.1
  left_inv X := fromUnit_toUnit hunit X
  right_inv Z := Subtype.ext (toUnit_fromUnit_of_le hunit Z.2)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h ↦ ?_, fun h ↦ comp_mono_right _ (comp_mono_left h _)⟩
    have h' := comp_mono_right (⊤ : A ⟶ unit) (comp_mono_left h (⊤ : unit ⟶ B))
    change (fromUnit (toUnit hunit X)).1 ≤ (fromUnit (toUnit hunit Y)).1 at h'
    rwa [fromUnit_toUnit hunit X, fromUnit_toUnit hunit Y] at h'

/-- Theorem (`JowkarWinter.tex`, lines 321–326): `φ` preserves relative pseudo-complements, i.e.,
`φ(X ⇨ Y) = φ(X) →_{φ(⊤_{AB})} φ(Y)`. -/
theorem toUnit_himp {unit : R} (hunit : IsUnit unit) {A B : R} (X Y : Ideal A B) :
    toUnit hunit (X ⇨ Y) =
      relHimp (toUnit hunit (⊤ : Ideal A B)) (toUnit hunit X) (toUnit hunit Y) := by
  let _ := heytingAlgebraIic (toUnit hunit (⊤ : Ideal A B))
  let e := isoRelativeUnit hunit A B
  have h1 : e (X ⇨ Y) = e X ⇨ e Y := le_antisymm
    (le_himp_iff.mpr <| by
      rw [← OrderIso.map_inf e, e.map_rel_iff]; exact inf_comm (X ⇨ Y) X ▸ inf_himp_le)
    (by
      have h2 : e.symm (e X ⇨ e Y) ≤ X ⇨ Y := le_himp_iff.mpr <| e.map_rel_iff.mp <| by
        rw [OrderIso.map_inf e, e.apply_symm_apply]; exact inf_comm (e X ⇨ e Y) (e X) ▸ inf_himp_le
      simpa using e.monotone h2)
  exact congrArg Subtype.val h1

/-- `JowkarWinter.tex`, lines 392–393: if `⊤_{unit, A} ≫ ⊤_{A, unit} = ⊤_{unit, unit}` and
`⊤_{unit, B} ≫ ⊤_{B, unit} = ⊤_{unit, unit}`, then `φ(⊤_{AB}) = ⊤_{unit, unit}`. -/
theorem toUnit_top_eq_top {unit : R} (hunit : IsUnit unit) {A B : R}
    (hA : (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) = (⊤ : unit ⟶ unit))
    (hB : (⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit) = (⊤ : unit ⟶ unit)) :
    toUnit hunit (⊤ : Ideal A B) = (⊤ : Ideal unit unit) := by
  ext
  change (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ unit) = ⊤
  rw [top_eq_top_unit_comp hunit A B, ← Category.assoc, ← Category.assoc, hA,
    Category.assoc, hB, top_comp_top_left]

/-- `JowkarWinter.tex`, lines 392–393: when `⊤_{unit, A} ≫ ⊤_{A, unit} = ⊤_{unit, unit}` and
`⊤_{unit, B} ≫ ⊤_{B, unit} = ⊤_{unit, unit}`, `φ` is an order isomorphism (and hence Heyting
algebra isomorphism) between `Ideal A B` and `Ideal unit unit`. -/
def isoUnit {unit : R} (hunit : IsUnit unit) {A B : R}
    (hA : (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) = (⊤ : unit ⟶ unit))
    (hB : (⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit) = (⊤ : unit ⟶ unit)) :
    Ideal A B ≃o Ideal unit unit where
  toFun := toUnit hunit
  invFun := fromUnit
  left_inv := fromUnit_toUnit hunit
  right_inv _ := toUnit_fromUnit_of_le hunit
    (le_trans le_top (toUnit_top_eq_top hunit hA hB).ge)
  map_rel_iff' := (isoRelativeUnit hunit A B).map_rel_iff'

/-- `isoUnit` preserves Heyting implication: `φ(X ⇨ Y) = φ(X) ⇨ φ(Y)`. -/
theorem isoUnit_himp {unit : R} (hunit : IsUnit unit) {A B : R}
    (hA : (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) = (⊤ : unit ⟶ unit))
    (hB : (⊤ : unit ⟶ B) ≫ (⊤ : B ⟶ unit) = (⊤ : unit ⟶ unit))
    (X Y : Ideal A B) :
    isoUnit hunit hA hB (X ⇨ Y) = isoUnit hunit hA hB X ⇨ isoUnit hunit hA hB Y := by
  change toUnit hunit (X ⇨ Y) = toUnit hunit X ⇨ toUnit hunit Y
  rw [toUnit_himp hunit X Y, toUnit_top_eq_top hunit hA hB, relHimp_def, inf_top_eq]

/-- `JowkarWinter.tex`, lines 394–395 & 992–993: in a uniform Heyting allegory with a unit, the
Heyting algebras of ideals `Ideal A B` and `Ideal C D` are order-isomorphic (and hence isomorphic
as Heyting algebras) for all objects `A, B, C, D`. -/
def isoOfUniform {unit : R} (hunit : IsUnit unit) (hunif : IsUniformAllegory R)
    (A B C D : R) : Ideal A B ≃o Ideal C D :=
  (isoUnit hunit (hunif unit A unit) (hunif unit B unit)).trans
    (isoUnit hunit (hunif unit C unit) (hunif unit D unit)).symm

/-- `isoOfUniform` preserves Heyting implication: `e (X ⇨ Y) = e X ⇨ e Y`. -/
theorem isoOfUniform_himp {unit : R} (hunit : IsUnit unit) (hunif : IsUniformAllegory R)
    {A B C D : R} (X Y : Ideal A B) :
    isoOfUniform hunit hunif A B C D (X ⇨ Y) =
      isoOfUniform hunit hunif A B C D X ⇨ isoOfUniform hunit hunif A B C D Y := by
  let e := isoOfUniform hunit hunif A B C D
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← OrderIso.map_inf e, e.map_rel_iff]
    exact inf_comm (X ⇨ Y) X ▸ inf_himp_le
  · have h : e.symm (e X ⇨ e Y) ≤ X ⇨ Y := by
      rw [le_himp_iff]
      have h' : e (e.symm (e X ⇨ e Y) ⊓ X) ≤ e Y := by
        rw [OrderIso.map_inf e, e.apply_symm_apply]
        exact inf_comm (e X ⇨ e Y) (e X) ▸ inf_himp_le
      exact e.map_rel_iff.mp h'
    simpa using e.monotone h

end Ideal

end Ideals

end HeytingAllegory

end Papers.arxiv_2608_16777
