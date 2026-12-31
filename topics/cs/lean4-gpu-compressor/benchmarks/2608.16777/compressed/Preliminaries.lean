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

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Heyting.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.TFAE

/-!
# Preliminaries on Complete Heyting Algebras and Heyting Allegories

Formalizes Section 2 of Jowkar and Winter (`arXiv:2608.16777`): relative Heyting algebras on
principal down-sets, arrow operations on elements of a complete Heyting algebra, Heyting
allegories, basic relational calculus identities, units, and uniformity.

## Main declarations

- `relHimp`: relative pseudo-complement `x →_z y := (x ⇨ y) ⊓ z` in a Heyting algebra.
- `completeLatticeIic`, `heytingAlgebraIic`: complete Heyting algebra on `Set.Iic z`.
- `arrowUp`, `arrowDown`: truth-value arrow operations `u^{↑_x}` and `u^{↓_x}`.
- `HeytingAllegory`: category with Heyting-algebra hom-sets, converse, modular law, and
  left residuals.
- `IsTotal`, `IsUnit`, `IsUniformAllegory`: totality, unit objects, and uniformity.

## Source correspondence

- `JowkarWinter.tex`, Section 2, Lemma (lines 110–115): `heytingAlgebraIic`.
- `JowkarWinter.tex`, Section 2, `Lem:ArrowComponents`: `arrowUp_iSup`, `arrowUp_inf`,
  `arrowUp_inf_arrowDown`.
- `JowkarWinter.tex`, Section 2.1, `Def:HeytingAllegory`: `HeytingAllegory`.
- `JowkarWinter.tex`, Section 2.1, `Lem:Basics`: `HeytingAllegory.top_comp_top_left`,
  `HeytingAllegory.top_comp_top_right`, `HeytingAllegory.inf_comp_top_comp`,
  `HeytingAllegory.comp_top_inf_top_comp`, `HeytingAllegory.le_comp_conv_comp`.
- `JowkarWinter.tex`, Section 2.1, `Lem:TopUnit`: `HeytingAllegory.top_eq_top_unit_comp`.
- `JowkarWinter.tex`, Section 2.1, `Def:uniform` & `Lem:uniform`: `IsUniformAllegory`,
  `HeytingAllegory.isUniformAllegory_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16777

open CategoryTheory

universe v u

/-! ### Relative Heyting Algebras and Truth-Value Arrow Operations -/

section RelativeHeyting

variable {H : Type*} [HeytingAlgebra H]

/-- The relative pseudo-complement `x →_z y := (x ⇨ y) ⊓ z` on a Heyting algebra `H`. -/
@[expose]
def relHimp (z x y : H) : H :=
  (x ⇨ y) ⊓ z

/-- Unfolding lemma for `relHimp`. -/
lemma relHimp_def (z x y : H) : relHimp z x y = (x ⇨ y) ⊓ z :=
  rfl

/-- Characterization of inequalities below `relHimp z x y` inside `Set.Iic z`. -/
lemma le_relHimp_iff {z u x y : H} (hu : u ≤ z) :
    u ≤ relHimp z x y ↔ u ⊓ x ≤ y := by
  rw [relHimp_def, le_inf_iff, le_himp_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu⟩⟩

end RelativeHeyting

section CompleteRelativeHeyting

/-- Complete lattice instance on the principal down-set `Set.Iic z` of a complete lattice,
with top element `z` and infimum truncated by `⊓ z`. -/
@[expose, instance_reducible]
noncomputable def completeLatticeIic {H : Type*} [CompleteLattice H] (z : H) :
    CompleteLattice (Set.Iic z) where
  top := ⟨z, le_rfl⟩
  le_top a := a.2
  bot := ⟨⊥, bot_le⟩
  bot_le _ := bot_le
  sup a b := ⟨a.1 ⊔ b.1, sup_le a.2 b.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hac hbc := sup_le hac hbc
  inf a b := ⟨a.1 ⊓ b.1, le_trans inf_le_left a.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hab hac := le_inf hab hac
  sSup S := ⟨⨆ a ∈ S, a.1, iSup₂_le fun a _ ↦ a.2⟩
  isLUB_sSup _ :=
    ⟨fun _ ha ↦ le_biSup (fun x : Set.Iic z ↦ x.1) ha,
     fun _ hb ↦ iSup₂_le fun _ ha ↦ hb ha⟩
  sInf S := ⟨(⨅ a ∈ S, a.1) ⊓ z, inf_le_right⟩
  isGLB_sInf _ :=
    ⟨fun _ ha ↦ Subtype.mk_le_mk.mpr
       (le_trans inf_le_left (biInf_le (fun x : Set.Iic z ↦ x.1) ha)),
     fun b hb ↦ Subtype.mk_le_mk.mpr (le_inf (le_iInf₂ fun _ ha ↦ hb ha) b.2)⟩

/-- Relative Heyting algebra structure on the principal down-set `Set.Iic z` of a Heyting
algebra (`JowkarWinter.tex`, Lemma at lines 110–115). -/
@[expose, instance_reducible]
def heytingAlgebraIic {H : Type*} [HeytingAlgebra H] (z : H) :
    HeytingAlgebra (Set.Iic z) where
  sup a b := ⟨a.1 ⊔ b.1, sup_le a.2 b.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hac hbc := sup_le hac hbc
  inf a b := ⟨a.1 ⊓ b.1, le_trans inf_le_left a.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hab hac := le_inf hab hac
  top := ⟨z, le_rfl⟩
  le_top a := a.2
  bot := ⟨⊥, bot_le⟩
  bot_le _ := bot_le
  himp x y := ⟨relHimp z x.1 y.1, inf_le_right⟩
  le_himp_iff u _ _ := le_relHimp_iff u.2
  compl x := ⟨relHimp z x.1 ⊥, inf_le_right⟩
  himp_bot _ := rfl

end CompleteRelativeHeyting

section ArrowValues

variable {H : Type*} [Order.Frame H]

/-- Upward truth-value arrow operation `u^{↑_x}`: maps `u` to `x` if `u ≠ ⊥`, else `⊥`. -/
noncomputable def arrowUp (x u : H) : H := by
  classical
  exact if u ≠ ⊥ then x else ⊥

/-- Downward truth-value arrow operation `u^{↓_x}`: maps `u` to `x` if `x ≤ u`, else `⊥`. -/
noncomputable def arrowDown (x u : H) : H := by
  classical
  exact if x ≤ u then x else ⊥

/-- Unfolding lemma for `arrowUp`. -/
lemma arrowUp_def (x u : H) [Decidable (u ≠ ⊥)] :
    arrowUp x u = if u ≠ ⊥ then x else ⊥ := by
  unfold arrowUp
  congr

/-- Unfolding lemma for `arrowDown`. -/
lemma arrowDown_def (x u : H) [Decidable (x ≤ u)] :
    arrowDown x u = if x ≤ u then x else ⊥ := by
  unfold arrowDown
  congr

@[simp]
lemma arrowUp_bot (x : H) : arrowUp x ⊥ = ⊥ := by
  classical
  rw [arrowUp_def]
  simp

lemma arrowUp_of_ne_bot {x u : H} (hu : u ≠ ⊥) : arrowUp x u = x := by
  classical
  rw [arrowUp_def]
  simp [hu]

lemma arrowUp_le (x u : H) : arrowUp x u ≤ x := by
  classical
  rw [arrowUp_def]
  split_ifs <;> simp

lemma arrowDown_of_le {x u : H} (hx : x ≤ u) : arrowDown x u = x := by
  classical
  rw [arrowDown_def]
  simp [hx]

lemma arrowDown_of_not_le {x u : H} (hx : ¬ x ≤ u) : arrowDown x u = ⊥ := by
  classical
  rw [arrowDown_def]
  simp [hx]

lemma arrowDown_le (x u : H) : arrowDown x u ≤ x := by
  classical
  rw [arrowDown_def]
  split_ifs <;> simp

/-- `Lem:ArrowComponents` (1): `arrowUp x` distributes over arbitrary suprema. -/
theorem arrowUp_iSup {ι : Type*} (x : H) (u : ι → H) :
    arrowUp x (⨆ i, u i) = ⨆ i, arrowUp x (u i) := by
  by_cases h : (⨆ i, u i) = ⊥
  · rw [h, arrowUp_bot, eq_comm, iSup_eq_bot]
    exact fun i ↦ by rw [le_bot_iff.mp (show u i ≤ ⊥ from h ▸ le_iSup u i), arrowUp_bot]
  · rw [arrowUp_of_ne_bot h]
    have ⟨i₀, hi₀⟩ : ∃ i, u i ≠ ⊥ := by
      by_contra hall; push Not at hall; exact h (iSup_eq_bot.mpr hall)
    exact le_antisymm ((arrowUp_of_ne_bot (x := x) hi₀).symm.trans_le
      (le_iSup (fun i ↦ arrowUp x (u i)) i₀)) (iSup_le fun i ↦ arrowUp_le x (u i))

/-- `Lem:ArrowComponents` (2): `(u^{↑_x}) ⊓ y = u^{↑_{x ⊓ y}}`. -/
theorem arrowUp_inf (u x y : H) :
    arrowUp x u ⊓ y = arrowUp (x ⊓ y) u := by
  by_cases hu : u = ⊥
  · simp [hu]
  · rw [arrowUp_of_ne_bot hu, arrowUp_of_ne_bot hu]

/-- `Lem:ArrowComponents` (3): `(u ⊓ v^{↓_y})^{↑_x} = u^{↑_x} ⊓ v^{↓_y}` for `u ≤ x ≤ y`. -/
theorem arrowUp_inf_arrowDown {u v x y : H} (hu : u ≤ x) (hxy : x ≤ y) :
    arrowUp x (u ⊓ arrowDown y v) = arrowUp x u ⊓ arrowDown y v := by
  by_cases hu0 : u = ⊥
  · simp [hu0]
  · by_cases hvy : y ≤ v
    · rw [arrowDown_of_le hvy]
      have huy : u ⊓ y = u := inf_eq_left.mpr (le_trans hu hxy)
      rw [huy, arrowUp_of_ne_bot hu0, inf_eq_left.mpr hxy]
    · rw [arrowDown_of_not_le hvy, inf_bot_eq, arrowUp_bot, inf_bot_eq]

end ArrowValues

/-! ### Heyting Allegories -/

/-- A Heyting allegory is a category whose hom-sets are Heyting algebras, equipped with an
involutive anti-multiplicative monotone converse operation, satisfying the modular law and
having left residuals (`JowkarWinter.tex`, `Def:HeytingAllegory`). -/
class HeytingAllegory (R : Type u) : Type max u (v + 1) extends Category.{v} R where
  /-- Each hom-set `A ⟶ B` is a Heyting algebra. -/
  homHeytingAlgebra : ∀ A B : R, HeytingAlgebra (A ⟶ B)
  /-- Converse (transposition) of a morphism `Q : A ⟶ B`. -/
  conv : ∀ {A B : R}, (A ⟶ B) → (B ⟶ A)
  /-- Converse is monotone. -/
  conv_mono : ∀ {A B : R} {Q Q' : A ⟶ B}, Q ≤ Q' → conv Q ≤ conv Q'
  /-- Converse reverses composition. -/
  conv_comp : ∀ {A B C : R} (Q : A ⟶ B) (S : B ⟶ C), conv (Q ≫ S) = conv S ≫ conv Q
  /-- Converse is an involution. -/
  conv_conv : ∀ {A B : R} (Q : A ⟶ B), conv (conv Q) = Q
  /-- Modular law: `(Q ≫ S) ⊓ T ≤ Q ≫ (S ⊓ (conv Q ≫ T))`. -/
  modular_law : ∀ {A B C : R} (Q : A ⟶ B) (S : B ⟶ C) (T : A ⟶ C),
    (Q ≫ S) ⊓ T ≤ Q ≫ (S ⊓ (conv Q ≫ T))
  /-- Left residual `lres S T` (`S / T`) of `S : A ⟶ C` and `T : B ⟶ C`. -/
  lres : ∀ {A B C : R}, (A ⟶ C) → (B ⟶ C) → (A ⟶ B)
  /-- Adjunction defining the left residual: `X ≫ T ≤ S ↔ X ≤ lres S T`. -/
  comp_le_iff_le_lres : ∀ {A B C : R} (X : A ⟶ B) (T : B ⟶ C) (S : A ⟶ C),
    X ≫ T ≤ S ↔ X ≤ lres S T

/-- Every hom-set in a Heyting allegory carries a Heyting algebra structure. -/
scoped instance instHeytingAlgebraHom {R : Type u} [HeytingAllegory.{v} R] (A B : R) :
    HeytingAlgebra (A ⟶ B) :=
  HeytingAllegory.homHeytingAlgebra A B

namespace HeytingAllegory

section Basics

variable {R : Type u} [HeytingAllegory.{v} R]

/-- Left composition with a fixed morphism `S : B ⟶ C` is a lower adjoint to `lres · S`. -/
lemma galoisConnection_comp_left {A B C : R} (S : B ⟶ C) :
    GaloisConnection (fun X : A ⟶ B ↦ X ≫ S) (fun T : A ⟶ C ↦ lres T S) :=
  fun X T ↦ comp_le_iff_le_lres X S T

/-- Right composition with a fixed morphism `Q : A ⟶ B` is a lower adjoint. -/
lemma galoisConnection_comp_right {A B C : R} (Q : A ⟶ B) :
    GaloisConnection (fun Y : B ⟶ C ↦ Q ≫ Y)
      (fun T : A ⟶ C ↦ conv (lres (conv T) (conv Q))) := by
  intro Y T
  calc Q ≫ Y ≤ T ↔ conv (Q ≫ Y) ≤ conv T :=
        ⟨fun h ↦ conv_mono h, fun h ↦ by simpa [conv_conv] using conv_mono h⟩
    _ ↔ conv Y ≫ conv Q ≤ conv T := by rw [conv_comp]
    _ ↔ conv Y ≤ lres (conv T) (conv Q) := comp_le_iff_le_lres (conv Y) (conv Q) (conv T)
    _ ↔ Y ≤ conv (lres (conv T) (conv Q)) :=
        ⟨fun h ↦ by simpa [conv_conv] using conv_mono h,
         fun h ↦ by simpa [conv_conv] using conv_mono h⟩

/-- Converse is an order isomorphism `(A ⟶ B) ≃o (B ⟶ A)`. -/
def convOrderIso (A B : R) : (A ⟶ B) ≃o (B ⟶ A) where
  toFun := conv
  invFun := conv
  left_inv := conv_conv
  right_inv := conv_conv
  map_rel_iff' :=
    ⟨fun h ↦ by simpa [conv_conv] using conv_mono h, fun h ↦ conv_mono h⟩

@[simp]
lemma conv_bot (A B : R) : conv (⊥ : A ⟶ B) = (⊥ : B ⟶ A) :=
  (convOrderIso A B).map_bot

@[simp]
lemma conv_top (A B : R) : conv (⊤ : A ⟶ B) = (⊤ : B ⟶ A) :=
  (convOrderIso A B).map_top

@[simp]
lemma conv_inf {A B : R} (Q S : A ⟶ B) : conv (Q ⊓ S) = conv Q ⊓ conv S :=
  (convOrderIso A B).map_inf Q S

@[simp]
lemma conv_sup {A B : R} (Q S : A ⟶ B) : conv (Q ⊔ S) = conv Q ⊔ conv S :=
  (convOrderIso A B).map_sup Q S

@[simp]
lemma bot_comp {A B C : R} (S : B ⟶ C) : (⊥ : A ⟶ B) ≫ S = ⊥ :=
  (galoisConnection_comp_left S).l_bot

@[simp]
lemma comp_bot {A B C : R} (Q : A ⟶ B) : Q ≫ (⊥ : B ⟶ C) = ⊥ :=
  (galoisConnection_comp_right Q).l_bot

lemma sup_comp {A B C : R} (Q₁ Q₂ : A ⟶ B) (S : B ⟶ C) :
    (Q₁ ⊔ Q₂) ≫ S = (Q₁ ≫ S) ⊔ (Q₂ ≫ S) :=
  (galoisConnection_comp_left S).l_sup

lemma comp_sup {A B C : R} (Q : A ⟶ B) (S₁ S₂ : B ⟶ C) :
    Q ≫ (S₁ ⊔ S₂) = (Q ≫ S₁) ⊔ (Q ≫ S₂) :=
  (galoisConnection_comp_right Q).l_sup

lemma comp_mono_left {A B C : R} {Q₁ Q₂ : A ⟶ B} (h : Q₁ ≤ Q₂) (S : B ⟶ C) :
    Q₁ ≫ S ≤ Q₂ ≫ S :=
  (galoisConnection_comp_left S).monotone_l h

lemma comp_mono_right {A B C : R} (Q : A ⟶ B) {S₁ S₂ : B ⟶ C} (h : S₁ ≤ S₂) :
    Q ≫ S₁ ≤ Q ≫ S₂ :=
  (galoisConnection_comp_right Q).monotone_l h

/-- Dual modular law obtained from `modular_law` via converse involution. -/
lemma dual_modular_law {A B C : R} (Q : A ⟶ B) (S : B ⟶ C) (T : A ⟶ C) :
    (Q ≫ S) ⊓ T ≤ (Q ⊓ (T ≫ conv S)) ≫ S := by
  have h1 : (conv S ≫ conv Q) ⊓ conv T ≤ conv S ≫ (conv Q ⊓ (conv (conv S) ≫ conv T)) :=
    modular_law (conv S) (conv Q) (conv T)
  have h2 := conv_mono h1
  simpa [conv_comp, conv_inf, conv_conv] using h2

/-- `Lem:Basics` (1b): `⊤_{AB} ≫ ⊤_{BB} = ⊤_{AB}`. -/
@[simp]
theorem top_comp_top_right (A B : R) :
    (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ B) = (⊤ : A ⟶ B) := by
  refine le_antisymm le_top ?_
  calc (⊤ : A ⟶ B)
      = ((⊤ : A ⟶ B) ≫ 𝟙 B) ⊓ (⊤ : A ⟶ B) := by simp
    _ ≤ (⊤ : A ⟶ B) ≫ (𝟙 B ⊓ (conv (⊤ : A ⟶ B) ≫ (⊤ : A ⟶ B))) :=
        modular_law (⊤ : A ⟶ B) (𝟙 B) (⊤ : A ⟶ B)
    _ ≤ (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ B) := comp_mono_right _ le_top

/-- `Lem:Basics` (1a): `⊤_{AA} ≫ ⊤_{AB} = ⊤_{AB}`. -/
@[simp]
theorem top_comp_top_left (A B : R) :
    (⊤ : A ⟶ A) ≫ (⊤ : A ⟶ B) = (⊤ : A ⟶ B) := by
  have h := congrArg conv (top_comp_top_right B A)
  rw [conv_comp, conv_top, conv_top] at h
  exact h

/-- `Lem:Basics` (2): `(Q ⊓ (R' ≫ ⊤_{BC})) ≫ S = (Q ≫ S) ⊓ (R' ≫ ⊤_{BD})`. -/
theorem inf_comp_top_comp {A B C D : R} (Q : A ⟶ C) (R' : A ⟶ B) (S : C ⟶ D) :
    (Q ⊓ (R' ≫ (⊤ : B ⟶ C))) ≫ S = (Q ≫ S) ⊓ (R' ≫ (⊤ : B ⟶ D)) := by
  refine le_antisymm (le_inf (comp_mono_left inf_le_left S) ?_) ?_
  · refine (comp_mono_left inf_le_right S).trans ?_
    rw [Category.assoc]; exact comp_mono_right R' le_top
  · refine (dual_modular_law Q S _).trans ?_
    rw [Category.assoc]
    exact comp_mono_left (inf_le_inf_left Q (comp_mono_right R' le_top)) S

/-- `Lem:Basics` (3): `(Q ≫ ⊤_{BD}) ⊓ (⊤_{AC} ≫ R') = Q ≫ ⊤_{BC} ≫ R'`. -/
theorem comp_top_inf_top_comp {A B C D : R} (Q : A ⟶ B) (R' : C ⟶ D) :
    (Q ≫ (⊤ : B ⟶ D)) ⊓ ((⊤ : A ⟶ C) ≫ R') = Q ≫ (⊤ : B ⟶ C) ≫ R' := by
  have h := inf_comp_top_comp (⊤ : A ⟶ C) Q R'
  rw [inf_of_le_right le_top, Category.assoc, inf_comm] at h
  exact h.symm

/-- `Lem:Basics` (4): `Q ≤ Q ≫ conv Q ≫ Q`. -/
theorem le_comp_conv_comp {A B : R} (Q : A ⟶ B) :
    Q ≤ Q ≫ conv Q ≫ Q := by
  calc Q = (Q ≫ 𝟙 B) ⊓ Q := by simp
    _ ≤ Q ≫ (𝟙 B ⊓ (conv Q ≫ Q)) := modular_law Q (𝟙 B) Q
    _ ≤ Q ≫ (conv Q ≫ Q) := comp_mono_right Q inf_le_right

/-! ### Totality, Unit Objects, and Uniformity -/

/-- A relation `Q : A ⟶ B` is total iff `𝟙 A ≤ Q ≫ conv Q` (`JowkarWinter.tex`, line 219). -/
@[expose]
def IsTotal {A B : R} (Q : A ⟶ B) : Prop :=
  𝟙 A ≤ Q ≫ conv Q

/-- Total relations satisfy `Q ≫ ⊤_{BC} = ⊤_{AC}` (`JowkarWinter.tex`, line 220). -/
lemma IsTotal.comp_top {A B : R} {Q : A ⟶ B} (hQ : IsTotal Q) (C : R) :
    Q ≫ (⊤ : B ⟶ C) = (⊤ : A ⟶ C) := by
  refine le_antisymm le_top ?_
  calc (⊤ : A ⟶ C) = 𝟙 A ≫ (⊤ : A ⟶ C) := (Category.id_comp _).symm
    _ ≤ (Q ≫ conv Q) ≫ (⊤ : A ⟶ C) := comp_mono_left hQ _
    _ = Q ≫ (conv Q ≫ (⊤ : A ⟶ C)) := Category.assoc _ _ _
    _ ≤ Q ≫ (⊤ : B ⟶ C) := comp_mono_right Q le_top

/-- An object `unit` of a Heyting allegory is a unit iff `⊤_{unit, unit} = 𝟙 unit` and
`⊤_{A, unit}` is total for every object `A` (`JowkarWinter.tex`, Definition at line 224). -/
@[expose]
def IsUnit (unit : R) : Prop :=
  (⊤ : unit ⟶ unit) = 𝟙 unit ∧ ∀ A : R, IsTotal (⊤ : A ⟶ unit)

/-- `Lem:TopUnit`: in a Heyting allegory with a unit `unit`,
`⊤_{AB} = ⊤_{A, unit} ≫ ⊤_{unit, B}`. -/
theorem top_eq_top_unit_comp {unit : R} (hunit : IsUnit unit) (A B : R) :
    (⊤ : A ⟶ B) = (⊤ : A ⟶ unit) ≫ (⊤ : unit ⟶ B) :=
  ((hunit.2 A).comp_top B).symm

/-- A Heyting allegory is uniform iff `⊤_{AB} ≫ ⊤_{BC} = ⊤_{AC}` for all objects `A, B, C`
(`JowkarWinter.tex`, `Def:uniform`). -/
@[expose]
def IsUniformAllegory (R : Type u) [HeytingAllegory.{v} R] : Prop :=
  ∀ A B C : R, (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ C) = (⊤ : A ⟶ C)

/-- `Lem:uniform`: characterizations of uniformity in a Heyting allegory with a unit `unit`. -/
theorem isUniformAllegory_tfae {unit : R} (hunit : IsUnit unit) :
    List.TFAE
      [ IsUniformAllegory R,
        ∀ A B : R, (⊤ : A ⟶ B) ≫ (⊤ : B ⟶ A) = (⊤ : A ⟶ A),
        ∀ A : R, (⊤ : unit ⟶ A) ≫ (⊤ : A ⟶ unit) = (⊤ : unit ⟶ unit) ] := by
  tfae_have 1 → 2 := fun h A B ↦ h A B A
  tfae_have 2 → 3 := fun h A ↦ h unit A
  tfae_have 3 → 1 := fun h A B C ↦ by
    rw [top_eq_top_unit_comp hunit A B, top_eq_top_unit_comp hunit B C, Category.assoc,
      ← Category.assoc (⊤ : unit ⟶ B), h B, top_comp_top_left, ← top_eq_top_unit_comp hunit A C]
  tfae_finish

end Basics

end HeytingAllegory

end Papers.arxiv_2608_16777
