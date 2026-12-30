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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2608_16777.RelH
import Mathlib.Tactic.FinCases

/-!
# Finite Heyting Algebra Counterexamples in `Rel(H)`

Formalizes the finite six-element complete Heyting algebra `ExampleHeyting` and all concrete
matrix counterexamples from Section 3 of Jowkar and Winter (`arXiv:2608.16777`), together with
genuine-carrier counterexamples to the literal printed statements of `Lem:RelHobjectuniform`
and `Th:RelHArrow` (2) / `Def:Arrow` (2), verified under standard Lean axioms.

## Main declarations

- `ExampleHeyting`: the six-element complete Heyting algebra (`Order.Frame`) with elements
  `zero`, `a`, `b`, `c`, `d`, `one`.
- `counterexampleUniformObj`, `isUniformObject_counterexampleUniformObj`,
  `counterexampleUniformObj_val_ne_const_iSup`: uniform object with valuation `![zero, one]`
  refuting the literal statement of `Lem:RelHobjectuniform`.
- `exA`, `exB`, `exC`, `exC'`, `exB'`, `exQ`, `exR`, `exR₁`, `exQ₂`, `exR₂`: finite objects and
  matrix relations showing that uniformity of `(B, β)` (`ex1_lhs_ne_rhs`,
  `ex1_lhs_ne_printed_rhs`) and uniformity of `(C, γ)` (`ex2_lhs_ne_rhs`,
  `ex2_lhs_ne_printed_rhs`) cannot be dropped in `Th:RelHArrow` (2).
- `exU1`, `exUd`, `exQ₃`, `exR₃`, `ex3_up_comp_down_ne`, `ex3_literal_relHArrow2_counterexample`,
  `ex3_literal_arrowBasics5_counterexample`: singleton uniform objects showing that
  `up (Q ≫ down R) = up Q ≫ down R` fails in `Rel^u(H)` and refuting the literal printed
  right-hand sides of `Th:RelHArrow` (2) / `Def:Arrow` (2) and `Lem:ArrowBasics` (5).
- `exA'`, `exQ₄`, `not_isUniformObject_exA'`, `exQ₄_ne_bot`, `isIdeal_exQ₄`, `relUp_exQ₄_ne_top`:
  non-zero endomorphism ideal on a non-uniform object whose upward arrow is not `⊤`.

## Source correspondence

- `JowkarWinter.tex`, Section 3, Figure 1 (`fig:HeytingExample`, lines 678–687): `ExampleHeyting`,
  `ExampleHeyting.himp_eq_sSup`, `ExampleHeyting.hasse_relations`.
- `JowkarWinter.tex`, Section 3 (lines 710–741): `exA`, `exB`, `exC`, `exQ`, `exR`, `exQ_comp_exR`.
- `JowkarWinter.tex`, Section 3, Example 1 (lines 742–818): `exC'`, `exR₁`,
  `isUniformObject_exC'`, `not_isUniformObject_exB`, `ex1_lhs_ne_rhs`, `ex1_lhs_ne_printed_rhs`.
- `JowkarWinter.tex`, Section 3, Example 2 (lines 819–896): `exB'`, `exQ₂`, `exR₂`,
  `isUniformObject_exB'`, `not_isUniformObject_exC`, `ex2_lhs_ne_rhs`, `ex2_lhs_ne_printed_rhs`.
- `JowkarWinter.tex`, Section 3, Example 3 (lines 898–940): `exU1`, `exUd`, `exQ₃`, `exR₃`,
  `isUniformObject_exU1`, `isUniformObject_exUd`, `ex3_up_comp_down_ne`.
- `JowkarWinter.tex`, Section 3, Example 4 (lines 942–975): `exA'`, `exQ₄`,
  `not_isUniformObject_exA'`, `exQ₄_ne_bot`, `isIdeal_exQ₄`, `relUp_exQ₄`, `relUp_exQ₄_ne_top`.

## Formalization Notes

1. `counterexampleUniformObj` (`![zero, one]` on `Fin 2`) is uniform in `Rel(ExampleHeyting)`
   (`isUniformObject_counterexampleUniformObj`), yet its membership map is not constantly equal to
   `⨆ x, α(x) = one` (`counterexampleUniformObj_val_ne_const_iSup`), refuting the literal
   iff-statement of `Lem:RelHobjectuniform` (`JowkarWinter.tex`, lines 565–567).
2. On the uniform singleton objects `exU1 = (PUnit, const one)` and `exUd = (PUnit, const d)` with
   `exQ₃ = a` and `exR₃ = d`, the left-hand side of `Th:RelHArrow` (2) (`JowkarWinter.tex`,
   line 608) evaluates to `⊥` (`zero`) while the literal printed right-hand side
   `(up Q ⊓ (⊤_{AC} ≫ ⊤_{CB})) ≫ down R` evaluates to `d`
   (`ex3_literal_relHArrow2_counterexample`, which also refutes `Def:Arrow` (2) and `Th:LUArrow`
   (2b) in `Rel^u(ExampleHeyting)`), and dually `(conv exR₃, conv exQ₃)` refutes the literal
   printed right-hand side of `Lem:ArrowBasics` (5)
   (`ex3_literal_arrowBasics5_counterexample`). See `README.md#formalization-notes` and
   `relUp_comp_down` in `RelH.lean`.
3. `exEmpty` (`(PEmpty, const one)` in `Rel(ExampleHeyting)`) shows why `H-Rel` (`HRelObj` in
   `RelH.lean`) excludes empty carriers (`JowkarWinter.tex`, lines 668–670, 993–995, and
   1007–1014): `(⊤ : exU1 ⟶ exEmpty) ≫ (⊤ : exEmpty ⟶ exU1) = ⊥ ≠ ⊤` (`exEmpty_top_comp_ne_top`)
   and `(⊤ : exU1 ⟶ exEmpty) = ⊥` (`exEmpty_top_eq_bot`).
-/

public section

namespace Papers.arxiv_2608_16777

open CategoryTheory RelObj

/-! ### The Six-Element Complete Heyting Algebra -/

/-- The six-element finite distributive lattice with elements `0 < a < c < 1`, `0 < b < c < 1`,
and `0 < b < d < 1`, forming a complete Heyting algebra (`Order.Frame`). -/
inductive ExampleHeyting : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

namespace ExampleHeyting

/-- Finite enumeration of all six elements of `ExampleHeyting`. -/
instance instFintype : Fintype ExampleHeyting where
  elems := ⟨Multiset.ofList [.zero, .a, .b, .c, .d, .one], by decide⟩
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> decide

/-- Boolean decision procedure for the partial order on `ExampleHeyting`. -/
@[expose]
def leBool : ExampleHeyting → ExampleHeyting → Bool
  | .zero, _ | _, .one => true
  | .a, .a | .a, .c => true
  | .b, .b | .b, .c | .b, .d => true
  | .c, .c | .d, .d => true
  | _, _ => false

/-- Binary join on `ExampleHeyting`. -/
@[expose]
def sup : ExampleHeyting → ExampleHeyting → ExampleHeyting
  | .zero, y => y
  | x, .zero => x
  | .one, _ | _, .one => .one
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | .d, .d => .d
  | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b => .c
  | .b, .d | .d, .b => .d
  | .a, .d | .d, .a | .c, .d | .d, .c => .one

/-- Binary meet on `ExampleHeyting`. -/
@[expose]
def inf : ExampleHeyting → ExampleHeyting → ExampleHeyting
  | .zero, _ | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .a | .a, .c | .c, .a => .a
  | .b, .b | .b, .c | .c, .b | .b, .d | .d, .b | .c, .d | .d, .c => .b
  | .c, .c => .c
  | .d, .d => .d
  | .a, .b | .b, .a | .a, .d | .d, .a => .zero

/-- Order relation on `ExampleHeyting`. -/
instance instLE : LE ExampleHeyting where le x y := leBool x y = true

/-- Decidability of the order relation on `ExampleHeyting`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : ExampleHeyting → ExampleHeyting → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Partial order structure on `ExampleHeyting`. -/
instance instPartialOrder : PartialOrder ExampleHeyting where
  le := (· ≤ ·)
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- Bounded order structure on `ExampleHeyting` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder ExampleHeyting where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- Distributive lattice structure on `ExampleHeyting`. -/
instance instDistribLattice : DistribLattice ExampleHeyting where
  __ := instPartialOrder
  sup := sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_inf := by decide

/-- Heyting implication on `ExampleHeyting`, computed by folding over all six elements. -/
@[expose]
def himp (x y : ExampleHeyting) : ExampleHeyting :=
  [.zero, .a, .b, .c, .d, .one].foldr (fun z acc ↦ if z ⊓ x ≤ y then z ⊔ acc else acc) ⊥

/-- Heyting algebra structure on `ExampleHeyting`. -/
instance instHeytingAlgebra : HeytingAlgebra ExampleHeyting where
  __ := instDistribLattice
  __ := instBoundedOrder
  himp := himp
  le_himp_iff := by decide
  compl x := himp x ⊥
  himp_bot _ := rfl

/-- Complete lattice structure on the finite bounded lattice `ExampleHeyting`. -/
noncomputable instance instCompleteLattice : CompleteLattice ExampleHeyting :=
  Fintype.toCompleteLattice ExampleHeyting

/-- Complete Heyting algebra (`Order.Frame`) structure on `ExampleHeyting`. -/
noncomputable instance instFrame : Order.Frame ExampleHeyting where
  __ := instCompleteLattice
  __ := instHeytingAlgebra

/-- The bottom element of `ExampleHeyting` is `zero`. -/
@[simp] lemma bot_eq_zero : (⊥ : ExampleHeyting) = .zero := rfl

/-- The top element of `ExampleHeyting` is `one`. -/
@[simp] lemma top_eq_one : (⊤ : ExampleHeyting) = .one := rfl

/-- Heyting implication on `ExampleHeyting` coincides with `sSup { z | z ⊓ x ≤ y }`. -/
theorem himp_eq_sSup (x y : ExampleHeyting) :
    x ⇨ y = sSup { z : ExampleHeyting | z ⊓ x ≤ y } :=
  le_antisymm (le_sSup (himp_inf_le : (x ⇨ y) ⊓ x ≤ y)) (sSup_le fun _ hz ↦ le_himp_iff.mpr hz)

/-- `ExampleHeyting` is nontrivial (`zero ≠ one`). -/
instance instNontrivial : Nontrivial ExampleHeyting :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Verification of the covering order relations and incomparabilities of `ExampleHeyting`. -/
theorem hasse_relations :
    (a ≤ c ∧ b ≤ c ∧ b ≤ d) ∧ (¬ (a ≤ b) ∧ ¬ (b ≤ a)) ∧
      (¬ (a ≤ d) ∧ ¬ (d ≤ a)) ∧ (¬ (c ≤ d) ∧ ¬ (d ≤ c)) := by
  decide

end ExampleHeyting

/-! ### Finite Supremum Helpers for `Rel(ExampleHeyting)` -/

private lemma iSup_fin_two {H : Type*} [CompleteLattice H] (f : Fin 2 → H) :
    (⨆ i : Fin 2, f i) = f 0 ⊔ f 1 := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup f 0) (le_iSup f 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

private lemma iSup_pUnit {H : Type*} [CompleteLattice H] (f : PUnit → H) :
    (⨆ u : PUnit, f u) = f ⟨⟩ := by simp

/-! ### Counterexample to the Literal Statement of `Lem:RelHobjectuniform` -/

/-- Two-element object of `Rel(ExampleHeyting)` with valuation `![zero, one]`. -/
abbrev counterexampleUniformObj : RelObj ExampleHeyting :=
  ⟨Fin 2, ![.zero, .one]⟩

/-- `counterexampleUniformObj` is uniform in `Rel(ExampleHeyting)` because its only non-bottom
value `α(1) = one` equals `⨆ x, α(x) = one`. -/
theorem isUniformObject_counterexampleUniformObj :
    IsUniformObject (relUnit ExampleHeyting) counterexampleUniformObj := by
  rw [isUniformObject_relObj_iff]
  intro i hi
  rw [iSup_fin_two]
  fin_cases i
  · exact absurd rfl hi
  · decide

/-- The valuation of `counterexampleUniformObj` is not constantly equal to `⨆ x, α(x)`. -/
theorem counterexampleUniformObj_val_ne_const_iSup :
    counterexampleUniformObj.val ≠
      fun _ ↦ ⨆ x : Fin 2, counterexampleUniformObj.val x := by
  intro h
  have h0 : counterexampleUniformObj.val 0 = ⨆ x : Fin 2, counterexampleUniformObj.val x :=
    congrFun h 0
  rw [iSup_fin_two] at h0
  revert h0
  decide

/-- Genuine-carrier counterexample to the literal iff-statement of `Lem:RelHobjectuniform`:
`counterexampleUniformObj` is uniform, yet `α ≠ const (⨆ x, α x)`. -/
theorem counterexample_literal_relHobjectuniform :
    IsUniformObject (relUnit ExampleHeyting) counterexampleUniformObj ∧
      counterexampleUniformObj.val ≠
        fun _ ↦ ⨆ x : Fin 2, counterexampleUniformObj.val x :=
  ⟨isUniformObject_counterexampleUniformObj, counterexampleUniformObj_val_ne_const_iSup⟩

/-! ### Matrix Objects and Initial Composition Example -/

/-- Object `(A, α)` on `Fin 2` with `α = ![one, one]`. -/
abbrev exA : RelObj ExampleHeyting := ⟨Fin 2, ![.one, .one]⟩

/-- Object `(B, β)` on `Fin 2` with `β = ![one, c]`. -/
abbrev exB : RelObj ExampleHeyting := ⟨Fin 2, ![.one, .c]⟩

/-- Object `(C, γ)` on `Fin 2` with `γ = ![d, one]`. -/
abbrev exC : RelObj ExampleHeyting := ⟨Fin 2, ![.d, .one]⟩

/-- Uniform object `(C, γ')` on `Fin 2` with `γ' = ![one, one]`. -/
abbrev exC' : RelObj ExampleHeyting := ⟨Fin 2, ![.one, .one]⟩

/-- Uniform object `(B, β')` on `Fin 2` with `β' = ![one, one]`. -/
abbrev exB' : RelObj ExampleHeyting := ⟨Fin 2, ![.one, .one]⟩

/-- Relation `Q : (A, α) ⟶ (B, β)` with matrix `[[a, 0], [0, c]]`. -/
def exQ : exA ⟶ exB := ⟨![![.a, .zero], ![.zero, .c]], by decide⟩

/-- Relation `R : (B, β) ⟶ (C, γ)` with matrix `[[d, 0], [0, c]]`. -/
def exR : exB ⟶ exC := ⟨![![.d, .zero], ![.zero, .c]], by decide⟩

/-- Matrix composition `exQ ≫ exR` evaluates to `[[0, 0], [0, c]]`. -/
theorem exQ_comp_exR :
    exQ ≫ exR = ⟨![![.zero, .zero], ![.zero, .c]], by decide⟩ := by
  ext i j
  simp only [comp_apply, iSup_fin_two]
  fin_cases i <;> fin_cases j <;> decide

/-! ### Example 1: Dropping Uniformity of `(B, β)` -/

/-- Relation `R₁ : (B, β) ⟶ (C, γ')` with the same matrix `[[d, 0], [0, c]]` as `R`. -/
def exR₁ : exB ⟶ exC' := ⟨![![.d, .zero], ![.zero, .c]], by decide⟩

/-- `(C, γ')` is a uniform object in `Rel(ExampleHeyting)`. -/
theorem isUniformObject_exC' : IsUniformObject (relUnit ExampleHeyting) exC' := by
  rw [isUniformObject_relObj_iff]
  intro i _
  rw [iSup_fin_two]
  fin_cases i <;> decide

/-- `(B, β)` is not a uniform object in `Rel(ExampleHeyting)`. -/
theorem not_isUniformObject_exB : ¬ IsUniformObject (relUnit ExampleHeyting) exB := by
  rw [isUniformObject_relObj_iff]
  intro h
  have h1 := h 1 (by decide)
  rw [iSup_fin_two] at h1
  exact absurd h1 (by decide)

/-- Explicit evaluation of `relDown exR₁` to `[[0, 0], [0, c]]`. -/
theorem relDown_exR₁ :
    relDown exR₁ = ⟨![![.zero, .zero], ![.zero, .c]], by decide⟩ := by
  ext i j
  simp only [relDown_apply, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- In Example 1, the left-hand side `up (Q ≫ down R₁) ⊓ (⊤_{AB} ≫ ⊤_{BC'})` equals
`[[0, 0], [0, 1]]`. -/
theorem ex1_lhs_eq :
    relUp (exQ ≫ relDown exR₁) ⊓ ((⊤ : exA ⟶ exB) ≫ (⊤ : exB ⟶ exC')) =
      ⟨![![.zero, .zero], ![.zero, .one]], by decide⟩ := by
  ext i j
  simp only [inf_apply, relUp_apply, comp_apply, relDown_apply,
    top_apply, iSup_fin_two, arrowUp_def, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- In Example 1, the right-hand side `up (Q ⊓ (⊤_{AC'} ≫ ⊤_{C'B})) ≫ down R₁` equals
`[[0, 0], [0, c]]`. -/
theorem ex1_rhs_eq :
    relUp (exQ ⊓ ((⊤ : exA ⟶ exC') ≫ (⊤ : exC' ⟶ exB))) ≫ relDown exR₁ =
      ⟨![![.zero, .zero], ![.zero, .c]], by decide⟩ := by
  ext i j
  simp only [comp_apply, relUp_apply, inf_apply, relDown_apply,
    top_apply, iSup_fin_two, arrowUp_def, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- In Example 1, the literal printed right-hand side `(up Q ⊓ (⊤_{AC'} ≫ ⊤_{C'B})) ≫ down R₁`
also equals `[[0, 0], [0, c]]`. -/
theorem ex1_printed_rhs_eq :
    (relUp exQ ⊓ ((⊤ : exA ⟶ exC') ≫ (⊤ : exC' ⟶ exB))) ≫ relDown exR₁ =
      ⟨![![.zero, .zero], ![.zero, .c]], by decide⟩ := by
  ext i j
  simp only [comp_apply, inf_apply, relUp_apply, relDown_apply,
    top_apply, iSup_fin_two, arrowUp_def, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- Example 1: without uniformity of `(B, β)`, the composition-down arrow identity fails. -/
theorem ex1_lhs_ne_rhs :
    relUp (exQ ≫ relDown exR₁) ⊓ ((⊤ : exA ⟶ exB) ≫ (⊤ : exB ⟶ exC')) ≠
      relUp (exQ ⊓ ((⊤ : exA ⟶ exC') ≫ (⊤ : exC' ⟶ exB))) ≫ relDown exR₁ := by
  rw [ex1_lhs_eq, ex1_rhs_eq]
  intro h
  exact absurd (congrFun (congrFun (congrArg Subtype.val h) 1) 1) (by decide)

/-- Example 1: without uniformity of `(B, β)`, the literal printed equation in `Th:RelHArrow` (2)
also fails. -/
theorem ex1_lhs_ne_printed_rhs :
    relUp (exQ ≫ relDown exR₁) ⊓ ((⊤ : exA ⟶ exB) ≫ (⊤ : exB ⟶ exC')) ≠
      (relUp exQ ⊓ ((⊤ : exA ⟶ exC') ≫ (⊤ : exC' ⟶ exB))) ≫ relDown exR₁ := by
  rw [ex1_lhs_eq, ex1_printed_rhs_eq]
  intro h
  exact absurd (congrFun (congrFun (congrArg Subtype.val h) 1) 1) (by decide)

/-! ### Example 2: Dropping Uniformity of `(C, γ)` -/

/-- Relation `Q₂ : (A, α) ⟶ (B, β')` with the same matrix `[[a, 0], [0, c]]` as `Q`. -/
def exQ₂ : exA ⟶ exB' := ⟨![![.a, .zero], ![.zero, .c]], by decide⟩

/-- Relation `R₂ : (B, β') ⟶ (C, γ)` with the same matrix `[[d, 0], [0, c]]` as `R`. -/
def exR₂ : exB' ⟶ exC := ⟨![![.d, .zero], ![.zero, .c]], by decide⟩

/-- `(B, β')` is a uniform object in `Rel(ExampleHeyting)`. -/
theorem isUniformObject_exB' : IsUniformObject (relUnit ExampleHeyting) exB' := by
  rw [isUniformObject_relObj_iff]
  intro i _
  rw [iSup_fin_two]
  fin_cases i <;> decide

/-- `(C, γ)` is not a uniform object in `Rel(ExampleHeyting)`. -/
theorem not_isUniformObject_exC : ¬ IsUniformObject (relUnit ExampleHeyting) exC := by
  rw [isUniformObject_relObj_iff]
  intro h
  have h0 := h 0 (by decide)
  rw [iSup_fin_two] at h0
  exact absurd h0 (by decide)

/-- Explicit evaluation of `relDown exR₂` to `[[d, 0], [0, 0]]`. -/
theorem relDown_exR₂ :
    relDown exR₂ = ⟨![![.d, .zero], ![.zero, .zero]], by decide⟩ := by
  ext i j
  simp only [relDown_apply, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- In Example 2, the left-hand side `up (Q₂ ≫ down R₂) ⊓ (⊤_{AB'} ≫ ⊤_{B'C})` equals `⊥`
(`[[0, 0], [0, 0]]`). -/
theorem ex2_lhs_eq :
    relUp (exQ₂ ≫ relDown exR₂) ⊓ ((⊤ : exA ⟶ exB') ≫ (⊤ : exB' ⟶ exC)) = ⊥ := by
  ext i j
  simp only [inf_apply, relUp_apply, comp_apply, relDown_apply,
    top_apply, bot_apply, iSup_fin_two, arrowUp_def, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- In Example 2, the right-hand side `up (Q₂ ⊓ (⊤_{AC} ≫ ⊤_{CB'})) ≫ down R₂` equals
`[[d, 0], [0, 0]]`. -/
theorem ex2_rhs_eq :
    relUp (exQ₂ ⊓ ((⊤ : exA ⟶ exC) ≫ (⊤ : exC ⟶ exB'))) ≫ relDown exR₂ =
      ⟨![![.d, .zero], ![.zero, .zero]], by decide⟩ := by
  ext i j
  simp only [comp_apply, relUp_apply, inf_apply, relDown_apply,
    top_apply, iSup_fin_two, arrowUp_def, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- In Example 2, the literal printed right-hand side `(up Q₂ ⊓ (⊤_{AC} ≫ ⊤_{CB'})) ≫ down R₂`
also equals `[[d, 0], [0, 0]]`. -/
theorem ex2_printed_rhs_eq :
    (relUp exQ₂ ⊓ ((⊤ : exA ⟶ exC) ≫ (⊤ : exC ⟶ exB'))) ≫ relDown exR₂ =
      ⟨![![.d, .zero], ![.zero, .zero]], by decide⟩ := by
  ext i j
  simp only [comp_apply, inf_apply, relUp_apply, relDown_apply,
    top_apply, iSup_fin_two, arrowUp_def, arrowDown_def]
  fin_cases i <;> fin_cases j <;> decide

/-- Example 2: without uniformity of `(C, γ)`, the composition-down arrow identity fails. -/
theorem ex2_lhs_ne_rhs :
    relUp (exQ₂ ≫ relDown exR₂) ⊓ ((⊤ : exA ⟶ exB') ≫ (⊤ : exB' ⟶ exC)) ≠
      relUp (exQ₂ ⊓ ((⊤ : exA ⟶ exC) ≫ (⊤ : exC ⟶ exB'))) ≫ relDown exR₂ := by
  rw [ex2_lhs_eq, ex2_rhs_eq]
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [bot_apply] at h00
  exact absurd h00 (by decide)

/-- Example 2: without uniformity of `(C, γ)`, the literal printed equation in `Th:RelHArrow` (2)
also fails. -/
theorem ex2_lhs_ne_printed_rhs :
    relUp (exQ₂ ≫ relDown exR₂) ⊓ ((⊤ : exA ⟶ exB') ≫ (⊤ : exB' ⟶ exC)) ≠
      (relUp exQ₂ ⊓ ((⊤ : exA ⟶ exC) ≫ (⊤ : exC ⟶ exB'))) ≫ relDown exR₂ := by
  rw [ex2_lhs_eq, ex2_printed_rhs_eq]
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [bot_apply] at h00
  exact absurd h00 (by decide)

/-! ### Example 3: Uniform Singletons and Counterexample to Literal `Th:RelHArrow` (2) -/

/-- Uniform singleton object `(PUnit, const one)` in `Rel(ExampleHeyting)`. -/
abbrev exU1 : RelObj ExampleHeyting := ⟨PUnit.{1}, fun _ ↦ .one⟩

/-- Uniform singleton object `(PUnit, const d)` in `Rel(ExampleHeyting)`. -/
abbrev exUd : RelObj ExampleHeyting := ⟨PUnit.{1}, fun _ ↦ .d⟩

/-- Singleton relation `Q₃ : exU1 ⟶ exU1` with entry `a`. -/
def exQ₃ : exU1 ⟶ exU1 := ⟨fun _ _ ↦ .a, fun ⟨⟩ ⟨⟩ ↦ by decide⟩

/-- Singleton relation `R₃ : exU1 ⟶ exUd` with entry `d`. -/
def exR₃ : exU1 ⟶ exUd := ⟨fun _ _ ↦ .d, fun ⟨⟩ ⟨⟩ ↦ by decide⟩

/-- `exU1` is a uniform object in `Rel(ExampleHeyting)`. -/
theorem isUniformObject_exU1 : IsUniformObject (relUnit ExampleHeyting) exU1 := by
  rw [isUniformObject_relObj_iff]
  intro ⟨⟩ _
  rw [iSup_pUnit]

/-- `exUd` is a uniform object in `Rel(ExampleHeyting)`. -/
theorem isUniformObject_exUd : IsUniformObject (relUnit ExampleHeyting) exUd := by
  rw [isUniformObject_relObj_iff]
  intro ⟨⟩ _
  rw [iSup_pUnit]

/-- In Example 3, `relUp (exQ₃ ≫ relDown exR₃)` evaluates to `⊥` (entry `zero`). -/
theorem ex3_up_comp_down_eq : relUp (exQ₃ ≫ relDown exR₃) = ⊥ := by
  ext ⟨⟩ ⟨⟩
  simp only [relUp_apply, comp_apply, relDown_apply, bot_apply,
    iSup_pUnit, arrowUp_def, arrowDown_def]
  decide

/-- In Example 3, `relUp exQ₃ ≫ relDown exR₃` evaluates to `exR₃` (entry `d`). -/
theorem ex3_up_comp_relDown_eq : relUp exQ₃ ≫ relDown exR₃ = exR₃ := by
  ext ⟨⟩ ⟨⟩
  simp only [comp_apply, relUp_apply, relDown_apply,
    iSup_pUnit, arrowUp_def, arrowDown_def]
  decide

/-- Example 3: the arrow-category axiom `up (Q ≫ down R) = up Q ≫ down R` fails in
`Rel(ExampleHeyting)` even when all objects are uniform. -/
theorem ex3_up_comp_down_ne :
    relUp (exQ₃ ≫ relDown exR₃) ≠ relUp exQ₃ ≫ relDown exR₃ := by
  rw [ex3_up_comp_down_eq, ex3_up_comp_relDown_eq]
  intro h
  have hval := congrFun (congrFun (congrArg Subtype.val h) ⟨⟩) ⟨⟩
  rw [bot_apply] at hval
  exact absurd hval (by decide)

/-- Counterexample to the literal printed equation in `Th:RelHArrow` (2), `Def:Arrow` (2), and
`Th:LUArrow` (2b): on the uniform objects `exU1` and `exUd` (both in `Rel^u(ExampleHeyting)`),
the left-hand side is `⊥` (`zero`), whereas the literal printed right-hand side
`(up Q₃ ⊓ (⊤_{U1,Ud} ≫ ⊤_{Ud,U1})) ≫ down R₃` equals `exR₃` (`d`). -/
theorem ex3_literal_relHArrow2_counterexample :
    relUp (exQ₃ ≫ relDown exR₃) ⊓ ((⊤ : exU1 ⟶ exU1) ≫ (⊤ : exU1 ⟶ exUd)) ≠
      (relUp exQ₃ ⊓ ((⊤ : exU1 ⟶ exUd) ≫ (⊤ : exUd ⟶ exU1))) ≫ relDown exR₃ := by
  intro h
  have hval := congrFun (congrFun (congrArg Subtype.val h) ⟨⟩) ⟨⟩
  simp only [inf_apply, comp_apply, relUp_apply, relDown_apply,
    top_apply, iSup_pUnit, arrowUp_def, arrowDown_def] at hval
  exact absurd hval (by decide)

/-- Counterexample to the literal printed equation in `Lem:ArrowBasics` (5) (`JowkarWinter.tex`,
line 1037): taking `Q = conv exR₃ : exUd ⟶ exU1` and `R' = conv exQ₃ : exU1 ⟶ exU1` on the uniform
objects `exUd` and `exU1`, the left-hand side `up (down Q ≫ R') ⊓ (⊤_{Ud,U1} ≫ ⊤_{U1,U1})`
evaluates to `⊥` (`zero`), whereas the literal printed right-hand side
`down Q ≫ (up R' ⊓ (⊤_{U1,Ud} ≫ ⊤_{Ud,U1}))` evaluates to `d`. -/
theorem ex3_literal_arrowBasics5_counterexample :
    relUp (relDown (HeytingAllegory.conv exR₃) ≫ HeytingAllegory.conv exQ₃) ⊓
        ((⊤ : exUd ⟶ exU1) ≫ (⊤ : exU1 ⟶ exU1)) ≠
      relDown (HeytingAllegory.conv exR₃) ≫
        (relUp (HeytingAllegory.conv exQ₃) ⊓ ((⊤ : exU1 ⟶ exUd) ≫ (⊤ : exUd ⟶ exU1))) := by
  intro h
  have hval := congrFun (congrFun (congrArg Subtype.val h) ⟨⟩) ⟨⟩
  simp only [inf_apply, comp_apply, relUp_apply, relDown_apply, conv_apply,
    top_apply, iSup_pUnit, arrowUp_def, arrowDown_def] at hval
  exact absurd hval (by decide)

/-! ### Example 4: Non-Uniform Endomorphism Ideal with `relUp Q ≠ ⊤` -/

/-- Non-uniform object `(A, α')` on `Fin 2` with `α'(0) = a` and `α'(1) = d`. -/
abbrev exA' : RelObj ExampleHeyting := ⟨Fin 2, ![.a, .d]⟩

/-- Endomorphism relation `Q₄ : (A, α') ⟶ (A, α')` with matrix `[[a, 0], [0, 0]]`. -/
def exQ₄ : exA' ⟶ exA' := ⟨![![.a, .zero], ![.zero, .zero]], by decide⟩

/-- `(A, α')` is not a uniform object in `Rel(ExampleHeyting)`. -/
theorem not_isUniformObject_exA' : ¬ IsUniformObject (relUnit ExampleHeyting) exA' := by
  rw [isUniformObject_relObj_iff]
  intro h
  have h0 := h 0 (by decide)
  rw [iSup_fin_two] at h0
  exact absurd h0 (by decide)

/-- The relation `exQ₄` is non-zero. -/
theorem exQ₄_ne_bot : exQ₄ ≠ ⊥ := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  rw [bot_apply] at h00
  exact absurd h00 (by decide)

/-- Explicit verification of `⊤_{A',A'} ≫ exQ₄ ≫ ⊤_{A',A'} = exQ₄`. -/
theorem top_comp_exQ₄_comp_top :
    (⊤ : exA' ⟶ exA') ≫ exQ₄ ≫ (⊤ : exA' ⟶ exA') = exQ₄ := by
  ext i j
  simp only [comp_apply, top_apply, iSup_fin_two]
  fin_cases i <;> fin_cases j <;> decide

/-- `exQ₄` is an ideal relation on `exA'`. -/
theorem isIdeal_exQ₄ : HeytingAllegory.IsIdeal exQ₄ :=
  HeytingAllegory.isIdeal_of_le top_comp_exQ₄_comp_top.le

/-- Applying `relUp` leaves `exQ₄` unchanged (`relUp exQ₄ = exQ₄`). -/
theorem relUp_exQ₄ : relUp exQ₄ = exQ₄ := by
  ext i j
  simp only [relUp_apply, arrowUp_def]
  fin_cases i <;> fin_cases j <;> decide

/-- Example 4: `exQ₄` is a non-zero ideal on the non-uniform object `exA'`, yet
`relUp exQ₄ ≠ ⊤`. -/
theorem relUp_exQ₄_ne_top : relUp exQ₄ ≠ ⊤ := by
  rw [relUp_exQ₄]
  intro h
  have h11 := congrFun (congrFun (congrArg Subtype.val h) 1) 1
  rw [top_apply] at h11
  exact absurd h11 (by decide)

/-! ### Empty-Carrier Obstruction for `H-Rel` -/

/-- Empty-carrier object `(PEmpty, const one)` in `Rel(ExampleHeyting)`. -/
abbrev exEmpty : RelObj ExampleHeyting := ⟨PEmpty, fun _ ↦ .one⟩

/-- Factoring `⊤_{U1, U1}` through `exEmpty` yields `⊥ ≠ ⊤`, showing why `H-Rel` excludes empty
carriers to guarantee uniformity (`JowkarWinter.tex`, lines 993–995 & 1007–1014). -/
theorem exEmpty_top_comp_ne_top :
    (⊤ : exU1 ⟶ exEmpty) ≫ (⊤ : exEmpty ⟶ exU1) ≠ (⊤ : exU1 ⟶ exU1) := by
  intro h
  have hval := congrFun (congrFun (congrArg Subtype.val h) ⟨⟩) ⟨⟩
  simp only [comp_apply, top_apply, iSup_of_empty] at hval
  exact absurd hval (by decide)

/-- The top relation into `exEmpty` equals `⊥`, explaining why `H-Rel` requires non-empty
carriers to satisfy `⊤_{AB} ≠ ⊥_{AB}` (`JowkarWinter.tex`, lines 993–995). -/
theorem exEmpty_top_eq_bot : (⊤ : exU1 ⟶ exEmpty) = ⊥ := by
  ext _ b
  exact PEmpty.elim b

end Papers.arxiv_2608_16777
