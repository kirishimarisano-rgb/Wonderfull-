module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Yuto Nakashima, Shunsuke
   Inenaga, "The Parameterized Periodicity Lemma", arXiv:2608.21912,
   https://arxiv.org/abs/2608.21912. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Core Definitions and Basic Facts for the Parameterized Periodicity Lemma

This module formalizes the foundational definitions and basic facts of Section 2 of
Rikuya Hamai, Yuto Nakashima, and Shunsuke Inenaga,
*The Parameterized Periodicity Lemma* (`arXiv:2608.21912`), building on Mathlib's
`List.HasPeriod` and `List.HasPeriod.gcd`.

## Main definitions

* `Papers.arxiv_2608_21912.stringAlphabet`: the set $\Sigma_s$ of distinct letters occurring in a
  string `s : List α`.
* `Papers.arxiv_2608_21912.IsPeriod`: ordinary periods $1 \le p \le |s|$ of a string, defined via
  Mathlib's `List.HasPeriod`.
* `Papers.arxiv_2608_21912.ParamEquivWith` and `Papers.arxiv_2608_21912.ParamEquiv`:
  parameterized equivalence $x \approx y$ under an alphabet bijection.
* `Papers.arxiv_2608_21912.IsParamPeriodWith`, `Papers.arxiv_2608_21912.IsParamPeriod`, and
  `Papers.arxiv_2608_21912.minParamPeriod`: parameterized periods $p \parallel_f s$,
  $p \parallel s$, and the smallest parameterized period $\mathrm{p}(s)$.

## Main results

* `Papers.arxiv_2608_21912.lemma_periodicity`: Lemma 1 (`lem:periodicity`, Theorem 1 of Fine
  and Wilf 1965), derived directly from `List.HasPeriod.gcd`.
* `Papers.arxiv_2608_21912.fact_restrict_alphabet` and
  `Papers.arxiv_2608_21912.fact_restrict_alphabet_arbitrary_compl`: Fact 1
  (`fact:restrict-alphabet`), restricting an associated bijection to $\Sigma_s$ and extending
  arbitrarily on $\Sigma \setminus \Sigma_s$.
* `Papers.arxiv_2608_21912.fact_paramPeriod_getElem`: Fact 2, the pointwise character shift
  identity $f(s[i]) = s[i + p]$ for $0 \le i < |s| - p$.
-/

public section

namespace Papers.arxiv_2608_21912

section Alphabet

variable {α : Type*}

/-- The set $\Sigma_s$ of distinct letters occurring in a string `s : List α` (Section 2.1). -/
def stringAlphabet (s : List α) : Set α :=
  {a : α | a ∈ s}

@[simp]
theorem mem_stringAlphabet_iff {s : List α} {a : α} : a ∈ stringAlphabet s ↔ a ∈ s := by rfl

/-- Every character at a valid index of `s` belongs to `stringAlphabet s`. -/
theorem getElem_mem_stringAlphabet {s : List α} {i : ℕ} (hi : i < s.length) :
    s[i]'hi ∈ stringAlphabet s :=
  List.getElem_mem hi

/-- Every string contains only finitely many distinct letters. -/
theorem finite_stringAlphabet (s : List α) : (stringAlphabet s).Finite :=
  List.finite_toSet s

/-- A nonempty string contains at least one distinct letter. -/
theorem stringAlphabet_ncard_pos_of_ne_nil {s : List α} (hs : s ≠ []) :
    0 < (stringAlphabet s).ncard := by
  cases s with
  | nil => contradiction
  | cons a t =>
    exact (Set.ncard_pos (finite_stringAlphabet (a :: t))).2 ⟨a, by simp⟩

/-- A string of positive length contains at least one distinct letter. -/
theorem stringAlphabet_ncard_pos_of_length_pos {s : List α} (hs : 0 < s.length) :
    0 < (stringAlphabet s).ncard :=
  stringAlphabet_ncard_pos_of_ne_nil (List.ne_nil_of_length_pos hs)

/-- The alphabet of a sublist is contained in the alphabet of the ambient string. -/
theorem stringAlphabet_subset_of_sublist {u s : List α} (h : List.Sublist u s) :
    stringAlphabet u ⊆ stringAlphabet s :=
  fun _ ha ↦ h.subset ha

/-- The alphabet of a substring (infix) is contained in the alphabet of the ambient string. -/
theorem stringAlphabet_subset_of_infix {u s : List α} (h : u <:+: s) :
    stringAlphabet u ⊆ stringAlphabet s :=
  stringAlphabet_subset_of_sublist h.sublist

/-- The alphabet of a prefix `s.take k` is contained in `stringAlphabet s`. -/
theorem stringAlphabet_take_subset (s : List α) (k : ℕ) :
    stringAlphabet (s.take k) ⊆ stringAlphabet s :=
  stringAlphabet_subset_of_sublist (List.take_sublist k s)

/-- The alphabet of a suffix `s.drop k` is contained in `stringAlphabet s`. -/
theorem stringAlphabet_drop_subset (s : List α) (k : ℕ) :
    stringAlphabet (s.drop k) ⊆ stringAlphabet s :=
  stringAlphabet_subset_of_sublist (List.drop_sublist k s)

/-- Mapping a string by a function `f` maps its alphabet by `f`. -/
theorem stringAlphabet_map {β : Type*} (f : α → β) (s : List α) :
    stringAlphabet (s.map f) = f '' stringAlphabet s := by aesop

/-- Applying an injective function preserves the number of distinct letters in a string. -/
theorem stringAlphabet_ncard_map_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    (s : List α) : (stringAlphabet (s.map f)).ncard = (stringAlphabet s).ncard := by
  rw [stringAlphabet_map, Set.ncard_image_of_injective _ hf]

/-- The alphabet of a singleton string `[a]` is `{a}`. -/
@[simp]
theorem stringAlphabet_singleton (a : α) : stringAlphabet [a] = {a} := by ext; simp

/-- The alphabet of a concatenation is the union of the alphabets. -/
theorem stringAlphabet_append (s t : List α) :
    stringAlphabet (s ++ t) = stringAlphabet s ∪ stringAlphabet t := by aesop

/-- The alphabet of `s.take k` is nonempty whenever `1 ≤ k` and `1 ≤ s.length`. -/
theorem stringAlphabet_take_ncard_pos {s : List α} {k : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s.length) :
    0 < (stringAlphabet (s.take k)).ncard := by
  apply stringAlphabet_ncard_pos_of_length_pos
  rw [List.length_take]
  omega

/-- If a string has alphabet size `1`, then all of its characters are equal. -/
theorem getElem_eq_of_stringAlphabet_ncard_eq_one {s : List α}
    (h1 : (stringAlphabet s).ncard = 1) {i j : ℕ} (hi : i < s.length) (hj : j < s.length) :
    s[i]'hi = s[j]'hj := by
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 h1
  have hsi : s[i]'hi ∈ stringAlphabet s := getElem_mem_stringAlphabet hi
  have hsj : s[j]'hj ∈ stringAlphabet s := getElem_mem_stringAlphabet hj
  rw [hc] at hsi hsj
  exact (Set.mem_singleton_iff.1 hsi).trans (Set.mem_singleton_iff.1 hsj).symm

end Alphabet

section OrdinaryPeriods

variable {α : Type*}

/-- An integer `p` with `1 ≤ p ≤ s.length` is a period of `s` if `s[i] = s[i + p]` for every
`0 ≤ i < s.length - p` (Section 2.2), expressed via Mathlib's `List.HasPeriod`. -/
def IsPeriod (s : List α) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ s.length ∧ s.HasPeriod p

/-- Characterization of `IsPeriod` by elementwise equality `s[i] = s[i + p]`. -/
theorem isPeriod_iff_getElem {s : List α} {p : ℕ} :
    IsPeriod s p ↔
      1 ≤ p ∧ p ≤ s.length ∧ ∀ (i : ℕ) (h : i + p < s.length), s[i]'(by omega) = s[i + p]'h := by
  unfold IsPeriod
  rw [List.hasPeriod_iff_getElem?]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hopt := h i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at hopt
    exact Option.some.inj hopt
  · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact congrArg some (h i (by omega))

/-- Characterization of `IsPeriod` by prefix/suffix equality `s[0..n-p) = s[p..n)`. -/
theorem isPeriod_iff_take_eq_drop {s : List α} {p : ℕ} :
    IsPeriod s p ↔ 1 ≤ p ∧ p ≤ s.length ∧ s.take (s.length - p) = s.drop p := by
  rw [isPeriod_iff_getElem]
  refine and_congr_right fun _ ↦ and_congr_right fun hplen ↦ ?_
  rw [List.ext_getElem_iff]
  simp only [List.length_take, List.length_drop, Nat.min_eq_left (Nat.sub_le s.length p), true_and,
    List.getElem_take, List.getElem_drop]
  constructor
  · intro h i hi _
    simpa [Nat.add_comm] using h i (by omega)
  · intro h i hi
    simpa [Nat.add_comm] using h i (by omega) (by omega)

/-- **Lemma 1** (`lem:periodicity`, Theorem 1 of Fine and Wilf 1965):
if `p` and `q` are periods of `s` and `p + q - gcd p q ≤ s.length`, then `gcd p q` is a period of
`s`. -/
theorem lemma_periodicity {s : List α} {p q : ℕ}
    (hp : IsPeriod s p) (hq : IsPeriod s q) (hlen : p + q - Nat.gcd p q ≤ s.length) :
    IsPeriod s (Nat.gcd p q) := by
  have hd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp.1
  have hd_le : Nat.gcd p q ≤ p := Nat.gcd_le_left q hp.1
  exact ⟨hd_pos, hd_le.trans hp.2.1, hp.2.2.gcd hq.2.2 hlen⟩

end OrdinaryPeriods

section ParameterizedEquivalence

variable {α : Type*}

/-- Two strings `x` and `y` are parameterized equivalent under bijection `f : Equiv.Perm α`
if `x.map f = y` (Section 2.3). -/
def ParamEquivWith (f : Equiv.Perm α) (x y : List α) : Prop :=
  x.map f = y

/-- Two strings `x` and `y` are parameterized equivalent (`x ≈ y`) if there exists a bijection
`f : Equiv.Perm α` transforming `x` into `y` (Section 2.3). -/
def ParamEquiv (x y : List α) : Prop :=
  ∃ f : Equiv.Perm α, ParamEquivWith f x y

/-- Elementwise characterization of `ParamEquivWith f x y`. -/
theorem paramEquivWith_iff_getElem {f : Equiv.Perm α} {x y : List α} :
    ParamEquivWith f x y ↔
      x.length = y.length ∧
        ∀ (i : ℕ) (hx : i < x.length) (hy : i < y.length), f (x[i]'hx) = y[i]'hy := by
  unfold ParamEquivWith
  rw [List.ext_getElem_iff]
  simp only [List.length_map, List.getElem_map]

/-- Elementwise characterization of `ParamEquiv x y`. -/
theorem paramEquiv_iff_getElem {x y : List α} :
    ParamEquiv x y ↔
      x.length = y.length ∧
        ∃ f : Equiv.Perm α,
          ∀ (i : ℕ) (hx : i < x.length) (hy : i < y.length), f (x[i]'hx) = y[i]'hy := by
  constructor
  · rintro ⟨f, hf⟩
    rw [paramEquivWith_iff_getElem] at hf
    exact ⟨hf.1, f, hf.2⟩
  · rintro ⟨hlen, f, hf⟩
    exact ⟨f, paramEquivWith_iff_getElem.2 ⟨hlen, hf⟩⟩

/-- Parameterized equivalence is reflexive. -/
theorem paramEquiv_refl (x : List α) : ParamEquiv x x :=
  ⟨1, by simp [ParamEquivWith]⟩

/-- Parameterized equivalence is symmetric. -/
theorem paramEquiv_symm {x y : List α} (h : ParamEquiv x y) : ParamEquiv y x := by
  rcases h with ⟨f, hf⟩
  refine ⟨f⁻¹, ?_⟩
  rw [ParamEquivWith, ← hf, List.map_map]
  simp

/-- Parameterized equivalence is transitive. -/
theorem paramEquiv_trans {x y z : List α} (hxy : ParamEquiv x y) (hyz : ParamEquiv y z) :
    ParamEquiv x z := by
  rcases hxy with ⟨f, hf⟩
  rcases hyz with ⟨g, hg⟩
  refine ⟨g * f, ?_⟩
  rw [ParamEquivWith, ← hg, ← hf, List.map_map]
  rfl

/-- Concrete Section 2.3 example: `"aabcacbbdad"` and `"bbcabaccdbd"` over `Fin 4`
are parameterized equivalent via the 3-cycle `(0 1 2)` fixing `3`. -/
theorem example_paramEquiv_section2 :
    ParamEquiv
      ([0, 0, 1, 2, 0, 2, 1, 1, 3, 0, 3] : List (Fin 4))
      ([1, 1, 2, 0, 1, 0, 2, 2, 3, 1, 3] : List (Fin 4)) := by
  let f : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦
        match i with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 2
        | ⟨2, _⟩ => 0
        | ⟨3, _⟩ => 3
      invFun := fun i ↦
        match i with
        | ⟨0, _⟩ => 2
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => 1
        | ⟨3, _⟩ => 3
      left_inv := fun i ↦ by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl
      right_inv := fun i ↦ by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl }
  exact ⟨f, rfl⟩

end ParameterizedEquivalence

section ParameterizedPeriods

variable {α : Type*}

/-- `p` is a parameterized period of `s` with associated bijection `f : Equiv.Perm α`
(`p ∥_f s`, Section 2.4) if `1 ≤ p ≤ s.length` and `s[0..n-p)` matches `s[p..n)` under `f`. -/
def IsParamPeriodWith (s : List α) (f : Equiv.Perm α) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ s.length ∧ ParamEquivWith f (s.take (s.length - p)) (s.drop p)

/-- `p` is a parameterized period (p-period) of `s` (`p ∥ s`, Section 2.4) if there exists an
alphabet bijection `f : Equiv.Perm α` with `IsParamPeriodWith s f p`. -/
def IsParamPeriod (s : List α) (p : ℕ) : Prop :=
  ∃ f : Equiv.Perm α, IsParamPeriodWith s f p

/-- Characterization of `IsParamPeriod s p` by existence of an associated bijection. -/
theorem isParamPeriod_iff {s : List α} {p : ℕ} :
    IsParamPeriod s p ↔ ∃ f : Equiv.Perm α, IsParamPeriodWith s f p :=
  Iff.rfl

/-- Introduce `IsParamPeriod s p` from a witness bijection `f`. -/
theorem IsParamPeriodWith.isParamPeriod {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) : IsParamPeriod s p :=
  ⟨f, h⟩

/-- Extract a witness bijection from `IsParamPeriod s p`. -/
theorem IsParamPeriod.exists_perm {s : List α} {p : ℕ} (h : IsParamPeriod s p) :
    ∃ f : Equiv.Perm α, IsParamPeriodWith s f p :=
  h

/-- The smallest parameterized period $\mathrm{p}(s)$ of a string `s` (Section 2.4). -/
noncomputable def minParamPeriod (s : List α) : ℕ :=
  sInf {p : ℕ | IsParamPeriod s p}

/-- Extract `1 ≤ p` from `IsParamPeriodWith s f p`. -/
theorem IsParamPeriodWith.pos {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) : 1 ≤ p :=
  h.1

/-- Extract `p ≤ s.length` from `IsParamPeriodWith s f p`. -/
theorem IsParamPeriodWith.le_length {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) : p ≤ s.length :=
  h.2.1

/-- Extract `1 ≤ p` from `IsParamPeriod s p`. -/
theorem IsParamPeriod.pos {s : List α} {p : ℕ} (h : IsParamPeriod s p) : 1 ≤ p :=
  h.elim fun _ hf ↦ hf.pos

/-- Extract `p ≤ s.length` from `IsParamPeriod s p`. -/
theorem IsParamPeriod.le_length {s : List α} {p : ℕ} (h : IsParamPeriod s p) : p ≤ s.length :=
  h.elim fun _ hf ↦ hf.le_length

/-- Characterization of `IsParamPeriodWith s f p` by pointwise character shifts. -/
theorem isParamPeriodWith_iff_getElem {s : List α} {f : Equiv.Perm α} {p : ℕ} :
    IsParamPeriodWith s f p ↔
      1 ≤ p ∧ p ≤ s.length ∧
        ∀ (i : ℕ) (h : i + p < s.length), f (s[i]'(by omega)) = s[i + p]'h := by
  unfold IsParamPeriodWith
  refine and_congr_right fun _ ↦ and_congr_right fun hplen ↦ ?_
  rw [paramEquivWith_iff_getElem]
  simp only [List.length_take, List.length_drop, Nat.min_eq_left (Nat.sub_le s.length p), true_and,
    List.getElem_take, List.getElem_drop]
  constructor
  · intro h i hi
    simpa [Nat.add_comm] using h i (by omega) (by omega)
  · intro h i hi _
    simpa [Nat.add_comm] using h i (by omega)

/-- **Fact 2** (Section 2.4, cf. `[SCER-period]`):
if `p ∥_f s`, then `f (s[i]) = s[i + p]` for every `0 ≤ i < s.length - p`. -/
theorem fact_paramPeriod_getElem {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) {i : ℕ} (hi : i < s.length - p) :
    f (s[i]'(by omega)) = s[i + p]'(by omega) :=
  (isParamPeriodWith_iff_getElem.1 h).2.2 i (by omega)

/-- Every ordinary period of `s` is a parameterized period with the identity permutation. -/
theorem IsPeriod.isParamPeriodWith_one {s : List α} {p : ℕ} (h : IsPeriod s p) :
    IsParamPeriodWith s 1 p := by
  rw [isPeriod_iff_getElem] at h
  rw [isParamPeriodWith_iff_getElem]
  refine ⟨h.1, h.2.1, fun i hi ↦ ?_⟩
  simpa using h.2.2 i hi

/-- Every ordinary period of `s` is a parameterized period of `s`. -/
theorem IsPeriod.isParamPeriod {s : List α} {p : ℕ} (h : IsPeriod s p) : IsParamPeriod s p :=
  ⟨1, h.isParamPeriodWith_one⟩

/-- The length of a nonempty string is always a parameterized period of itself. -/
theorem isParamPeriod_self {s : List α} (hs : 1 ≤ s.length) : IsParamPeriod s s.length := by
  refine ⟨1, isParamPeriodWith_iff_getElem.2 ⟨hs, le_rfl, fun i hi ↦ ?_⟩⟩
  omega

/-- For any nonempty string `s`, `minParamPeriod s` is a parameterized period of `s`. -/
theorem isParamPeriod_minParamPeriod {s : List α} (hs : 1 ≤ s.length) :
    IsParamPeriod s (minParamPeriod s) := by
  unfold minParamPeriod
  exact Nat.sInf_mem (s := {p : ℕ | IsParamPeriod s p}) ⟨s.length, isParamPeriod_self hs⟩

/-- `minParamPeriod s` is at most any parameterized period `p` of `s`. -/
theorem minParamPeriod_le {s : List α} {p : ℕ} (hp : IsParamPeriod s p) :
    minParamPeriod s ≤ p := by
  unfold minParamPeriod
  exact Nat.sInf_le hp

/-- Iterated application of a parameterized period `p ∥_f s`:
`(f ^ k) (s[i]) = s[i + k * p]` whenever `i + k * p < s.length`. -/
theorem IsParamPeriodWith.iterate_getElem {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) (k : ℕ) {i : ℕ} (hi : i + k * p < s.length) :
    (f ^ k) (s[i]'(by omega)) = s[i + k * p]'hi := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : i + k * p < s.length := by
      have : k * p ≤ (k + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ k)
      omega
    have hstep := fact_paramPeriod_getElem h (i := i + k * p) (by
      have : (k + 1) * p = k * p + p := Nat.succ_mul k p
      omega)
    have heq : (f ^ (k + 1)) (s[i]'(by omega)) = f ((f ^ k) (s[i]'(by omega))) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [heq, ih hk]
    have hidx : i + k * p + p = i + (k + 1) * p := by
      rw [Nat.succ_mul, Nat.add_assoc]
    simpa [hidx] using hstep

/-- Every suffix `s.drop b` of length at least `p` inherits the parameterized period `p ∥_f s`. -/
theorem IsParamPeriodWith.drop {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) {b : ℕ} (hb : p ≤ (s.drop b).length) :
    IsParamPeriodWith (s.drop b) f p := by
  rw [isParamPeriodWith_iff_getElem] at h ⊢
  refine ⟨h.1, hb, fun i hi ↦ ?_⟩
  rw [List.length_drop] at hi
  have h1 := h.2.2 (b + i) (by omega)
  have hidx : b + i + p = b + (i + p) := by omega
  simpa [hidx] using h1

/-- Every prefix `s.take m` of length at least `p` inherits the parameterized period `p ∥_f s`. -/
theorem IsParamPeriodWith.take {s : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) {m : ℕ} (hm : p ≤ (s.take m).length) :
    IsParamPeriodWith (s.take m) f p := by
  rw [isParamPeriodWith_iff_getElem] at h ⊢
  refine ⟨h.1, hm, fun i hi ↦ ?_⟩
  rw [List.length_take] at hi
  simp only [List.getElem_take]
  exact h.2.2 i (by omega)

/-- Every substring `u <:+: s` of length at least `p` inherits the parameterized period `p ∥_f s`.
-/
theorem IsParamPeriodWith.infix {s u : List α} {f : Equiv.Perm α} {p : ℕ}
    (h : IsParamPeriodWith s f p) (hu : u <:+: s) (hlen : p ≤ u.length) :
    IsParamPeriodWith u f p := by
  rcases hu with ⟨l, r, rfl⟩
  rw [isParamPeriodWith_iff_getElem] at h ⊢
  refine ⟨h.1, hlen, fun i hi ↦ ?_⟩
  have hidx : l.length + i + p < (l ++ u ++ r).length := by
    simp only [List.length_append]
    omega
  have hstep := h.2.2 (l.length + i) hidx
  have hleft : (l ++ u ++ r)[l.length + i]'(by omega) = u[i]'(by omega) := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  have hright : (l ++ u ++ r)[l.length + i + p]'hidx = u[i + p]'hi := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    have hsub : l.length + i + p - l.length = i + p := by omega
    simp only [hsub]
  rw [hleft, hright] at hstep
  exact hstep

/-- Two bijections agreeing on `stringAlphabet s` realize the exact same parameterized periods of
`s`. -/
theorem isParamPeriodWith_congr_on_alphabet {s : List α} {f g : Equiv.Perm α} {p : ℕ}
    (hfg : ∀ a ∈ stringAlphabet s, f a = g a) :
    IsParamPeriodWith s f p ↔ IsParamPeriodWith s g p := by
  simp only [isParamPeriodWith_iff_getElem]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h i hi
  · rw [← hfg (s[i]'(by omega)) (getElem_mem_stringAlphabet (by omega))]
    exact h i hi
  · rw [hfg (s[i]'(by omega)) (getElem_mem_stringAlphabet (by omega))]
    exact h i hi

/-- If a string contains only one distinct letter, then every `p` with `1 ≤ p ≤ s.length` is a
parameterized period of `s` (Section 3, $\sigma = 1$ case). -/
theorem isParamPeriod_of_stringAlphabet_ncard_eq_one {s : List α} {p : ℕ}
    (h1 : (stringAlphabet s).ncard = 1) (hp1 : 1 ≤ p) (hplen : p ≤ s.length) :
    IsParamPeriod s p := by
  refine ⟨1, isParamPeriodWith_iff_getElem.2 ⟨hp1, hplen, fun i hi ↦ ?_⟩⟩
  simpa using getElem_eq_of_stringAlphabet_ncard_eq_one h1 (by omega) hi

/-- Combine a permutation on a subset `S : Set α` and a permutation on its complement `Sᶜ` into a
permutation of `α`. -/
noncomputable def combinePerm (S : Set α) (fS : Equiv.Perm S) (fC : Equiv.Perm (Sᶜ : Set α)) :
    Equiv.Perm α := by
  classical
  exact (Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr fS fC).trans (Equiv.Set.sumCompl S))

/-- Evaluating `combinePerm` on an element of `S` applies `fS`. -/
theorem combinePerm_apply_of_mem {S : Set α} (fS : Equiv.Perm S) (fC : Equiv.Perm (Sᶜ : Set α))
    {a : α} (ha : a ∈ S) : combinePerm S fS fC a = (fS ⟨a, ha⟩ : α) := by
  classical
  unfold combinePerm
  simp [Equiv.Set.sumCompl_symm_apply_of_mem ha]

/-- Evaluating `combinePerm` on an element outside `S` applies `fC`. -/
theorem combinePerm_apply_of_notMem {S : Set α} (fS : Equiv.Perm S) (fC : Equiv.Perm (Sᶜ : Set α))
    {a : α} (ha : a ∉ S) : combinePerm S fS fC a = (fC ⟨a, ha⟩ : α) := by
  classical
  unfold combinePerm
  simp [Equiv.Set.sumCompl_symm_apply_of_notMem ha]

/-- Multiplication of `combinePerm` acts componentwise on `S` and `Sᶜ`. -/
theorem combinePerm_mul {S : Set α} (f₁ f₂ : Equiv.Perm S) (g₁ g₂ : Equiv.Perm (Sᶜ : Set α)) :
    combinePerm S f₁ g₁ * combinePerm S f₂ g₂ = combinePerm S (f₁ * f₂) (g₁ * g₂) := by
  ext a
  by_cases ha : a ∈ S
  · rw [Equiv.Perm.mul_apply, combinePerm_apply_of_mem f₂ g₂ ha,
      combinePerm_apply_of_mem f₁ g₁ (f₂ ⟨a, ha⟩).2, combinePerm_apply_of_mem (f₁ * f₂) _ ha]
    rfl
  · rw [Equiv.Perm.mul_apply, combinePerm_apply_of_notMem f₂ g₂ ha,
      combinePerm_apply_of_notMem f₁ g₁ (g₂ ⟨a, ha⟩).2, combinePerm_apply_of_notMem _ (g₁ * g₂) ha]
    rfl

/-- **Fact 1** (`fact:restrict-alphabet`, Section 2.4):
if `p` is a parameterized period of `s`, then an associated bijection can be chosen as a
permutation `f₀` of `stringAlphabet s` (whose identity-extension
`combinePerm (stringAlphabet s) f₀ 1` preserves `stringAlphabet s` and satisfies
`IsParamPeriodWith s (combinePerm (stringAlphabet s) f₀ 1) p`). -/
theorem fact_restrict_alphabet {s : List α} {p : ℕ} (hp : IsParamPeriod s p) :
    ∃ f₀ : Equiv.Perm (stringAlphabet s),
      (∀ (i : ℕ) (h : i + p < s.length),
        (f₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ : α) = s[i + p]'h) ∧
      IsParamPeriodWith s (combinePerm (stringAlphabet s) f₀ 1) p := by
  classical
  rcases hp with ⟨f, hf⟩
  have hfin : (stringAlphabet s).Finite := finite_stringAlphabet s
  let A : Set α := stringAlphabet (s.take (s.length - p))
  let B : Set α := stringAlphabet (s.drop p)
  have hA_sub : A ⊆ stringAlphabet s := stringAlphabet_take_subset s (s.length - p)
  have hB_sub : B ⊆ stringAlphabet s := stringAlphabet_drop_subset s p
  have hf_img : f '' A = B := by rw [← stringAlphabet_map f, hf.2.2]
  have hcard_diff : (stringAlphabet s \ A).ncard = (stringAlphabet s \ B).ncard := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hA_sub hfin
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hB_sub hfin
    have h3 : A.ncard = B.ncard := by rw [← hf_img, Set.ncard_image_of_injective A f.injective]
    omega
  have : Finite (stringAlphabet s \ A : Set α) := (hfin.subset Set.sdiff_subset).to_subtype
  have : Finite (stringAlphabet s \ B : Set α) := (hfin.subset Set.sdiff_subset).to_subtype
  obtain ⟨eDiff⟩ := Finite.card_eq.1 (show Nat.card (stringAlphabet s \ A : Set α) =
      Nat.card (stringAlphabet s \ B : Set α) by simpa [Set.ncard_def,
        Nat.card_coe_set_eq] using hcard_diff)
  let eAB : (A : Set α) ≃ (B : Set α) :=
    { toFun := fun x ↦ ⟨f x.1, by rw [← hf_img]; exact Set.mem_image_of_mem f x.2⟩
      invFun := fun y ↦ ⟨f⁻¹ y.1, by
        have hy : y.1 ∈ f '' A := by rw [hf_img]; exact y.2
        rcases hy with ⟨a, ha, hfa⟩; simpa [← hfa] using ha⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  let mkSplit : ∀ {T : Set α}, T ⊆ stringAlphabet s →
      (stringAlphabet s : Set α) ≃ (T : Set α) ⊕ (stringAlphabet s \ T : Set α) :=
    fun {T} hT ↦
      { toFun := fun x ↦ if hx : x.1 ∈ T then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, ⟨x.2, hx⟩⟩
        invFun := fun y ↦ Sum.elim (fun a ↦ ⟨a.1, hT a.2⟩) (fun a ↦ ⟨a.1, a.2.1⟩) y
        left_inv := fun x ↦ by by_cases hx : x.1 ∈ T <;> simp [hx]
        right_inv := fun y ↦ by cases y with | inl a => simp [a.2] | inr a => simp [a.2.2] }
  let f₀ : Equiv.Perm (stringAlphabet s) :=
    (mkSplit hA_sub).trans ((Equiv.sumCongr eAB eDiff).trans (mkSplit hB_sub).symm)
  have hpoint : ∀ (i : ℕ) (h : i + p < s.length),
      (f₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ : α) = s[i + p]'h := by
    intro i hi
    have hiA : s[i]'(by omega) ∈ A := by
      have hmem :=
        List.getElem_mem (show i < (s.take (s.length - p)).length by rw [List.length_take]; omega)
      rwa [List.getElem_take] at hmem
    have hval : (f₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ : α) =
      f (s[i]'(by omega)) := by
      simp only [f₀, Equiv.trans_apply, mkSplit, Equiv.coe_fn_mk, dite_eq_left hiA,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_mk, Sum.elim_inl, eAB]
    exact hval.trans (fact_paramPeriod_getElem hf (by omega))
  refine ⟨f₀, hpoint, isParamPeriodWith_iff_getElem.2 ⟨hf.1, hf.2.1, fun i hi ↦ ?_⟩⟩
  rw [combinePerm_apply_of_mem f₀ 1 (getElem_mem_stringAlphabet (by omega))]
  exact hpoint i hi

/-- Second part of **Fact 1** (`fact:restrict-alphabet`, Section 2.4):
given a permutation `f₀` of `stringAlphabet s` realizing `p` on `s`, the values on the complement
`(stringAlphabet s)ᶜ` may be chosen as any permutation `fC` arbitrarily without affecting the
period condition. -/
theorem fact_restrict_alphabet_arbitrary_compl {s : List α} {p : ℕ}
    (hp1 : 1 ≤ p) (hplen : p ≤ s.length)
    (f₀ : Equiv.Perm (stringAlphabet s))
    (hf₀ : ∀ (i : ℕ) (h : i + p < s.length),
      (f₀ ⟨s[i]'(by omega), getElem_mem_stringAlphabet (by omega)⟩ : α) = s[i + p]'h)
    (fC : Equiv.Perm ((stringAlphabet s)ᶜ : Set α)) :
    IsParamPeriodWith s (combinePerm (stringAlphabet s) f₀ fC) p := by
  rw [isParamPeriodWith_iff_getElem]
  refine ⟨hp1, hplen, fun i hi ↦ ?_⟩
  rw [combinePerm_apply_of_mem f₀ fC (getElem_mem_stringAlphabet (by omega))]
  exact hf₀ i hi

end ParameterizedPeriods

end Papers.arxiv_2608_21912
