module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.GroupTheory.Perm.List

/-!
# Turkey Team Selection Test 2021, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570899p22068810)

## Restatement

Each of $28$ sellers stocks all $28$ kinds of fish. For each kind, a
seller offers fish from just one sea, either the Mediterranean or the
Black Sea. Each customer buys one fish from each seller and one of each
kind. Any two customers buy fish of different origins for at least one
kind. What is the maximum possible number of customers?

## Solution

**Answer.** $2^{28}-28$.

Consider an $n\times n$ table with the kinds of fish as rows and the
sellers as columns. Fill the cells with zeros and ones according to the
sea of origin. A customer chooses one cell from each row and each column.
Reading the chosen entries in row order gives a binary string.

For every column, its complement cannot occur as a customer's string,
since we must choose an entry from that column. If the columns are all
distinct, we have found $n$ impossible strings. Otherwise take two equal
columns. Every customer's string must agree with their common column in
at least two places. Thus changing just one entry of its complement
gives $n$ distinct impossible strings in this case too.

Conversely, put zeros on the diagonal and ones elsewhere. Every string
except those with exactly one $1$ can be obtained. Choose the diagonal
entries for its zeros and cyclically permute the remaining columns among
the remaining rows. Thus the maximum is $2^n-n$. $\square$
-/

namespace Bariz.Turkey.TST2021.P4

open Finset

/-- Each column records the kinds for which its seller stocks Black Sea fish. -/
public abbrev Market (n : ℕ) := Fin n → Finset (Fin n)

variable {n : ℕ}

@[expose] public def order (T : Market n) (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => i ∈ T (p i)

@[expose] public def Possible (n k : ℕ) : Prop :=
  ∃ (T : Market n) (S : Finset (Finset (Fin n))), S.card = k ∧
    ∀ s ∈ S, ∃ p, order T p = s

private lemma agree (T : Market n) (p : Equiv.Perm (Fin n)) (j : Fin n) :
    p.symm j ∈ order T p ↔ p.symm j ∈ T j := by
  simp [order]

/-- The string agreeing with column c exactly at i. -/
private def oneMatch (c : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => (j = i ↔ j ∈ c)

private lemma match_iff (c : Finset (Fin n)) (i j : Fin n) :
    (j ∈ oneMatch c i ↔ j ∈ c) ↔ j = i := by
  by_cases h : j ∈ c <;> simp [oneMatch, h]

private lemma missing (T : Market n) :
    ∃ f : Fin n → Finset (Fin n), Function.Injective f ∧
      ∀ i (p : Equiv.Perm (Fin n)), order T p ≠ f i := by
  by_cases inj : Function.Injective T
  · refine ⟨fun i => (T i)ᶜ, fun i j e => inj (compl_injective e), ?_⟩
    intro i p eq
    have h := agree T p i
    rw [eq, mem_compl] at h
    exact not_iff_self h
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨a, b, same, ne⟩ := inj
    refine ⟨oneMatch (T a), ?_, ?_⟩
    · intro i j eq
      have h := (match_iff (T a) i i).mpr rfl
      rw [eq] at h
      exact (match_iff _ _ _).mp h
    · intro i p eq
      have ha := agree T p a
      have hb := agree T p b
      rw [eq] at ha
      rw [eq, ← same] at hb
      exact ne (p.symm.injective (((match_iff _ _ _).mp ha).trans ((match_iff _ _ _).mp hb).symm))

public theorem maximum (n : ℕ) : IsGreatest {k | Possible n k} (2 ^ n - n) := by
  let U := (univ : Finset (Fin n))
  constructor
  · refine ⟨fun j => U.erase j, U.powerset \ U.powersetCard 1, ?_, ?_⟩
    · rw [card_sdiff_of_subset (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1),
        card_powerset, card_powersetCard]
      simp [U]
    · intro s hs
      have notOne : s.card ≠ 1 := fun e =>
        (mem_sdiff.mp hs).2 (mem_powersetCard.mpr ⟨subset_univ _, e⟩)
      have support : s.toList.formPerm.support = s := by
        rw [List.support_formPerm_of_nodup _ s.nodup_toList, toList_toFinset]
        intro i eq
        exact notOne (by simpa using congrArg List.length eq)
      refine ⟨s.toList.formPerm, ?_⟩
      ext i
      conv_rhs => rw [← support, Equiv.Perm.mem_support]
      simp [order, U, ne_comm]
  · rintro k ⟨T, S, rfl, realize⟩
    obtain ⟨f, inj, bad⟩ := missing T
    have dis : Disjoint S (U.image f) := by
      refine disjoint_left.mpr ?_
      intro s hs hi
      obtain ⟨i, _, rfl⟩ := mem_image.mp hi
      obtain ⟨p, hp⟩ := realize _ hs
      exact bad i p hp
    have sub : S ∪ U.image f ⊆ U.powerset := fun _ _ => mem_powerset.mpr (subset_univ _)
    have count := card_le_card sub
    rw [card_union_of_disjoint dis, card_image_of_injective _ inj, card_powerset] at count
    have size : U.card = n := by simp [U]
    rw [size] at count
    omega

public theorem solution : IsGreatest {k | Possible 28 k} (2 ^ 28 - 28) :=
  maximum 28

end Bariz.Turkey.TST2021.P4
