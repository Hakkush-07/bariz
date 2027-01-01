module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Fib.Basic

/-!
# Turkey Junior Mathematical Olympiad 2003, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517346p2910500)

## Restatement

How many subsets of $\{1,2,\ldots,11\}$ contain no two consecutive numbers?

## Solution

Let $a_n$ be the corresponding number for $\{1,\ldots,n\}$. We have
$a_0=1$ and $a_1=2$. A subset omitting $n$ can be chosen in $a_{n-1}$
ways. A subset containing $n$ must omit $n-1$, leaving $a_{n-2}$ choices.
Hence $a_n=a_{n-1}+a_{n-2}$ for $n\ge2$. The successive values are
$$
1,2,3,5,8,13,21,34,55,89,144,233.
$$
Thus the answer is $233$. $\square$
-/

namespace Bariz.Turkey.JMO2003.P3

open Finset

/-- Shift the labels down by one, so the ground set is $\{0,\ldots,n-1\}$. -/
@[expose] public def choices (n : ℕ) :=
  (range n).powerset.filter fun s => ∀ i ∈ s, i + 1 ∉ s

private lemma mem_choices {s : Finset ℕ} {n : ℕ} :
    s ∈ choices n ↔ (∀ i ∈ s, i < n) ∧ ∀ i ∈ s, i + 1 ∉ s := by
  simp [choices, subset_iff]

private lemma recurrence (n : ℕ) :
    (choices (n + 2)).card = (choices (n + 1)).card + (choices n).card := by
  have split : choices (n + 2) =
      choices (n + 1) ∪ (choices n).image (insert (n + 1)) := by
    ext s
    rw [mem_union, mem_image]
    constructor
    · intro h
      obtain ⟨bound, gap⟩ := mem_choices.mp h
      by_cases last : n + 1 ∈ s
      · right
        refine ⟨s.erase (n + 1), mem_choices.mpr ⟨?_, ?_⟩, insert_erase last⟩
        · intro i hi
          obtain ⟨hne, hm⟩ := mem_erase.mp hi
          have ne : i ≠ n := by rintro rfl; exact gap i hm last
          have := bound i hm
          omega
        · exact fun i hi h => gap i (mem_erase.mp hi).2 (mem_erase.mp h).2
      · left
        refine mem_choices.mpr ⟨fun i hi => ?_, gap⟩
        have ne : i ≠ n + 1 := fun e => last (e ▸ hi)
        have := bound i hi
        omega
    · rintro (h | ⟨s, hs, rfl⟩)
      · obtain ⟨bound, gap⟩ := mem_choices.mp h
        exact mem_choices.mpr ⟨fun i hi => Nat.lt_succ_of_lt (bound i hi), gap⟩
      · obtain ⟨bound, gap⟩ := mem_choices.mp hs
        refine mem_choices.mpr ⟨?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl | hm
          · omega
          · have := bound _ hm
            omega
        · intro i hi hj
          rcases mem_insert.mp hi with eq | hm <;> rcases mem_insert.mp hj with eq' | hm'
          · omega
          · have := bound _ hm'
            omega
          · have := bound _ hm
            omega
          · exact gap i hm hm'
  have dis : Disjoint (choices (n + 1)) ((choices n).image (insert (n + 1))) := by
    refine disjoint_left.mpr fun s h hs => ?_
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact lt_irrefl _ ((mem_choices.mp h).1 _ (mem_insert_self _ _))
  have fresh : ∀ s ∈ choices n, n + 1 ∉ s := by
    intro s hs h
    have := (mem_choices.mp hs).1 _ h
    omega
  rw [split, card_union_of_disjoint dis, card_image_of_injOn]
  intro s hs t ht h
  simpa only [erase_insert (fresh _ hs), erase_insert (fresh _ ht)] using
    congrArg (fun u => u.erase (n + 1)) h

private lemma count (n : ℕ) : (choices n).card = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [recurrence, Nat.fib_add_two, h₀, h₁, add_comm]

public theorem solution : (choices 11).card = 233 := by
  rw [count]
  decide

end Bariz.Turkey.JMO2003.P3
