module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Turkey Team Selection Test 2016, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225644p6159629)

## Restatement

In a class of $23$ students, each pair meets exactly once to watch one movie.
Each viewing involves just that pair, and no student watches the same movie
twice. A student's collection is the set of movies they watch in these
viewings. What is the smallest possible number of different collections?

## Solution

**Answer.** Three.

Every collection has size $22$, and each movie is seen by an even number of
students, since its viewers form disjoint pairs. Hence the students cannot all
have the same collection. If there were just two collections, each would have
a movie that the other lacks. Thus the number of students with each collection
would be even, which is impossible.

Take two groups $A,B$ of eleven students each, labelled $0,\ldots,10$ within
each group, and one more student $X$. Use three disjoint lists of eleven movies,
also labelled modulo $11$.

Use the first list for all pairs within $A$ and for pairs of $X$ with a member
of $A$. Students $i,j$ watch movie $i+j$, and student $i$ watches movie $2i$
with $X$. Thus each member of $A$ sees every movie in this list exactly once,
as does $X$ since multiplication by $2$ permutes the residues modulo $11$.
Do the same for $B$ with the second list.

For pairs from different groups use movie $i+j$ from the third list. Each
student now sees exactly two complete lists, giving three collections. $\square$
-/

namespace Bariz.Turkey.TST2016.P2

open Finset

public abbrev Student := Fin 23

variable {Film : Type} (m : Student → Student → Film)

@[expose] public def Valid : Prop :=
  (∀ i j, m i j = m j i) ∧
  ∀ i j k, j ≠ i → k ≠ i → m i j = m i k → j = k

variable [DecidableEq Film]

@[expose] public def collection (i : Student) : Finset Film := (univ.erase i).image (m i)

@[expose] public def total : ℕ := (univ.image (collection m)).card

private lemma size (h : Valid m) (i : Student) : (collection m i).card = 22 := by
  have inj : Set.InjOn (m i) ↑(univ.erase i) :=
    fun j hj k hk => h.2 i j k (mem_erase.mp hj).1 (mem_erase.mp hk).1
  rw [collection, card_image_of_injOn inj, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

private lemma audience (h : Valid m) (a : Film) :
    ∃ r : ℕ, (∑ i, if a ∈ collection m i then 1 else 0) = r + r := by
  let w (i j : Student) : ℕ := if i < j ∧ m i j = a then 1 else 0
  have row (i : Student) :
      (if a ∈ collection m i then 1 else 0) = ∑ j, (w i j + w j i) := by
    by_cases ha : a ∈ collection m i
    · rw [ite_eq_left ha]
      obtain ⟨j, hj, e⟩ := mem_image.mp ha
      have ne := (mem_erase.mp hj).1
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · rcases ne.lt_or_gt with lt | gt
        · simp [w, lt, lt.not_gt, h.1 j i, e]
        · simp [w, gt, gt.not_gt, e]
      · intro k _ diff
        have miss : k ≠ i → m i k ≠ a := fun hk eq =>
          diff (h.2 i k j hk ne (eq.trans e.symm))
        unfold w
        rw [h.1 k i]
        split_ifs <;> grind
    · rw [ite_eq_right ha]
      symm
      apply sum_eq_zero
      intro j _
      have miss : j ≠ i → m i j ≠ a :=
        fun ne e => ha (mem_image.mpr ⟨j, mem_erase.mpr ⟨ne, mem_univ _⟩, e⟩)
      unfold w
      rw [h.1 j i]
      split_ifs <;> grind
  refine ⟨∑ i, ∑ j, w i j, ?_⟩
  have swap : (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j :=
    Finset.sum_comm (s := univ) (t := univ) (f := fun i j => w j i)
  simp_rw [row, sum_add_distrib]
  rw [swap]

private lemma lower (h : Valid m) : 3 ≤ total m := by
  let C := collection m
  let a := m 0 1
  have seen : a ∈ C 0 := mem_image.mpr ⟨1, by simp, rfl⟩
  obtain ⟨r, hr⟩ := audience m h a
  have miss : ∃ j, a ∉ C j := by
    by_contra! all
    change (∑ i, if a ∈ C i then 1 else 0) = r + r at hr
    simp [all, Student] at hr
    omega
  obtain ⟨j, hj⟩ := miss
  have ne : C 0 ≠ C j := fun e => hj (e ▸ seen)
  have diff : ¬ C j ⊆ C 0 := fun sub =>
    ne (eq_of_subset_of_card_le sub (by simp [C, size m h])).symm
  obtain ⟨b, bj, b0⟩ := not_subset.mp diff
  by_contra! small
  have eq : {C 0, C j} = univ.image C := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_image_of_mem C (mem_univ _))
        (singleton_subset_iff.mpr (mem_image_of_mem C (mem_univ _)))
    · rw [card_pair ne]
      exact Nat.le_of_lt_succ small
  have one (i : Student) :
      (if a ∈ C i then 1 else 0) + (if b ∈ C i then 1 else 0) = 1 := by
    have hi := mem_image_of_mem C (mem_univ i)
    rw [← eq, mem_insert, mem_singleton] at hi
    rcases hi with e | e <;> simp [e, seen, hj, b0, bj]
  obtain ⟨s, hs⟩ := audience m h b
  have count := sum_const_nat (s := univ) (fun i _ => one i)
  rw [sum_add_distrib, hr, hs, card_univ, Fintype.card_fin] at count
  omega

/-- Zero is X, then come the two groups of eleven. -/
private def film (i j : Student) : ℕ × ℕ :=
  let a := if i = 0 then j.val - 1 else i.val - 1
  let b := if j = 0 then i.val - 1 else j.val - 1
  (if a / 11 = b / 11 then a / 11 else 2, (a + b) % 11)

public theorem solution :
    (∀ (F : Type) [DecidableEq F] (m : Student → Student → F), Valid m → 3 ≤ total m) ∧
    ∃ (F : Type) (_ : DecidableEq F) (m : Student → Student → F), Valid m ∧ total m = 3 := by
  refine ⟨fun _ _ m => lower m, ℕ × ℕ, inferInstance, film, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

end Bariz.Turkey.TST2016.P2
