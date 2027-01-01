module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-!
# Turkey Team Selection Test 1998, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h449149p2527907)

## Restatement

There are $n$ people and $n$ houses, with $n\ge1$. Each person ranks
all the houses without ties. The houses are assigned one per person
so that every other assignment leaves someone worse off.
Prove that someone received their first choice.

## Solution

Draw an arrow from each person to the current owner of their favorite
house. Following arrows, we must eventually return to a person we have
seen before. If nobody received their first choice, the cycle contains
at least two people. Give each person on the cycle their favorite house
and leave the others alone. This changes the assignment without making
anyone worse off, a contradiction. $\square$

## Formalization

Number houses by their current owners, and use rank zero for first choice.
A smallest nonempty set closed under the arrows gives a cycle.
-/

namespace Bariz.Turkey.TST1998.P4

open Finset

private lemma cycle {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.image f = S := by
  let family := univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.image f ⊆ S)
  have start : univ ∈ family := mem_filter.mpr
    ⟨mem_univ _, ⟨⟨0, hn⟩, mem_univ _⟩, subset_univ _⟩
  obtain ⟨S, m, best⟩ := family.exists_min_image card ⟨_, start⟩
  obtain ⟨ne, sub⟩ := (mem_filter.mp m).2
  exact ⟨S, ne, eq_of_subset_of_card_le sub (best _ (mem_filter.mpr
    ⟨mem_univ _, ne.image f, image_mono f sub⟩))⟩

public theorem solution (n : ℕ) (hn : 0 < n) (rank : Fin n → Equiv.Perm (Fin n))
    (optimal : ∀ σ : Equiv.Perm (Fin n), σ ≠ Equiv.refl _ → ∃ i, rank i i < rank i (σ i)) :
    ∃ i, (rank i i).val = 0 := by
  let f (i : Fin n) := (rank i).symm ⟨0, hn⟩
  obtain ⟨S, ne, eq⟩ := cycle hn f
  let g (i) := if i ∈ S then f i else i
  have onto : Function.Surjective g := by
    intro i
    by_cases m : i ∈ S
    · obtain ⟨j, hj, e⟩ := mem_image.mp (show i ∈ S.image f by rwa [eq])
      exact ⟨j, by simp [g, hj, e]⟩
    exact ⟨i, by simp [g, m]⟩
  let σ := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have id : σ = Equiv.refl _ := by
    by_contra diff
    obtain ⟨i, worse⟩ := optimal σ diff
    change rank i i < rank i (g i) at worse
    by_cases m : i ∈ S
    · have a := Fin.lt_def.mp worse
      simp [g, f, m] at a
    · simp [g, m] at worse
  obtain ⟨i, hi⟩ := ne
  have fix : f i = i := by
    calc
      _ = σ i := by change f i = g i; simp [g, hi]
      _ = _ := by simp [id]
  refine ⟨i, ?_⟩
  exact congrArg Fin.val ((congrArg (rank i) fix.symm).trans (Equiv.apply_symm_apply ..))

end Bariz.Turkey.TST1998.P4
