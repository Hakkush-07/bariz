module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

/-!
# Turkey EGMO Team Selection Test 2019, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2193100p16446599)

## Restatement

Let $S$ be a set of $2019$ elements. The union of any three of the
subsets $A_1,\ldots,A_n$ is $S$, but the union of any two of them is
not $S$. Find the largest possible value of $n$.

## Solution

**Answer.** $64$.

For each pair $i,j$, choose an element outside $A_i\cup A_j$. It belongs
to every other set, so the elements chosen for different pairs are
distinct. Thus $\binom n2\le2019$, giving $n\le64$.

Conversely, assign a different element to each of the $\binom{64}2=2016$
pairs. Put each assigned element in all sets except the two in its pair,
and the remaining three elements in every set. This works. $\square$
-/

namespace Bariz.Turkey.GTST2019.P1

open Finset

/-- Index the elements of S by Fin m. -/
@[expose] public def Valid {m n : ℕ} (A : Fin n → Set (Fin m)) : Prop :=
  (∀ t : Finset (Fin n), t.card = 3 → ∀ x, ∃ i ∈ t, x ∈ A i) ∧
  (∀ p : Finset (Fin n), p.card = 2 → ∃ x, ∀ i ∈ p, x ∉ A i)

public theorem possible (m n : ℕ) :
    (∃ A : Fin n → Set (Fin m), Valid A) ↔ n.choose 2 ≤ m := by
  classical
  let pairs := (univ : Finset (Fin n)).powersetCard 2
  have size : Fintype.card pairs = n.choose 2 := by
    simp [pairs, card_powersetCard]
  have two (p : pairs) : p.val.card = 2 := (mem_powersetCard.mp p.property).2
  constructor
  · rintro ⟨A, three, miss⟩
    choose x hx using fun p : pairs => miss p.val (two p)
    have unique (p : pairs) (i : Fin n) (hi : x p ∉ A i) : i ∈ p.val := by
      by_contra out
      obtain ⟨j, hj, mem⟩ := three (insert i p.val)
        (by rw [card_insert_of_notMem out, two]) (x p)
      rcases mem_insert.mp hj with rfl | inside
      · exact hi mem
      · exact hx p j inside mem
    have inj : Function.Injective x := by
      intro p q e
      apply Subtype.ext
      apply eq_of_subset_of_card_le _ (by rw [two, two])
      intro i hi
      exact unique q i (e ▸ hx p i hi)
    simpa only [size, Fintype.card_fin] using Fintype.card_le_of_injective x inj
  · intro le
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card pairs ≤ Fintype.card (Fin m) by rwa [size, Fintype.card_fin])
    let A (i : Fin n) : Set (Fin m) := {x | ∀ p : pairs, f p = x → i ∉ p.val}
    refine ⟨A, ?_, ?_⟩
    · intro t ht x
      by_cases hit : ∃ p : pairs, f p = x
      · obtain ⟨p, rfl⟩ := hit
        obtain ⟨i, hi, out⟩ := exists_mem_notMem_of_card_lt_card
          (show p.val.card < t.card by rw [two, ht]; decide)
        exact ⟨i, hi, fun q h => (f.injective h).symm ▸ out⟩
      · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < t.card by omega)
        exact ⟨i, hi, fun p h => (hit ⟨p, h⟩).elim⟩
    · intro p hp
      let q : pairs := ⟨p, mem_powersetCard.mpr ⟨subset_univ _, hp⟩⟩
      exact ⟨f q, fun i hi h => h q rfl hi⟩

public theorem solution :
    IsGreatest {n | ∃ A : Fin n → Set (Fin 2019), Valid A} 64 := by
  refine ⟨(possible 2019 64).mpr (by rw [Nat.choose_two_right]; decide), ?_⟩
  intro n h
  by_contra! gt
  have bad := (Nat.choose_le_choose 2 (show 65 ≤ n by omega)).trans ((possible _ _).mp h)
  rw [Nat.choose_two_right] at bad
  omega

end Bariz.Turkey.GTST2019.P1
