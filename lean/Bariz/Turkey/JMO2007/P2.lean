module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Turkey Junior Mathematical Olympiad 2007, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517358p2910518)

## Restatement

In a volleyball tournament each of $15$ teams plays every other team once,
with no ties. A team qualifies if it loses at most $N$ matches. If at least
$7$ teams qualify, what is the smallest possible value of $N$?

## Solution

Look at seven qualifying teams. The $\binom72=21$ games among them give
$21$ losses, so one of these teams has at least three losses.

Conversely, arrange seven teams around a circle. Let each lose to the next
three teams clockwise and beat all eight remaining teams outside the circle.
The other matches can be decided arbitrarily. Thus $N=3$ works. $\square$
-/

namespace Bariz.Turkey.JMO2007.P2

open Finset

public abbrev Team := Fin 15

@[expose] public def Possible (N : ℕ) : Prop :=
  ∃ (loss : Team → Team → Bool) (S : Finset Team), 7 ≤ S.card ∧
    (∀ i j, i ≠ j → loss i j = !loss j i) ∧ (∀ i, loss i i = false) ∧
    ∀ i ∈ S, (univ.filter fun j => loss i j).card ≤ N

private def cycle (i j : Team) : Bool :=
  if i.val < 7 ∧ j.val < 7 then decide ((j.val + 6 - i.val) % 7 < 3)
  else decide (j.val < i.val)

private lemma tournament : ∀ i j : Team, i ≠ j → cycle i j = !cycle j i := by
  decide +kernel

private lemma scores : ∀ i : Team, i.val < 7 →
    (univ.filter fun j => cycle i j).card ≤ 3 := by
  decide +kernel

public theorem solution : IsLeast {N | Possible N} 3 := by
  constructor
  · exact ⟨cycle, univ.filter fun i => i.val < 7, by decide, tournament,
      by decide, fun i hi => scores i (mem_filter.mp hi).2⟩
  · rintro N ⟨f, S, size, game, diag, losses⟩
    obtain ⟨T, sub, card⟩ := exists_subset_card_eq size
    let a (i j) := if f i j then 1 else 0
    have total (i) (hi : i ∈ T) : (∑ j ∈ T, a i j) ≤ N := by
      unfold a
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (losses i (sub hi))
    have count (i) (hi : i ∈ T) : (∑ j ∈ T, (a i j + a j i)) = 6 := by
      calc
        _ = ∑ j ∈ T, if i = j then 0 else 1 := by
          apply sum_congr rfl
          intro j _
          by_cases h : i = j
          · simp [h, a, diag]
          · simp only [a, game i j h, ite_eq_right h]
            cases f j i <;> decide
        _ = 6 := by
          rw [← sum_erase_add _ _ hi]
          simp only [ite_true, add_zero]
          rw [sum_congr (s₁ := T.erase i) (g := fun _ => 1) rfl
            (fun j hj => ite_eq_right (mem_erase.mp hj).1.symm)]
          simp [card, hi]
    have eq := sum_congr (s₁ := T) rfl count
    simp only [sum_add_distrib, sum_const, card, nsmul_eq_mul] at eq
    rw [sum_comm (f := fun i j => a j i)] at eq
    have le := sum_le_sum total
    rw [sum_const, card, nsmul_eq_mul] at le
    omega

end Bariz.Turkey.JMO2007.P2
