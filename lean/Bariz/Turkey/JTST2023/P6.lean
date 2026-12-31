module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Turkey JBMO Team Selection Test 2023, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063113p27627698)

## Restatement

One marble is placed on each of $33$ distinct squares of a $10\times10$
chessboard. On each empty square, write the total number of marbles in
its row and column. What is the maximum sum of the numbers written on the board?

## Solution

**Answer.** $438$.

A row containing $t$ marbles contributes $t(10-t)$. Since $t$ is an integer,
$(t-3)(t-4)\ge0$, so
$$
t(10-t)\le 3t+12.
$$
Summing over the rows gives at most $3\cdot33+10\cdot12=219$, and we
get the same bound for the columns. Thus the sum is at most $438$.

For equality, number the rows and columns from $0$ to $9$, working modulo
$10$. In row $i$ put marbles in columns $i,i+1,i+2$. In the first three
rows, also put one in column $i+3$. Then each row and column has either
three or four marbles, giving equality throughout. $\square$
-/

namespace Bariz.Turkey.JTST2023.P6

open Finset

/-- A row is specified by its occupied columns. -/
public abbrev Board := Fin 10 → Finset (Fin 10)

@[expose] public def columns (b : Board) : Board := fun j => {i | j ∈ b i}

@[expose] public def score (b : Board) :=
  ∑ i, ∑ j ∈ (b i)ᶜ, ((b i).card + (columns b j).card)

private lemma col_total (b : Board) : ∑ j, (columns b j).card = ∑ i, (b i).card := by
  simp only [columns, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp

private lemma swap (b : Board) :
    ∑ i, ∑ j ∈ (b i)ᶜ, (columns b j).card = ∑ j, ∑ _i ∈ (columns b j)ᶜ, (columns b j).card := by
  have eq (s : Finset (Fin 10)) : sᶜ = univ.filter (fun i => i ∉ s) := by
    ext
    simp
  simp only [eq, sum_filter]
  rw [sum_comm]
  simp [columns]

private lemma bound (b : Board) (h : ∑ i, (b i).card = 33) :
    ∑ i, ∑ _j ∈ (b i)ᶜ, (b i).card ≤ 219 := by
  have per (i : Fin 10) : ∑ _j ∈ (b i)ᶜ, (b i).card ≤ 3 * (b i).card + 12 := by
    rw [sum_const, smul_eq_mul, card_compl, Fintype.card_fin]
    have size : (b i).card ≤ 10 := card_le_univ _
    generalize (b i).card = t at *
    interval_cases t <;> decide
  have total := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_add_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  exact total

private def exampleBoard : Board := fun i =>
  {i, i + 1, i + 2} ∪ if i.val < 3 then {i + 3} else ∅

public theorem solution : IsGreatest {n | ∃ b : Board, ∑ i, (b i).card = 33 ∧ score b = n} 438 := by
  constructor
  · exact ⟨exampleBoard, by decide +kernel, by decide +kernel⟩
  · rintro _ ⟨b, h, rfl⟩
    have h' := (col_total b).trans h
    unfold score
    simp only [sum_add_distrib]
    rw [swap]
    exact add_le_add (bound b h) (bound (columns b) h')

end Bariz.Turkey.JTST2023.P6
