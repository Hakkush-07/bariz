module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 1997, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h448857p2526252)

## Restatement

A football league has $18$ teams with $20$ players each. When a player
moves from a team of $x$ players to a team of $y$ players, the federation
earns $y-x$ billion liras. A negative amount means the federation pays
the difference. Players can move any number of times.

At the end of the season twelve teams again have $20$ players each,
and the remaining six have $16,16,21,22,22,23$. What is the maximum
possible net gain of the federation?

## Solution

Let $S$ be the sum of the squares of the differences between the team
sizes and $20$. A transfer increases $S$ by
$$
(x-21)^2+(y-19)^2-(x-20)^2-(y-20)^2=2(y-x)+2.
$$
The final value of $S$ is $50$, so the gain in billions is $25$ minus
the number of transfers.

The two teams with $16$ players must each lose at least four players.
Eight transfers suffice by sending them directly to the four teams
that need players. Thus the maximum gain is $17$ billion liras. $\square$

## Formalization

We subtract the sum of the absolute deviations from $S$. It increases
by at most two per transfer, so the resulting potential increases by
at least twice the gain.
-/

namespace Bariz.Turkey.TST1997.P3

open Finset

public abbrev Team := Fin 18
public abbrev Sizes := Team → ℤ

@[expose] public def finish (i : Team) : ℤ :=
  if i.val < 2 then 16 else if i.val = 2 then 21 else
  if i.val < 5 then 22 else if i.val = 5 then 23 else 20

@[expose] public def move (s : Sizes) (x y : Team) : Sizes :=
  fun i => if i = x then s i - 1 else if i = y then s i + 1 else s i

public inductive Season : Sizes → ℤ → Prop
  | start : Season (fun _ => 20) 0
  | step {s : Sizes} {z : ℤ} (h : Season s z) (x y : Team) (d : x ≠ y) (pos : 0 < s x) :
      Season (move s x y) (z + (s y - s x))

private def value (a : ℤ) := (a - 20) ^ 2 - |a - 20|

private lemma gain {s z} (h : Season s z) : 2 * z ≤ ∑ i, value (s i) := by
  induction h with
  | start => simp [value]
  | @step s z h x y d pos ih =>
    let dx := value (s x - 1) - value (s x)
    let dy := value (s y + 1) - value (s y)
    have change (i) : value (move s x y i) = value (s i) +
        (if x = i then dx else 0) + (if y = i then dy else 0) := by
      by_cases a : i = x
      · subst i
        simp [move, dx, Ne.symm d]
      by_cases b : i = y
      · subst i
        simp [move, dy, d.symm, d]
      simp [move, a, b, Ne.symm a, Ne.symm b]
    simp_rw [change]
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
    unfold dx dy value at *
    have down : |s x - 1 - 20| ≤ |s x - 20| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (s x - 20), neg_le_abs (s x - 20)]
    have up : |s y + 1 - 20| ≤ |s y - 20| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (s y - 20), neg_le_abs (s y - 20)]
    linarith

private lemma attain : Season finish 17 := by
  have a := Season.start.step 0 2 (by decide) (by decide)
  have b := a.step 0 3 (by decide) (by decide)
  have c := b.step 0 3 (by decide) (by decide)
  have d := c.step 0 4 (by decide) (by decide)
  have e := d.step 1 4 (by decide) (by decide)
  have f := e.step 1 5 (by decide) (by decide)
  have g := f.step 1 5 (by decide) (by decide)
  have h := g.step 1 5 (by decide) (by decide)
  have close {s z} (m : Season s z) (hz : z = 17) (hs : s = finish) : Season finish 17 := by
    rwa [← hz, ← hs]
  apply close h (by decide)
  funext i
  fin_cases i <;> decide

public theorem solution : IsGreatest {z | Season finish z} 17 := by
  refine ⟨attain, fun z h => ?_⟩
  have last : (∑ i, value (finish i)) = 34 := by decide
  have := gain h
  rw [last] at this
  omega

end Bariz.Turkey.TST1997.P3
