module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2014, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614346p3655557)

## Restatement

Five airlines serve $36$ cities, with exactly one airline operating a two-way
flight between each pair. A route $A,B,C$ through three distinct cities is
good if the same airline operates both flights. Count a route and its reverse
only once, keeping the middle city fixed. What is the least possible number
of good routes?

## Solution

**Answer.** $3780$.

Fix the middle city and let $d_i$ count its flights with airline $i$.
The number of good routes through it is
$$
\sum_{i=1}^5\binom{d_i}{2}
=\frac12\left(\sum_{i=1}^5 d_i^2-35\right)
\ge\frac12\left(\frac{35^2}5-35\right)=105.
$$
This gives at least $36\cdot105=3780$ routes.

Label the cities $0,1,\ldots,34,\infty$. Give the flight between finite
cities $i,j$ the label $i+j$ modulo $35$, and that between $i$ and $\infty$
the label $2i$ modulo $35$. At each finite city the flight to $\infty$
supplies exactly the missing label. At $\infty$ all labels occur once
because $2$ is coprime to $35$. Give each airline seven labels. Every
city now has seven flights on each airline, attaining equality. $\square$
-/

namespace Bariz.Turkey.MO2014.P6

open Finset

public abbrev City := Fin 36
public abbrev Airline := Fin 5
public abbrev Schedule := City → City → Airline

@[expose] public def degree (f : Schedule) (i : City) (c : Airline) :=
  ((univ.erase i).filter fun j => f i j = c).card

/-- Choose the middle city, the airline, then an unordered pair of endpoints. -/
@[expose] public def routes (f : Schedule) := ∑ i, ∑ c, (degree f i c).choose 2

private lemma tangent (d : ℕ) : 6 * d ≤ d.choose 2 + 21 := by
  rw [Nat.choose_two_right]
  cases d with
  | zero => decide
  | succ n =>
    rw [Nat.succ_sub_one]
    have h : 12 * (n + 1) ≤ (n + 1) * n + 42 := by
      rcases le_or_gt n 5 with a | a
      · nlinarith
      · nlinarith
    omega

private lemma lower (f : Schedule) : 3780 ≤ routes f := by
  have localBound (i : City) : 105 ≤ ∑ c, (degree f i c).choose 2 := by
    have count : ∑ c, degree f i c = 35 := by
      unfold degree
      rw [sum_card_fiberwise_eq_card_filter]
      simp [City, card_erase_of_mem]
    have h := sum_le_sum (s := univ) fun c _ => tangent (degree f i c)
    rw [sum_add_distrib, ← mul_sum, count] at h
    rw [show (∑ _ : Airline, (21 : ℕ)) = 105 by simp [Airline]] at h
    omega
  have le := sum_le_sum (s := univ) fun i _ => localBound i
  simpa [City, routes] using le

private def label (i j : City) : ℕ :=
  if i.val = 35 then (2 * j.val) % 35
  else if j.val = 35 then (2 * i.val) % 35 else (i.val + j.val) % 35

private lemma unique (i j k : City) (a : j ≠ i) (b : k ≠ i)
    (e : label i j = label i k) : j = k := by
  apply Fin.ext
  have hj : j.val ≠ i.val := fun h => a (Fin.ext h)
  have hk : k.val ≠ i.val := fun h => b (Fin.ext h)
  unfold label at e
  split_ifs at e <;> omega

private def exampleFlights (i j : City) : Airline :=
  ⟨label i j / 7, by unfold label; split_ifs <;> omega⟩

private lemma capacity (i : City) (c : Airline) : degree exampleFlights i c ≤ 7 := by
  have bound := card_le_card_of_injOn
    (s := (univ.erase i).filter fun j => exampleFlights i j = c)
    (t := Ico (7 * c.val) (7 * c.val + 7)) (label i)
    (by
      intro j hj
      have h : label i j / 7 = c.val := congrArg Fin.val (mem_filter.mp hj).2
      exact mem_Ico.mpr (by omega))
    (fun j hj k hk => unique i j k (mem_erase.mp (mem_filter.mp hj).1).1
      (mem_erase.mp (mem_filter.mp hk).1).1)
  simpa [degree, Nat.card_Ico] using bound

public theorem solution :
    (∀ f : Schedule, (∀ i j, f i j = f j i) → 3780 ≤ routes f) ∧
    ∃ f : Schedule, (∀ i j, f i j = f j i) ∧ routes f = 3780 := by
  refine ⟨fun f _ => lower f, exampleFlights, ?_, le_antisymm ?_ (lower _)⟩
  · intro i j
    apply Fin.ext
    simp only [exampleFlights, label]
    split_ifs <;> omega
  have h (i : City) (c : Airline) : (degree exampleFlights i c).choose 2 ≤ 21 :=
    (Nat.choose_le_choose 2 (capacity i c)).trans (by decide)
  have le := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun c _ => h i c
  simpa [routes, City, Airline] using le

end Bariz.Turkey.MO2014.P6
