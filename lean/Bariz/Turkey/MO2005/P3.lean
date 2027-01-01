module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2005, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h375199p2070772)

## Restatement

There are $n+1$ cities in a country, one of them the capital. Each flight
comes with a return flight on the same day. There may be several such pairs
between two cities. Write $d_A$ for the daily number of departures from $A$.
For every city other than the capital, $d_A\le n$. For any two distinct
noncapital cities $A,B$ with no direct flight, $d_A+d_B\le n$.

Find the maximum daily number of pairs of flights and all timetables attaining it.

## Solution

The maximum is $n(n+1)/2$, attained only by having one pair between every
two cities.

Number the cities other than the capital from $1$ to $n$. Write $f_{ij}$
for the number of pairs between $i,j$, and put $f_{ii}=0$. For all $i,j$,
$$
d_i+d_j\le n(1+f_{ij}+\delta_{ij}),
$$
where $\delta_{ij}$ equals $1$ if $i=j$ and $0$ otherwise. Indeed, the
right side is at least $2n$ unless the cities are distinct and unconnected.

Summing over all ordered pairs and dividing by $n$, we get
$$
2\sum_i d_i-\sum_{i,j} f_{ij}\le n(n+1).
$$
The left side counts each pair of flights twice, including the ones to the
capital. For equality, the diagonal inequalities give $d_i=n$ for all $i$,
and the others now give $f_{ij}=1$ for $i\ne j$. This leaves exactly one
pair from each city to the capital. Conversely this timetable works. $\square$
-/

namespace Bariz.Turkey.MO2005.P3

open Finset

/-- The capital is separate. The matrix counts pairs between all other cities. -/
public structure Timetable (n : ℕ) where
  capital : Fin n → ℕ
  pairs : Fin n → Fin n → ℕ
  symmetric : ∀ i j, pairs i j = pairs j i
  diagonal : ∀ i, pairs i i = 0

variable {n : ℕ}

namespace Timetable

variable (F : Timetable n)

@[expose] public def departures (i) := F.capital i + ∑ j, F.pairs i j

public def Valid : Prop :=
  (∀ i, F.departures i ≤ n) ∧
    ∀ i j, i ≠ j → F.pairs i j = 0 → F.departures i + F.departures j ≤ n

@[expose] public def count :=
  (2 * ∑ i, F.capital i + ∑ i, ∑ j, F.pairs i j) / 2

public def Complete : Prop :=
  (∀ i, F.capital i = 1) ∧ ∀ i j, i ≠ j → F.pairs i j = 1

private def charge (i j : Fin n) :=
  n + n * F.pairs i j + if i = j then n else 0

private lemma pair_bound (h : F.Valid) (i j : Fin n) :
    F.departures i + F.departures j ≤ F.charge i j := by
  have := h.1 i
  have := h.1 j
  unfold charge
  split
  · omega
  · rename_i ne
    by_cases zero : F.pairs i j = 0
    · have := h.2 i j ne zero
      omega
    have : n ≤ n * F.pairs i j := Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma sharp (hn : 0 < n) (valid : F.Valid)
    (reach : n * (n + 1) / 2 ≤ F.count) : F.Complete := by
  have pair (i j) (_ : j ∈ univ) := F.pair_bound valid i j
  have row (i) (_ : i ∈ univ) := sum_le_sum (pair i)
  have all : ∑ i, ∑ j, (F.departures i + F.departures j) = ∑ i, ∑ j, F.charge i j := by
    refine le_antisymm (sum_le_sum row) ?_
    have twice := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    unfold count at reach
    simp only [charge, departures, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
    have h : n * (n + 1) ≤ 2 * (∑ i, F.capital i) + ∑ i, ∑ j, F.pairs i j := by omega
    nlinarith [Nat.mul_le_mul_left n h]
  have eq (i j) : F.departures i + F.departures j = F.charge i j :=
    (sum_eq_sum_iff_of_le (pair i)).mp
      ((sum_eq_sum_iff_of_le row).mp all i (mem_univ _)) j (mem_univ _)
  have full (i) : F.departures i = n := by
    have e := eq i i
    simp [charge, F.diagonal] at e
    omega
  have get (i j) : F.pairs i j = if i = j then 0 else 1 := by
    split
    · subst j; exact F.diagonal _
    · rename_i ij
      have e := eq i j
      simp [full, charge, ij] at e
      exact Nat.eq_of_mul_eq_mul_left hn (by omega)
  refine ⟨fun i => ?_, fun i j ne => by simp [get, ne]⟩
  have e := full i
  have rowSum : (∑ j, F.pairs i j) + 1 = n := by
    have : ∑ j, (F.pairs i j + if i = j then 1 else 0) = ∑ _ : Fin n, 1 :=
      sum_congr rfl fun j _ => by rw [get]; split <;> simp
    simpa [sum_add_distrib] using this
  unfold departures at e
  omega

private lemma complete_count (c : F.Complete) :
    F.Valid ∧ F.count = n * (n + 1) / 2 := by
  have row (i) : (∑ j, F.pairs i j) + 1 = n := by
    have : ∑ j, (F.pairs i j + if i = j then 1 else 0) = ∑ _ : Fin n, 1 := by
      apply sum_congr rfl
      intro j _
      by_cases e : i = j
      · simp [e, F.diagonal]
      · simp [e, c.2 i j e]
    simpa [sum_add_distrib] using this
  have full (i) : F.departures i = n := by
    unfold departures; rw [c.1]; exact (add_comm _ _).trans (row i)
  refine ⟨⟨fun i => (full i).le, fun i j ne e => by have := c.2 i j ne; omega⟩, ?_⟩
  have sum := sum_congr (s₁ := univ) rfl fun i _ => row i
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at sum
  unfold count
  rw [show (∑ i, F.capital i) = n by simp [c.1]]
  congr 1
  nlinarith

end Timetable

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∃ F : Timetable n, F.Valid ∧ F.count = n * (n + 1) / 2) ∧
    ∀ F : Timetable n, F.Valid → F.count ≤ n * (n + 1) / 2 ∧
      (F.count = n * (n + 1) / 2 ↔ F.Complete) := by
  constructor
  · let F : Timetable n := ⟨fun _ => 1, fun i j => if i = j then 0 else 1,
      fun i j => by simp [eq_comm], fun i => by simp⟩
    exact ⟨F, F.complete_count ⟨fun _ => rfl, fun i j ne => by simp [F, ne]⟩⟩
  intro F h
  have eq := fun c => (F.complete_count c).2
  exact ⟨le_of_not_gt fun g => g.ne (eq (F.sharp hn h g.le)).symm,
    fun e => F.sharp hn h e.ge, eq⟩

end Bariz.Turkey.MO2005.P3
