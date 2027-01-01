module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Turkey Team Selection Test 2005, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433653p2450319)

## Restatement

Prove that for every integer $n\ge2$ and all integers $a_1,\ldots,a_n$,
$$
\prod_{1\le i<j\le n}(j-i)\ \Bigm|\ \prod_{1\le i<j\le n}(a_j-a_i).
$$

## Solution

Subtract the smallest of the $a_i$ from each of them. This leaves all
differences unchanged, so we may assume that $a_i\ge0$.

The Vandermonde determinant with rows $(1,a_i,\ldots,a_i^{n-1})$ equals
the product on the right. In its column of degree $k$ replace $x^k$ by
$$
x(x-1)\cdots(x-k+1)=k!\binom{x}{k}.
$$
This does not change the determinant, since the new polynomial is monic
and differs from $x^k$ by a combination of lower powers. Now factor $k!$
out of each column. What remains is an integer determinant, and the
product of the factors taken out is
$$
0!\,1!\cdots(n-1)!=\prod_{1\le i<j\le n}(j-i).
$$
$\square$
-/

namespace Bariz.Turkey.TST2005.P4

open Finset Matrix

public theorem solution {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℤ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, ((j.val : ℤ) - i.val)) ∣
      ∏ i : Fin n, ∏ j ∈ Ioi i, (a j - a i) := by
  cases n with
  | zero => omega
  | succ n =>
    let indices : Fin (n + 1) → ℤ := fun i ↦ i.val
    change (∏ i, ∏ j ∈ Ioi i, (indices j - indices i)) ∣ _
    rw [← det_vandermonde indices, ← det_vandermonde a]
    unfold indices
    rw [det_vandermonde_id_eq_superFactorial]
    exact superFactorial_dvd_vandermonde_det a

end Bariz.Turkey.TST2005.P4
