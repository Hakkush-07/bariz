module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 1996, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433851p2451147)

## Restatement

Let $0=x_1<x_2<\cdots<x_{2n+1}=1$ be real numbers with
$x_{i+1}-x_i\le h$ for $1\le i\le 2n$. Prove that
$$
\frac{1-h}2<\sum_{i=1}^n x_{2i}(x_{2i+1}-x_{2i-1})\le\frac{1+h}2.
$$

## Solution

For $a=x_{2i-1}$, $b=x_{2i}$ and $c=x_{2i+1}$ we have
$$
2b(c-a)-(c^2-a^2)=((b-a)-(c-b))(c-a).
$$
Both gaps lie in $(0,h]$, so their difference lies strictly between
$-h$ and $h$. Summing over all triples, the $c^2-a^2$ and the $c-a$
each telescope to $1$. Thus twice the desired sum lies strictly between
$1-h$ and $1+h$. $\square$

## Formalization

We number the points starting at zero.
-/

namespace Bariz.Turkey.TST1996.P3

open Finset

public theorem solution {n : ℕ} {x : ℕ → ℝ} {h : ℝ} (start : x 0 = 0)
    (finish : x (2 * n) = 1)
    (step : ∀ i < 2 * n, x i < x (i + 1) ∧ x (i + 1) - x i ≤ h) :
    let S := ∑ i ∈ range n, x (2 * i + 1) * (x (2 * (i + 1)) - x (2 * i))
    (1 - h) / 2 < S ∧ S ≤ (1 + h) / 2 := by
  have ne : n ≠ 0 := by rintro rfl; simp [start] at finish
  let l (i) := x (2 * i) ^ 2 - h * x (2 * i)
  let r (i) := x (2 * i) ^ 2 + h * x (2 * i)
  let term (i) := x (2 * i + 1) * (x (2 * (i + 1)) - x (2 * i))
  have bounds (i) (hi : i ∈ range n) :
      l (i + 1) - l i < 2 * term i ∧ 2 * term i < r (i + 1) - r i := by
    rw [mem_range] at hi
    obtain ⟨ab, p⟩ := step (2 * i) (by omega)
    obtain ⟨bc, q⟩ := step (2 * i + 1) (by omega)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at bc q
    have ac := sub_pos.mpr (ab.trans bc)
    unfold l r term
    constructor
    · linarith only [mul_lt_mul_of_pos_right
        (show -h < 2 * x (2 * i + 1) - x (2 * i) - x (2 * (i + 1)) by linarith) ac]
    · linarith only [mul_lt_mul_of_pos_right
        (show 2 * x (2 * i + 1) - x (2 * i) - x (2 * (i + 1)) < h by linarith) ac]
  have lower := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr ne) fun i hi => (bounds i hi).1
  have upper := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr ne) fun i hi => (bounds i hi).2
  rw [sum_range_sub, ← mul_sum] at lower upper
  simp [l, r, start, finish] at lower upper
  change (1 - h) / 2 < ∑ i ∈ range n, term i ∧ ∑ i ∈ range n, term i ≤ (1 + h) / 2
  constructor <;> linarith

end Bariz.Turkey.TST1996.P3
