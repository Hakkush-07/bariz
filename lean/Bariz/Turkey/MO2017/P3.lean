module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2017, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1580659p9752243)

## Restatement

Let $a_{ij}$ be positive real numbers for $1\le i,j\le n$, with
$a_{ij}a_{ji}=1$ for every $i,j$. Set $c_i=\sum_{k=1}^n a_{ki}$. Prove that
$$
\sum_{i=1}^n\frac1{c_i}\le1.
$$

## Solution

Put $t_i=1/c_i$ and $S=\sum_i t_i$. By AM–GM,
$$
2t_it_j\le a_{ji}t_i^2+a_{ij}t_j^2.
$$
Summing over all ordered pairs $(i,j)$ gives
$$
2S^2\le2\sum_i c_it_i^2=2S.
$$
Thus $S\le1$.
$\square$
-/

namespace Bariz.Turkey.MO2017.P3

open Finset

private lemma pair {a b : ℝ} (ha : 0 < a) (hab : a * b = 1) (u v : ℝ) :
    2 * (u * v) ≤ a * u ^ 2 + b * v ^ 2 := by
  apply le_of_mul_le_mul_left _ ha
  linear_combination sq_nonneg (a * u - v) - v ^ 2 * hab

public theorem solution {ι : Type*} [Fintype ι] (a : ι → ι → ℝ)
    (ha : ∀ i j, 0 < a i j) (h : ∀ i j, a i j * a j i = 1) :
    ∑ i, 1 / (∑ k, a k i) ≤ 1 := by
  classical
  let t := fun i => 1 / (∑ k, a k i)
  have column (i : ι) : ∑ j, a j i * (t i) ^ 2 = t i := by
    have hpos : 0 < ∑ k, a k i :=
      sum_pos (fun k _ => ha k i) ⟨i, mem_univ i⟩
    rw [← sum_mul, sq, ← mul_assoc]
    simp [t, hpos.ne']
  have bound : ∑ i, ∑ j, 2 * (t i * t j) ≤
      ∑ i, ∑ j, (a j i * (t i) ^ 2 + a i j * (t j) ^ 2) := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair (ha j i) (h j i) (t i) (t j)
  simp only [← mul_sum, sum_add_distrib, column] at bound
  rw [sum_comm (f := fun i j => a i j * (t j) ^ 2)] at bound
  simp only [column, ← sum_mul] at bound
  change ∑ i, t i ≤ 1
  by_contra! hgt
  linarith [mul_pos (sub_pos.mpr hgt) (show 0 < ∑ i, t i by linarith)]

end Bariz.Turkey.MO2017.P3
