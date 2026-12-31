module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1996, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191640p5815071)

## Restatement

Let $x>2$ be real. Bob writes $1,x,x^2,\ldots,x^{1996}$ on $1997$ labels,
one number per label, and puts each label in one of his two pockets.
Prove that the sum of the numbers in one pocket cannot equal the sum
of the numbers in the other.

## Solution

The pocket containing $x^{1996}$ has the larger sum. Indeed, for any
$n\ge 1$ and $x\ge 2$,
$$
1+x+\cdots+x^{n-1}<x^n.
$$
This holds for $n=1$. For the induction step, adding $x^n$ gives a sum less than
$2x^n\le x^{n+1}$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1996.P3

open Finset

lemma dominates {x : ℝ} (hx : 2 ≤ x) (n : ℕ) : ∑ i ∈ range n, x ^ i < x ^ n := by
  have pos : 0 < x := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ x ^ n by positivity)]

lemma heavier {x : ℝ} (hx : 2 ≤ x) {n : ℕ} {a b : Finset ℕ}
    (top : n ∈ a) (small : b ⊆ range n) : ∑ i ∈ b, x ^ i < ∑ i ∈ a, x ^ i := by
  have pos : 0 < x := by linarith
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg small (by intros; positivity)) ?_
  exact (dominates hx n).trans_le (single_le_sum (fun _ _ => by positivity) top)

public theorem unequal {x : ℝ} (hx : 2 ≤ x) (n : ℕ) (a b : Finset ℕ)
    (cover : a ∪ b = range (n + 1)) (disj : Disjoint a b) :
    ∑ i ∈ a, x ^ i ≠ ∑ i ∈ b, x ^ i := by
  have smaller {u v : Finset ℕ} (e : u ∪ v = range (n + 1)) (d : Disjoint u v)
      (hn : n ∈ u) : v ⊆ range n := by
    intro i hi
    have h := mem_range.mp (e ▸ mem_union_right u hi : i ∈ range (n + 1))
    have ne : i ≠ n := by rintro rfl; exact disjoint_left.mp d hn hi
    exact mem_range.mpr (by omega)
  have hn : n ∈ a ∪ b := by rw [cover]; simp
  rcases mem_union.mp hn with h | h
  · exact (heavier hx h (smaller cover disj h)).ne'
  · exact (heavier hx h (smaller ((union_comm _ _).trans cover) disj.symm h)).ne

public theorem solution {x : ℝ} (hx : 2 < x) (a b : Finset ℕ)
    (cover : a ∪ b = range 1997) (disj : Disjoint a b) :
    ∑ i ∈ a, x ^ i ≠ ∑ i ∈ b, x ^ i :=
  unequal hx.le 1996 a b cover disj

end Bariz.Turkey.Akdeniz1996.P3
