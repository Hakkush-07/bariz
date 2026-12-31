module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Turkey EGMO Team Selection Test 2023, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3038050p27346057)

## Restatement

Let $n$ be a positive integer and $P,Q$ be real polynomials satisfying
$$
P(x)=x^nQ(1/x)\quad(x\ne0),\qquad P(x)\ge Q(x)\quad(x\in\mathbb R).
$$
Prove that $P(x)=Q(x)$ for all real $x$.

## Solution

The reciprocal identity only makes sense for $x\ne0$. Applying it at
both $x$ and $1/x$, we get for every $x>0$
$$
P(x)=x^nQ(1/x)\le x^nP(1/x)=Q(x)\le P(x).
$$
Thus $P-Q$ has infinitely many roots, so it is the zero polynomial. $\square$
-/

namespace Bariz.Turkey.GTST2023.P4

open Polynomial

public theorem solution (n : ℕ) (_hn : 0 < n) (P Q : ℝ[X])
    (recip : ∀ x : ℝ, x ≠ 0 → P.eval x = x ^ n * Q.eval (1 / x))
    (ge : ∀ x, Q.eval x ≤ P.eval x) : P = Q := by
  apply eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro x hx
  change 0 < x at hx
  apply le_antisymm _ (ge x)
  calc
    P.eval x = x ^ n * Q.eval (1 / x) := recip x hx.ne'
    _ ≤ x ^ n * P.eval (1 / x) := mul_le_mul_of_nonneg_left (ge _) (pow_nonneg hx.le _)
    _ = Q.eval x := by
      rw [recip _ (one_div_ne_zero hx.ne'), one_div_one_div, ← mul_assoc, ← mul_pow,
        mul_one_div_cancel hx.ne', one_pow, one_mul]

end Bariz.Turkey.GTST2023.P4
