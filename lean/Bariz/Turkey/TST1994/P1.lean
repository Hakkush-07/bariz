module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 1994, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396462p2204685)

## Restatement

Let $f:\mathbb Z\to\mathbb R$ satisfy $f(x)+f(x+3)=x^2$ for all
integers $x$. If $f(19)=94$, find $f(94)$.

## Solution

Writing $g(x)=2f(x)-x^2+3x$, we get $g(x+3)=-g(x)$. Hence $g$ has
period six. Since $f(22)=19^2-94=267$ and $94=22+12\cdot6$, we have
$g(94)=g(22)=116$. It follows that
$$
f(94)=\frac{94^2-3\cdot94+116}2=4335.
$$
$\square$
-/

namespace Bariz.Turkey.TST1994.P1

public theorem solution (f : ℤ → ℝ) (h : ∀ x, f x + f (x + 3) = (x : ℝ) ^ 2)
    (h₀ : f 19 = 94) : f 94 = 4335 := by
  let g (x : ℤ) := 2 * f x - (x : ℝ) ^ 2 + 3 * x
  have neg (x) : g (x + 3) = -g x := by
    unfold g
    push_cast
    linarith [h x]
  have per (k : ℕ) : g (22 + 6 * k) = g 22 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (22 : ℤ) + 6 * (↑(k + 1 : ℕ) : ℤ) = 22 + 6 * k + 3 + 3 by omega,
        neg, neg, neg_neg, ih]
  have e := per 12
  have t := h 19
  unfold g at e
  norm_num at e t
  linarith

end Bariz.Turkey.TST1994.P1
