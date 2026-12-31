module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2011, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h487000p2728804)

## Restatement

Prove that for all positive real numbers $x,y$,
$$
1\le \frac{(x+y)(x^3+y^3)}{(x^2+y^2)^2}\le\frac98.
$$

## Solution

Let $A=(x+y)(x^3+y^3)$ and $B=(x^2+y^2)^2$. Then
$$
A-B=xy(x-y)^2\ge0,\qquad 9B-8A=(x^2-4xy+y^2)^2\ge0.
$$
Since $B>0$, this proves both inequalities. $\square$
-/

namespace Bariz.Turkey.JMO2011.P1

public theorem solution {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 ≤ (x + y) * (x ^ 3 + y ^ 3) / (x ^ 2 + y ^ 2) ^ 2 ∧
    (x + y) * (x ^ 3 + y ^ 3) / (x ^ 2 + y ^ 2) ^ 2 ≤ 9 / 8 := by
  have pos : 0 < (x ^ 2 + y ^ 2) ^ 2 := by positivity
  rw [le_div_iff₀ pos, div_le_div_iff₀ pos (by positivity)]
  constructor
  · linarith only [mul_nonneg (mul_pos hx hy).le (sq_nonneg (x - y))]
  · linarith only [sq_nonneg (x ^ 2 - 4 * x * y + y ^ 2)]

end Bariz.Turkey.JMO2011.P1
