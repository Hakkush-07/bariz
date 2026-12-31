module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 1, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191647p5815096)

## Restatement

Let $x,y$ be positive real numbers. Prove that
$$
x^2\sqrt{\frac{x}{y}}+y^2\sqrt{\frac{y}{x}}\ge x^2+y^2.
$$

## Solution

Let $a=\sqrt x$ and $b=\sqrt y$. Multiplying by $ab$, the inequality becomes
$$
a^6+b^6-ab(a^4+b^4)=(a-b)(a^5-b^5)\ge0.
$$
Equality holds exactly when $x=y$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P1_2

private lemma factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2) ^ 2 + (b ^ 2) ^ 2 ≤
      (a ^ 2) ^ 2 * (a / b) + (b ^ 2) ^ 2 * (b / a) := by
  field_simp
  linarith [show 0 ≤ (a - b) ^ 2 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)
    by positivity]

public theorem solution {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 + y ^ 2 ≤ x ^ 2 * √(x / y) + y ^ 2 * √(y / x) := by
  rw [Real.sqrt_div hx.le, Real.sqrt_div hy.le]
  simpa only [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] using
    factor (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)

end Bariz.Turkey.Akdeniz1997.P1_2
