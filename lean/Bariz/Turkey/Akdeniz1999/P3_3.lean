module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Akdeniz University Mathematical Olympiad 1999, High School 3, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192242p5819976)

## Restatement

Let $x,y>\sqrt2$. Prove that
$$
x^4-x^3y+x^2y^2-xy^3+y^4>x^2+y^2.
$$

## Solution

We have
$$
x^4-x^3y-xy^3+y^4=(x-y)^2(x^2+xy+y^2)\ge0.
$$
Also $x^2,y^2>2$, so $x^2y^2>\frac12(2x^2+2y^2)$. Adding gives the result.
$\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P3_3

public theorem solution {x y : ℝ} (hx : √2 < x) (hy : √2 < y) :
    x ^ 2 + y ^ 2 < x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 := by
  have px := (Real.sqrt_nonneg _).trans_lt hx
  have py := (Real.sqrt_nonneg _).trans_lt hy
  have sx := (Real.sqrt_lt' px).mp hx
  have sy := (Real.sqrt_lt' py).mp hy
  have high : x ^ 2 + y ^ 2 < x ^ 2 * y ^ 2 := by
    linarith [mul_lt_mul_of_pos_right sx (sq_pos_of_pos py),
      mul_lt_mul_of_pos_left sy (sq_pos_of_pos px)]
  linarith [show 0 ≤ (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2) by positivity]

end Bariz.Turkey.Akdeniz1999.P3_3
