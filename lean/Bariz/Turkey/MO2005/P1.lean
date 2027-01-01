module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2005, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h375197p2070752)

## Restatement

Prove that for all positive real numbers $a,b,c,d$,
$$
\sqrt{a^4+c^4}+\sqrt{a^4+d^4}+\sqrt{b^4+c^4}+\sqrt{b^4+d^4}
\ge 2\sqrt2(ad+bc).
$$

## Solution

By Cauchy–Schwarz, $\sqrt2\sqrt{x^4+y^4}\ge x^2+y^2$.
Applying this to each term, we see that $\sqrt2$ times the left side
is at least
$$
2(a^2+b^2+c^2+d^2)\ge 4(ad+bc),
$$
as required. $\square$
-/

namespace Bariz.Turkey.MO2005.P1

private lemma pair (x y : ℝ) : x ^ 2 + y ^ 2 ≤ √2 * √(x ^ 4 + y ^ 4) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (x ^ 2 - y ^ 2)]

public theorem solution (a b c d : ℝ) :
    2 * √2 * (a * d + b * c) ≤
      √(a ^ 4 + c ^ 4) + √(a ^ 4 + d ^ 4) + √(b ^ 4 + c ^ 4) + √(b ^ 4 + d ^ 4) := by
  apply le_of_mul_le_mul_left _ (show 0 < √2 by positivity)
  calc
    _ = 2 * (√2 ^ 2) * (a * d + b * c) := by ring
    _ = 4 * (a * d + b * c) := by rw [Real.sq_sqrt (by norm_num)]; ring
    _ ≤ _ := by
      linarith only [pair a c, pair a d, pair b c, pair b d,
        sq_nonneg (a - d), sq_nonneg (b - c)]

end Bariz.Turkey.MO2005.P1
