module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Akdeniz University Mathematical Olympiad 1998, High School 3, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192083p5818905)

## Restatement

Let $x\ge y\ge z>0$ be real numbers. Prove that
$$
\frac{x^2-y^2}{z}+\frac{z^2-y^2}{x}+\frac{x^2-z^2}{y}\ge3x-4y+z.
$$

## Solution

Factor the differences of squares. Using $x+y\ge2z$, $z+y\le2x$
and $x+z\ge y$, we obtain
$$
\frac{x^2-y^2}{z}\ge2(x-y),\qquad
\frac{z^2-y^2}{x}\ge2(z-y),\qquad
\frac{x^2-z^2}{y}\ge x-z.
$$
In the middle inequality the factor $z-y$ is nonpositive.
Adding the three inequalities finishes the proof. $\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P3_3

public theorem solution {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 < z) :
    3 * x - 4 * y + z ≤ (x ^ 2 - y ^ 2) / z + (z ^ 2 - y ^ 2) / x +
      (x ^ 2 - z ^ 2) / y := by
  have hy := hz.trans_le hyz
  have hx := hy.trans_le hxy
  have first : 2 * (x - y) ≤ (x ^ 2 - y ^ 2) / z := by
    rw [le_div_iff₀ hz]
    linarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y - 2 * z by linarith)]
  have second : 2 * (z - y) ≤ (z ^ 2 - y ^ 2) / x := by
    rw [le_div_iff₀ hx]
    linarith [mul_nonneg (sub_nonneg.mpr hyz) (show 0 ≤ 2 * x - z - y by linarith)]
  have third : x - z ≤ (x ^ 2 - z ^ 2) / y := by
    rw [le_div_iff₀ hy]
    linarith [mul_nonneg (sub_nonneg.mpr (hyz.trans hxy)) (show 0 ≤ x + z - y by linarith)]
  linarith

end Bariz.Turkey.Akdeniz1998.P3_3
