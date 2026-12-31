module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2022, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983561p26754317)

## Restatement

Let $x,y,z$ be positive reals with $x\le 1$. Prove that
$$
xy+y+2z\ge 4\sqrt{xyz}.
$$

## Solution

Since $x\le 1$, we have $y\ge xy$. Thus, by AM–GM,
$$
xy+y+2z\ge 2(xy+z)\ge 4\sqrt{xyz}.\quad\square
$$
-/

namespace Bariz.Turkey.JMO2022.P1

public theorem solution (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ≤ 1) :
    4 * Real.sqrt (x * y * z) ≤ x * y + y + 2 * z := by
  have hxy := mul_nonneg hx.le hy.le
  rw [Real.sqrt_mul hxy]
  nlinarith [mul_le_of_le_one_left hy.le h, sq_nonneg (Real.sqrt (x * y) - Real.sqrt z),
    Real.sq_sqrt hxy, Real.sq_sqrt hz.le]

end Bariz.Turkey.JMO2022.P1
