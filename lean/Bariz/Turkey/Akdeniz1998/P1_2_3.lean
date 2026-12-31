module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Akdeniz University Mathematical Olympiad 1998, High Schools 1 and 2, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191693p5815374)

## Restatement

Let $x,y,z$ be nonnegative real numbers with $x+y+z\le3$. Prove that
$$
\frac2{1+x}+\frac2{1+y}+\frac2{1+z}\ge3.
$$

## Solution

For $t\ge0$ we have
$$
\frac2{1+t}=\frac{3-t}{2}+\frac{(t-1)^2}{2(1+t)}\ge\frac{3-t}{2}.
$$
Summing for $t=x,y,z$ gives a lower bound of $(9-x-y-z)/2\ge3$.
Equality holds for $x=y=z=1$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P1_2_3

private lemma estimate {t : ℝ} (ht : 0 ≤ t) : (3 - t) / 2 ≤ 2 / (1 + t) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 + t)]
  linarith [sq_nonneg (t - 1)]

public theorem solution {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (sum : x + y + z ≤ 3) : 3 ≤ 2 / (1 + x) + 2 / (1 + y) + 2 / (1 + z) := by
  linarith [estimate hx, estimate hy, estimate hz]

end Bariz.Turkey.Akdeniz1998.P1_2_3
