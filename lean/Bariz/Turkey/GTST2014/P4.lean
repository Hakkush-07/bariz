module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey EGMO Team Selection Test 2014, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1279860p6728317)

## Restatement

Let $x,y,z$ be positive real numbers satisfying $x+y+z\ge x^2+y^2+z^2$.
Prove that
$$
\frac{x^2+3}{x^3+1}+\frac{y^2+3}{y^3+1}+\frac{z^2+3}{z^3+1}\ge6.
$$

## Solution

For $t\ge0$ we have
$$
\frac{t^2+3}{t^3+1}-2-2(t-t^2)
=\frac{(t-1)^2(2t^3+2t^2+1)}{t^3+1}\ge0.
$$
Applying this to $x,y,z$ gives the lower bound
$6+2(x+y+z-x^2-y^2-z^2)\ge6$. Equality holds for $x=y=z=1$. $\square$
-/

namespace Bariz.Turkey.GTST2014.P4

private lemma bound {t : ℝ} (ht : 0 ≤ t) : 2 + 2 * (t - t ^ 2) ≤ (t ^ 2 + 3) / (t ^ 3 + 1) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ (t - 1) ^ 2 * (2 * t ^ 3 + 2 * t ^ 2 + 1) by positivity]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ x + y + z) :
    6 ≤ (x ^ 2 + 3) / (x ^ 3 + 1) + (y ^ 2 + 3) / (y ^ 3 + 1) +
      (z ^ 2 + 3) / (z ^ 3 + 1) := by
  linarith [bound hx.le, bound hy.le, bound hz.le]

end Bariz.Turkey.GTST2014.P4
