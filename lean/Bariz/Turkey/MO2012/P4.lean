module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2012, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h508908p2859975)

## Restatement

Prove that for all positive real numbers $x,y,z$,
$$
\frac{x(2x-y)}{y(2z+x)}+\frac{y(2y-z)}{z(2x+y)}+\frac{z(2z-x)}{x(2y+z)}\ge1.
$$

## Solution

Add $1$ to each term and divide by $2$. It remains to show that
$$
\sum_{\mathrm{cyc}}\left(\frac{x^2}{y(2z+x)}+\frac{z^2}{z(2z+x)}\right)\ge2.
$$
Apply Cauchy–Schwarz to all six fractions at once. The sum of the
denominators is
$$
\sum_{\mathrm{cyc}}(y+z)(2z+x)=2(x+y+z)^2,
$$
so the left side is at least $\frac{(2x+2y+2z)^2}{2(x+y+z)^2}=2$.
Equality holds when $x=y=z$. $\square$
-/

namespace Bariz.Turkey.MO2012.P4

/-- The two squares in Cauchy–Schwarz belonging to one cyclic term. -/
private lemma pair {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : ℝ) :
    2 * (2 * (x + z) * s - (y + z) * (2 * z + x)) ≤
      (1 + x * (2 * x - y) / (y * (2 * z + x))) * s ^ 2 := by
  field_simp
  linarith only [sq_nonneg (x * s - y * (2 * z + x)),
    mul_nonneg (mul_pos hy hz).le (sq_nonneg (s - (2 * z + x)))]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 ≤ x * (2 * x - y) / (y * (2 * z + x)) + y * (2 * y - z) / (z * (2 * x + y)) +
      z * (2 * z - x) / (x * (2 * y + z)) := by
  apply le_of_mul_le_mul_right _ (show 0 < (x + y + z) ^ 2 by positivity)
  linarith only [pair hx hy hz (x + y + z), pair hy hz hx (x + y + z),
    pair hz hx hy (x + y + z)]

end Bariz.Turkey.MO2012.P4
