module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2016, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1248639p6419840)

## Restatement

Prove that for all positive real numbers $x,y,z$,
$$
x^4y+y^4z+z^4x+xyz(x^3+y^3+z^3)\ge(x+y+z)(3xyz-1).
$$

## Solution

By AM–GM, $x^4y+y\ge2x^2y$. Summing cyclically and applying AM–GM again gives
$$
x^4y+y^4z+z^4x+x+y+z\ge2(x^2y+y^2z+z^2x)\ge6xyz.
$$
Also $x^3+2\ge3x$, so
$$
xyz(x^3+y^3+z^3+6)\ge3xyz(x+y+z).
$$
Combining these two inequalities proves the claim. $\square$
-/

namespace Bariz.Turkey.GTST2016.P1

private lemma amgm {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b * c = t ^ 3) : 3 * t ≤ a + b + c := by
  have aux : 0 ≤ (a - b) ^ 2 * (a + b + 7 * c) +
      (b - c) ^ 2 * (b + c + 7 * a) + (c - a) ^ 2 * (c + a + 7 * b) := by positivity
  have powers : (3 * t) ^ 3 ≤ (a + b + c) ^ 3 := by linarith only [aux, h]
  by_contra! lt
  exact powers.not_gt (pow_lt_pow_left₀ lt (by positivity) (by decide))

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x + y + z) * (3 * x * y * z - 1) ≤
      x ^ 4 * y + y ^ 4 * z + z ^ 4 * x + x * y * z * (x ^ 3 + y ^ 3 + z ^ 3) := by
  have pair (a b : ℝ) (hb : 0 < b) : 2 * (a ^ 2 * b) ≤ a ^ 4 * b + b := by
    linarith only [mul_nonneg hb.le (sq_nonneg (a ^ 2 - 1))]
  have cyclic : 3 * (x * y * z) ≤ x ^ 2 * y + y ^ 2 * z + z ^ 2 * x :=
    amgm (by positivity) (by positivity) (by positivity) (by ring)
  have cube (a : ℝ) (ha : 0 < a) : 3 * a ≤ a ^ 3 + 2 := by
    linarith only [mul_nonneg (show 0 ≤ a + 2 by positivity) (sq_nonneg (a - 1))]
  have h : 3 * (x + y + z) ≤ x ^ 3 + y ^ 3 + z ^ 3 + 6 := by
    linarith only [cube x hx, cube y hy, cube z hz]
  linarith only [cyclic, pair x y hy, pair y z hz, pair z x hx,
    mul_le_mul_of_nonneg_left h (show 0 ≤ x * y * z by positivity)]

end Bariz.Turkey.GTST2016.P1
