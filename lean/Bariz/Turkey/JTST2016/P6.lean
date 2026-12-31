module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2016, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246265p6393959)

## Restatement

Let $x,y,z$ be positive real numbers with $xyz\ge1$. Prove that
$$
(x^4+y)(y^4+z)(z^4+x)\ge(x+y^2)(y+z^2)(z+x^2).
$$

## Solution

Denote the left and right sides by $L$ and $R$, respectively. We have
$$
(x^4+y)(y+z^2)-y(z+x^2)^2=(x^2z-y)^2\ge0.
$$
Multiplying this inequality and its two cyclic versions gives
$LR\ge xyzR^2\ge R^2$. Since $R>0$, this yields $L\ge R$. $\square$
-/

namespace Bariz.Turkey.JTST2016.P6

private lemma pair (x y z : ℝ) :
    y * (z + x ^ 2) ^ 2 ≤ (x ^ 4 + y) * (y + z ^ 2) := by
  linarith only [sq_nonneg (x ^ 2 * z - y)]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1 ≤ x * y * z) :
    (x + y ^ 2) * (y + z ^ 2) * (z + x ^ 2) ≤
      (x ^ 4 + y) * (y ^ 4 + z) * (z ^ 4 + x) := by
  let R := (x + y ^ 2) * (y + z ^ 2) * (z + x ^ 2)
  have hr : 0 < R := by unfold R; positivity
  apply le_of_mul_le_mul_right _ hr
  have prod := mul_le_mul
    (mul_le_mul (pair x y z) (pair y z x) (by positivity) (by positivity))
    (pair z x y) (by positivity) (by positivity)
  have hR := mul_le_mul_of_nonneg_right h (sq_nonneg R)
  unfold R at *
  linarith only [prod, hR]

end Bariz.Turkey.JTST2016.P6
