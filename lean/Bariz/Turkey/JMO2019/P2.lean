module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2019, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974293p13695125)

## Restatement

Let $x,y,z$ be positive real numbers such that $x^5+y^5+z^5=xy+yz+zx$.
Prove that $x^2y+y^2z+z^2x\le3$.

## Solution

Put $S_k=x^k+y^k+z^k$. By rearrangement,
$$
S_2S_3\le3S_5=3(xy+yz+zx)\le3S_2.
$$
Indeed, the first inequality follows by summing
$(x^2-y^2)(x^3-y^3)\ge0$ cyclically, and the last one by summing
$(x-y)^2\ge0$. Thus $S_3\le3$.

Finally, by AM–GM, $3x^2y\le2x^3+y^3$. Adding this and the analogous
inequalities gives $x^2y+y^2z+z^2x\le S_3\le3$. $\square$
-/

namespace Bariz.Turkey.JMO2019.P2

private lemma rearrange {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x ^ 2 - y ^ 2) * (x ^ 3 - y ^ 3) := by
  rw [show (x ^ 2 - y ^ 2) * (x ^ 3 - y ^ 3) =
      (x - y) ^ 2 * (x + y) * (x ^ 2 + x * y + y ^ 2) by ring]
  positivity

private lemma am_gm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 * x ^ 2 * y ≤ 2 * x ^ 3 + y ^ 3 := by
  linarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ 2 * x + y by positivity)]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 5 + y ^ 5 + z ^ 5 = x * y + y * z + z * x) :
    x ^ 2 * y + y ^ 2 * z + z ^ 2 * x ≤ 3 := by
  have cube : x ^ 3 + y ^ 3 + z ^ 3 ≤ 3 := by
    apply le_of_mul_le_mul_left _ (show 0 < x ^ 2 + y ^ 2 + z ^ 2 by positivity)
    linarith [rearrange hx hy, rearrange hy hz, rearrange hz hx,
      sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  linarith [am_gm hx hy, am_gm hy hz, am_gm hz hx]

end Bariz.Turkey.JMO2019.P2
