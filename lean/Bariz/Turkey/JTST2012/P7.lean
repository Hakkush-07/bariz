module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2012, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481773p2698639)

## Restatement

Prove that for all real numbers $x,y$ with $x+y\ge0$,
$$
(x^2+y^2)^3\ge32(x^3+y^3)(xy-x-y).
$$

## Solution

Since $x^3+y^3=(x+y)(x^2-xy+y^2)\ge0$, we may assume that $xy\ge x+y$.
Apply AM–GM to
$$
4(x+y),\qquad 2(x^2-xy+y^2),\qquad 4(xy-x-y).
$$
Their product is the right side of the desired inequality and their sum is
$2(x^2+xy+y^2)\le3(x^2+y^2)$. This finishes the proof. $\square$
-/

namespace Bariz.Turkey.JTST2012.P7

private lemma amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have aux : 0 ≤ (a - b) ^ 2 * (a + b + 7 * c) +
      (b - c) ^ 2 * (b + c + 7 * a) + (c - a) ^ 2 * (c + a + 7 * b) := by positivity
  linarith only [aux]

public theorem solution {x y : ℝ} (h : 0 ≤ x + y) :
    32 * (x ^ 3 + y ^ 3) * (x * y - x - y) ≤ (x ^ 2 + y ^ 2) ^ 3 := by
  have hq : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
    linarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  rw [show x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) by ring]
  rcases le_total (x * y - x - y) 0 with neg | pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg).trans (by positivity)
  have a : 0 ≤ 4 * (x + y) := by positivity
  have b : 0 ≤ 2 * (x ^ 2 - x * y + y ^ 2) := by positivity
  have c : 0 ≤ 4 * (x * y - x - y) := by positivity
  have le : 4 * (x + y) + 2 * (x ^ 2 - x * y + y ^ 2) + 4 * (x * y - x - y) ≤
      3 * (x ^ 2 + y ^ 2) := by linarith only [sq_nonneg (x - y)]
  linarith only [(amgm a b c).trans (pow_le_pow_left₀ (by positivity) le 3)]

end Bariz.Turkey.JTST2012.P7
