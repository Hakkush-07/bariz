module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2019, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1809682p12049155)

## Restatement

Let $x,y,z$ be real numbers such that $y>2z>4x$ and
$$
2(x^3+y^3+z^3)+15(xy^2+yz^2+zx^2)>16(x^2y+y^2z+z^2x)+2xyz.
$$
Prove that $4x+y>4z$.

## Solution

Suppose otherwise. Put $b=z-2x$ and $c=y-4x$. Then $0<2b<c\le4b$.

Let $F$ be the left side of the given inequality minus the right side.
Substituting $z=2x+b$ and $y=4x+c$ gives
$$
F=-49bx^2+7(8b^2+c^2-10bc)x+2b^3+2c^3+15b^2c-16bc^2.
$$
Completing the square, we obtain
$$
-4bF=(14bx-8b^2-c^2+10bc)^2
+(c-2b)\big((4b-c)(c-3b)^2+b^2c\big).
$$
The right side is nonnegative, whereas $b,F>0$, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2019.P9

private def difference (x y z : ℝ) :=
  2 * (x ^ 3 + y ^ 3 + z ^ 3) + 15 * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) -
    (16 * (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) + 2 * x * y * z)

/-- Complete the square in x, holding z−2x and y−4x fixed. -/
private lemma identity (x b c : ℝ) :
    -(4 * b) * difference x (4 * x + c) (2 * x + b) =
      (14 * b * x - 8 * b ^ 2 - c ^ 2 + 10 * b * c) ^ 2 +
      (c - 2 * b) * ((4 * b - c) * (c - 3 * b) ^ 2 + b ^ 2 * c) := by
  unfold difference
  ring

public theorem solution {x y z : ℝ} (hy : y > 2 * z) (hz : 2 * z > 4 * x)
    (h : 2 * (x ^ 3 + y ^ 3 + z ^ 3) + 15 * (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) >
      16 * (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) + 2 * x * y * z) :
    4 * x + y > 4 * z := by
  by_contra! bad
  let b := z - 2 * x
  let c := y - 4 * x
  have hb : 0 < b := by unfold b; linarith
  have hc : 0 < c := by unfold c; linarith
  have lo : 0 < c - 2 * b := by unfold b c; linarith
  have up : 0 ≤ 4 * b - c := by unfold b c; linarith
  have pos : 0 < difference x (4 * x + c) (2 * x + b) := by
    rw [show 4 * x + c = y by unfold c; ring, show 2 * x + b = z by unfold b; ring]
    exact sub_pos.mpr h
  have neg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (show 0 < 4 * b by positivity)) pos
  rw [identity] at neg
  exact neg.not_ge (by positivity)

end Bariz.Turkey.TST2019.P9
