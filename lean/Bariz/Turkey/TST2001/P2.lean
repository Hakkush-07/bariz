module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2001, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528187p3003615)

## Restatement

Let $AB$ be a diameter of a unit circle with center $O$. A second
circle is tangent to line $AB$ at $T$ with $OT>1$ and meets the
unit circle at two distinct points $C,D$. The circle through
$O,C,D$ meets line $AB$ again at $P$. Show that
$$
PA\cdot PB=\frac{PT^2}{OT^2}.
$$

## Solution

Take $O=(0,0)$ and $T=(t,0)$, where $t>1$, and let $(t,r)$
be the center of the tangent circle. Subtracting its equation
from $x^2+y^2=1$ gives the common chord
$2tx+2ry=t^2+1$. The circle through $O,C,D$ therefore has equation
$$
x^2+y^2=\frac{2tx+2ry}{t^2+1}.
$$
Thus $P=(p,0)$ where $p=2t/(t^2+1)<1$. Substitution gives
$(1-p)(1+p)=(t-p)^2/t^2$ as claimed. $\square$

## Formalization

Write $x^2+y^2=px+qy$ for the circle through $O,C,D$.
We recover $p$ by eliminating $q$ in the two point equations.
-/

namespace Bariz.Turkey.TST2001.P2

public theorem solution {t r x y u v p q : ℝ} (ht : 1 < t)
    (distinct : x ≠ u ∨ y ≠ v) (c : x ^ 2 + y ^ 2 = 1) (d : u ^ 2 + v ^ 2 = 1)
    (tc : (x - t) ^ 2 + (y - r) ^ 2 = r ^ 2)
    (td : (u - t) ^ 2 + (v - r) ^ 2 = r ^ 2)
    (pc : p * x + q * y = 1) (pd : p * u + q * v = 1) :
    |1 - p| * |1 + p| = (t - p) ^ 2 / t ^ 2 := by
  have lc : 2 * t * x + 2 * r * y = t ^ 2 + 1 := by linear_combination c - tc
  have ld : 2 * t * u + 2 * r * v = t ^ 2 + 1 := by linear_combination d - td
  have det : x * v - u * y ≠ 0 := by
    intro z
    have ex : x = u := by linear_combination u * pc - x * pd + q * z
    have ey : y = v := by linear_combination v * pc - y * pd - p * z
    exact distinct.elim (· ex) (· ey)
  have ep : p * (t ^ 2 + 1) = 2 * t := by
    apply mul_left_cancel₀ det
    linear_combination (t ^ 2 + 1) * (v * pc - y * pd) - v * lc + y * ld
  have pos : 0 < t := by linarith
  have hp : 0 < p := pos_of_mul_pos_left
    (show 0 < p * (t ^ 2 + 1) by rw [ep]; positivity) (by positivity)
  have lt : p < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ t ^ 2 + 1)
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne')]
  rw [abs_of_pos (sub_pos.mpr lt), abs_of_pos (by positivity)]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination -p * ep

end Bariz.Turkey.TST2001.P2
