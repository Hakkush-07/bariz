module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 1997, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517010p2908448)

## Restatement

In triangle $ABC$, $AB=AC=26$ and $BC=20$. The altitudes from $A$
and $B$ meet the opposite sides at $D$ and $E$, respectively.
Find the radius of the circle through $D$ tangent to $AC$ at $E$.

## Solution

Take $E=(0,0)$, $C=(c,0)$, $A=(c-26,0)$ and $B=(0,b)$ with $b>0$.
Then $c^2+b^2=400$ and $(c-26)^2+b^2=676$, so $c=100/13$ and
$b=240/13$. By symmetry $D$ is the midpoint of $BC$. If the center
of the circle is $(0,y)$, then
$$
(c/2)^2+(b/2-y)^2=y^2,\qquad by=100.
$$
The radius is therefore $y=65/12$. $\square$
-/

namespace Bariz.Turkey.JMO1997.P2

public theorem solution {b c y : ℝ} (hb : 0 < b) (bc : c ^ 2 + b ^ 2 = 20 ^ 2)
    (ab : (c - 26) ^ 2 + b ^ 2 = 26 ^ 2)
    (circle : (c / 2) ^ 2 + (b / 2 - y) ^ 2 = y ^ 2) :
    |y| = 65 / 12 := by
  have ec : c = 100 / 13 := by linarith
  have eb : b = 240 / 13 := by
    rw [ec] at bc
    nlinarith
  have eq : b * y = 100 := by linarith
  rw [eb] at eq
  rw [show y = 65 / 12 by linarith, abs_of_pos (by norm_num)]

end Bariz.Turkey.JMO1997.P2
