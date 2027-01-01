module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Junior Mathematical Olympiad 2007, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517357p2910517)

## Restatement

Let $ABCD$ be a trapezoid with $AD\parallel BC$ and $AB=BC$. Let $E,F$
be the midpoints of $BC,AD$, respectively. If $BF$ bisects $\angle ABC$,
find $BD/EF$.

## Solution

Let $X$ be the midpoint of $AB$. Since $BX=BE$, reflection across
$BF$ takes $X$ to $E$, so $EF=XF$. Now $XF$ is a midline of triangle
$ABD$. Thus $BD/EF=2$. $\square$

## Formalization

Take $B$ as the origin, $A=(x,h)$ and $C=(s,0)$. Since $AB=BC$,
the internal bisector has direction $(x+s,h)$.
-/

namespace Bariz.Turkey.JMO2007.P1

public theorem solution {x h s d t u v : ℝ} (hh : 0 < h)
    (equal : x ^ 2 + h ^ 2 = s ^ 2)
    (bisX : x + d / 2 = t * (x + s)) (bisY : h = t * h)
    (diag : u ^ 2 = (x + d) ^ 2 + h ^ 2)
    (middle : v ^ 2 = (x + d / 2 - s / 2) ^ 2 + h ^ 2)
    (hu : 0 < u) (hv : 0 < v) : u / v = 2 := by
  have ht : t = 1 := mul_right_cancel₀ hh.ne' (by linarith)
  rw [ht] at bisX
  have hd : d = 2 * s := by linarith
  rw [hd] at diag middle
  rw [div_eq_iff hv.ne']
  apply (sq_eq_sq₀ hu.le (by positivity)).mp
  linear_combination diag - 4 * middle - 3 * equal

end Bariz.Turkey.JMO2007.P1
