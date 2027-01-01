module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 1996, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517008p2908446)

## Restatement

Let $P$ be an interior point of equilateral triangle $ABC$ with
$\angle APB=150^\circ$, $AP=2\sqrt3$ and $BP=2$. Find $PC$.

## Solution

Put $A=(0,0)$, $B=(w,0)$ and $P=(u,v)$ with $v>0$.
The dot product and the magnitude of the cross product of
$\overrightarrow{PA},\overrightarrow{PB}$ are $-6$ and $2\sqrt3$,
respectively. Thus $12-wu=-6$ and $wv=2\sqrt3$. The cosine rule
gives $w^2=12+4+12=28$. Since $C=(w/2,\sqrt3\,w/2)$,
$$
PC^2=12+w^2-wu-\sqrt3\,wv=16.
$$
It follows that $PC=4$. $\square$
-/

namespace Bariz.Turkey.JMO1996.P3

open Real

public theorem solution {w u v : ℝ} (ap : u ^ 2 + v ^ 2 = 12)
    (bp : (w - u) ^ 2 + v ^ 2 = 4) (dot : -u * (w - u) + v ^ 2 = -6)
    (cross : w * v = 2 * √3) :
    √((w / 2 - u) ^ 2 + (√3 * w / 2 - v) ^ 2) = 4 := by
  have width : w ^ 2 = 28 := by linear_combination ap + bp - 2 * dot
  have pc : (w / 2 - u) ^ 2 + (√3 * w / 2 - v) ^ 2 = 4 ^ 2 := by
    linear_combination dot + width - √3 * cross +
      (w ^ 2 / 4 - 2) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [pc, sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

end Bariz.Turkey.JMO1996.P3
