module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2019, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1802915p11979394)

## Restatement

Let $D$ be the midpoint of $BC$ in triangle $ABC$, and let $P$ be a point
on segment $AD$, distinct from $A$. The internal bisectors of $\angle ABP$
and $\angle ACP$ meet at $Q$. If $BQ\perp CQ$, prove that $Q$ lies on $AD$.

## Solution

Take the perpendicular lines $QB$ and $QC$ as the coordinate axes,
with $B=(b,0)$ and $C=(0,c)$. Write $A=(x,y)$ and $P=(u,v)$.
Reflecting $BA$ in the first axis gives the direction of $BP$, so
$$
(x-b)v+y(u-b)=0.
$$
Reflecting $CA$ in the second axis similarly gives
$$
x(v-c)+(y-c)u=0.
$$
Subtracting, we get $b(y+v)=c(x+u)$. In other words, the midpoint of
$AP$ lies on the line through $Q$ and $D=(b/2,c/2)$. Since this
midpoint lies on $AD$ and is different from $D$, we are done. $\square$
-/

namespace Bariz.Turkey.GTST2019.P5

/-- Q is the origin and P = t A + (1−t) D. The last two equations say
that reflection in the respective bisectors takes BA to BP and CA to CP. -/
public structure Figure (b c x y u v t : ℝ) : Prop where
  segment : 0 ≤ t
  onADx : u = t * x + (1 - t) * b / 2
  onADy : v = t * y + (1 - t) * c / 2
  first : (x - b) * v = -y * (u - b)
  second : -x * (v - c) = (y - c) * u

public theorem solution {b c x y u v t : ℝ} (f : Figure b c x y u v t) :
    x * (c / 2) = y * (b / 2) := by
  have mid : c * (x + u) = b * (y + v) := by
    linear_combination f.first + f.second
  apply mul_left_cancel₀ (show 2 * (1 + t) ≠ 0 by linarith [f.segment])
  linear_combination mid - c * f.onADx + b * f.onADy

end Bariz.Turkey.GTST2019.P5
