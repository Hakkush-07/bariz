module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2003, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528532p3007197)

## Restatement

Let $A$ lie on a circle with center $O$ and let $B$ be the midpoint
of $OA$. Points $C,D$ lie on the circle on the same side of line $OA$,
with $\angle CBO=\angle DBA$. Prove that the reflection of the midpoint
of $CD$ in $B$ lies on the circle.

## Solution

Take $B=(0,0)$, $O=(-1,0)$, $A=(1,0)$. The angle condition allows us
to write $C=(-uc,us)$, $D=(vc,vs)$, where $u=BC$, $v=BD$ and
$c^2+s^2=1$. Since both points are on the circle,
$$
u^2-2uc=v^2+2vc=3.
$$
Subtracting and dividing by $u+v$ gives $u-v=2c$, whence $uv=3$.

The midpoint $M$ of $CD$ is $(-c^2,(u+v)s/2)$. Since
$(u+v)^2=4c^2+12$, we obtain
$$
AM^2=(1+c^2)^2+(c^2+3)(1-c^2)=4.
$$
Reflection in $B$ takes $A$ to $O$, proving the claim. $\square$
-/

namespace Bariz.Turkey.TST2003.P5

public theorem solution {u v c s : ℝ} (hu : 0 < u) (hv : 0 < v)
    (unit : c ^ 2 + s ^ 2 = 1)
    (oc : u ^ 2 - 2 * u * c = 3) (od : v ^ 2 + 2 * v * c = 3) :
    (1 - (v * c - u * c) / 2) ^ 2 + (-(u * s + v * s) / 2) ^ 2 = 4 := by
  have diff : u - v = 2 * c := by
    apply mul_left_cancel₀ (add_pos hu hv).ne'
    linear_combination oc - od
  have sum : (u + v) ^ 2 = 4 * c ^ 2 + 12 := by
    linear_combination 2 * oc + 2 * od - (u - v - 2 * c) * diff
  rw [show v * c - u * c = -2 * c ^ 2 by linear_combination -c * diff]
  linear_combination s ^ 2 / 4 * sum + (c ^ 2 + 3) * unit

end Bariz.Turkey.TST2003.P5
