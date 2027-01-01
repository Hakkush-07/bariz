module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1996, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433849p2451143)

## Restatement

In a parallelogram $ABCD$ with $\angle A<90^\circ$, the circle
with diameter $AC$ meets the lines $CB$ and $CD$ again at $E$
and $F$, respectively. Suppose the tangent at $A$ meets the
line $BD$ at $P$. Prove that $P,E,F$ are collinear.

## Solution

Use $\overrightarrow{AB},\overrightarrow{AD}$ as oblique axes at $A$.
Let the squared lengths of these vectors be $b,d$, respectively,
and their dot product $m$. Write $E=(1,e)$, $F=(f,1)$, $P=(s,t)$,
where $s+t=1$. The right angles at $E,F$ give $ed=-m$, $fb=-m$.
Tangency gives $s(b+m)+t(d+m)=0$ since $AP\perp AC$.

Now the determinant of $P-E,F-E$ is $ef-se-tf$. Multiplying it
by $bd$ gives $m^2+smb+tmd=0$, proving the assertion. $\square$
-/

namespace Bariz.Turkey.TST1996.P2

public theorem solution {b d m e f s t : ℝ} (hb : 0 < b) (hd : 0 < d)
    (he : e ≠ 1) (hf : f ≠ 1)
    (onE : (e - 1) * (m + e * d) = 0) (onF : (f - 1) * (m + f * b) = 0)
    (line : s + t = 1) (tan : s * (b + m) + t * (d + m) = 0) :
    (s - 1) * (1 - e) - (t - e) * (f - 1) = 0 := by
  have ed := (mul_eq_zero.mp onE).resolve_left (sub_ne_zero.mpr he)
  have fb := (mul_eq_zero.mp onF).resolve_left (sub_ne_zero.mpr hf)
  have det : e * f - s * e - t * f = 0 := by
    apply mul_left_cancel₀ (mul_pos hb hd).ne'
    linear_combination b * (f - s) * ed - (m + d * t) * fb + m * tan - m ^ 2 * line
  linear_combination det + line

end Bariz.Turkey.TST1996.P2
