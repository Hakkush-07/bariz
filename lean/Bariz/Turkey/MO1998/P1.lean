module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1998, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421455p2380997)

## Restatement

In isosceles triangle $ABC$ with $AB=AC$, the point $D$ on $BC$
satisfies $BD:DC=2:1$. A point $P$ on the segment $AD$ satisfies
$\angle BAC=\angle BPD$. Prove that $\angle DPC=\angle BAC/2$.

## Solution

Choose $B=(-3,0)$, $C=(3,0)$, $D=(1,0)$, $A=(0,h)$, where $h>0$,
and write $P=(1-t,ht)$ with $t>0$. For an angle strictly between
$0$ and $\pi$, its cotangent is the dot product of its two vectors
divided by the magnitude of their determinant. Thus
$$
\frac{t(t-4)+h^2t^2}{4ht}=\cot\angle BPD
=\cot\angle BAC=\frac{h^2-9}{6h}.
$$
Hence $3t(1+h^2)=2h^2-6$. Now
$$
\cot\angle DPC=\frac{t(t+2)+h^2t^2}{2ht}
=\frac h3=\cot\frac{\angle BAC}{2},
$$
where the last equality uses the altitude from $A$. The claim follows
by injectivity of cotangent on $(0,\pi)$. $\square$
-/

namespace Bariz.Turkey.MO1998.P1

public theorem solution {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (angle : (t * (t - 4) + h ^ 2 * t ^ 2) / (4 * h * t) = (h ^ 2 - 9) / (6 * h)) :
    (t * (t + 2) + h ^ 2 * t ^ 2) / (2 * h * t) = h / 3 := by
  have param : 3 * t * (1 + h ^ 2) = 2 * h ^ 2 - 6 := by
    have eq := (div_eq_div_iff (by positivity) (by positivity)).mp angle
    apply mul_left_cancel₀ (by positivity : 2 * h * t ≠ 0)
    linear_combination eq
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination t * param

end Bariz.Turkey.MO1998.P1
