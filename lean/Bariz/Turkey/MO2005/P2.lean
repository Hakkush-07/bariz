module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2005, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h375198p2070768)

## Restatement

In a triangle $ABC$ with $AB<AC<BC$, the perpendicular bisectors
of $AC$ and $BC$ meet lines $BC$ and $AC$ at $K$ and $L$, respectively.
Let $O,O_1,O_2$ be the circumcenters of $ABC,CKL,OAB$, respectively.
Prove that $OCO_1O_2$ is a parallelogram.

## Solution

Place the origin at $C$. Write $A=au$, $B=bv$, where $u,v$ are
unit vectors, and set $h=u\cdot v$. We have $h>0$ since $\angle C$
is the smallest angle. The perpendicular bisectors give
$$
K=\frac{a}{2h}v,\qquad L=\frac{b}{2h}u.
$$
By projecting the circumcenters onto $u,v$, we obtain
$$
O\cdot u=\frac a2,\quad O\cdot v=\frac b2,\quad
O_1\cdot u=\frac{b}{4h},\quad O_1\cdot v=\frac{a}{4h}.
$$
Thus $2hO_1$ is the reflection of $O$ in the angle bisector at $C$.
In coordinates $u=(1,0)$, $v=(h,k)$ and $O=(x,y)$, this says
$2hO_1=(hx+ky,kx-hy)$. Hence
$$
|O|^2+2O\cdot O_1=\frac{2x(hx+ky)}h=\frac{ab}{2h}.
$$
Let $X=O+O_1$. Expanding gives
$$
XA^2-XO^2=|O|^2+2O\cdot O_1-2A\cdot O_1=0,
$$
since $2A\cdot O=|A|^2$. Similarly $XB=XO$, so $X=O_2$, proving
the claim. $\square$
-/

namespace Bariz.Turkey.MO2005.P2

/-- The point O + O₁ is equidistant from O, A and B. -/
public theorem solution {a b h k x y u v s t : ℝ}
    (hh : 0 < h) (hk : 0 < k) (unit : h ^ 2 + k ^ 2 = 1)
    (ck : 2 * h * s = a) (cl : 2 * h * t = b)
    (oa : 2 * x = a) (ob : 2 * (h * x + k * y) = b)
    (ok : 2 * (h * u + k * v) = s) (ol : 2 * u = t) :
    (x + u - a) ^ 2 + (y + v) ^ 2 = u ^ 2 + v ^ 2 ∧
    (x + u - b * h) ^ 2 + (y + v - b * k) ^ 2 = u ^ 2 + v ^ 2 := by
  have hu : 2 * h * u = h * x + k * y := by
    linear_combination h * ol + (cl - ob) / 2
  have hv : 2 * h * v = k * x - h * y := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination h * ok + (ck - oa) / 2 - h * hu - x * unit
  have dot : h * (x ^ 2 + y ^ 2 + 2 * (x * u + y * v)) = a * b / 2 := by
    linear_combination x * hu + y * hv + x * ob + b / 2 * oa
  constructor
  · apply mul_left_cancel₀ hh.ne'
    linear_combination dot - a * h * oa - a * hu - a / 2 * ob
  · apply mul_left_cancel₀ hh.ne'
    linear_combination dot - b * h * ob - b * h * ok - b / 2 * ck + b ^ 2 * h * unit

end Bariz.Turkey.MO2005.P2
