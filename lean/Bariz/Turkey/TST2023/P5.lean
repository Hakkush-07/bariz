module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3041970p27390070)

## Restatement

Let $ABC$ be a scalene triangle with circumcenter $O$, incenter $I$ and
orthocenter $H$. The circle through $O$ tangent to $IH$ at $I$ and the
circle through $H$ tangent to $IO$ at $I$ meet again at $M$. Prove that
$M$ lies on the circumcircle of $ABC$.

## Solution

Put $U=\overrightarrow{IO}$ and $V=\overrightarrow{IH}$. Write
$\overrightarrow{IM}=uU+vV$ and set $s=IO^2$, $t=IH^2$, $d=U\cdot V$.
In these coordinates the first circle has equation $|xU+yV|^2=sx$,
since it is tangent to the $y$-axis at the origin and contains $(1,0)$.
Similarly, the second has equation $|xU+yV|^2=ty$. Hence
$$
us=vt=IM^2=u^2s+2uvd+v^2t.
$$
Replacing $vt$ by $us$ in the last term and canceling $u$ yields
$s(1-u-v)=2vd$. Thus
$$
OM^2=s-us-2vd=vs,\qquad v|U+V|^2=v(s+t+2d)=s.
$$
It remains to show that $s^2=R^2|U+V|^2$, where $R$ is the circumradius.

Scale the triangle so that its side lengths satisfy $a+b+c=1$. Taking $O$
as origin gives $I=aA+bB+cC$ by the area ratios of the three triangles
with vertex $I$, and $H=A+B+C$ since $B+C$ is perpendicular to $BC$.
As $2B\cdot C=2R^2-a^2$, and similarly for the other pairs, we have
$$
|xA+yB+zC|^2=R^2(x+y+z)^2-a^2yz-b^2zx-c^2xy.
$$
Applying this to $I$ and $H-2I$ gives
$$
s=R^2-abc,\qquad |U+V|^2=R^2-2abc+(1-2a)(1-2b)(1-2c).
$$
But $R^2(1-2a)(1-2b)(1-2c)=a^2b^2c^2$ by Heron's formula and
$4R[ABC]=abc$. Consequently $s^2=R^2|U+V|^2$ and $OM^2=R^2$. $\square$
-/

namespace Bariz.Turkey.TST2023.P5

/-- Squared norm of xA + yB + zC about O, with r the squared circumradius. -/
@[expose] public noncomputable def sq (a b c r x y z : ℝ) : ℝ :=
  r * (x + y + z) ^ 2 - a ^ 2 * y * z - b ^ 2 * z * x - c ^ 2 * x * y

/-- The Gram form of the basis IO, IH. -/
@[expose] public noncomputable def normSq (s t d x y : ℝ) : ℝ :=
  s * x ^ 2 + t * y ^ 2 + 2 * d * x * y

/-- Use side lengths of sum one. The last three metric entries give
the squared norms of IO, IH and their sum, hence specify the Gram form. -/
public structure Triangle (a b c r s t d : ℝ) : Prop where
  scale : a + b + c = 1
  radius : r * (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c) = (a * b * c) ^ 2
  io : s = sq a b c r a b c
  ih : t = sq a b c r (1 - a) (1 - b) (1 - c)
  sum : s + t + 2 * d = sq a b c r (1 - 2 * a) (1 - 2 * b) (1 - 2 * c)

variable {a b c r s t d u v : ℝ} (f : Triangle a b c r s t d)

private lemma centers (h : Triangle a b c r s t d) :
    s ^ 2 = r * (s + t + 2 * d) := by
  have hc : c = 1 - a - b := by linarith [h.scale]
  have hs : s = r - a * b * c := by
    rw [h.io, hc]
    unfold sq
    ring
  have hz : s + t + 2 * d =
      r - 2 * a * b * c + (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c) := by
    rw [h.sum, hc]
    unfold sq
    ring
  rw [hz, hs]
  linear_combination -h.radius

include f in
/-- M=(u,v) belongs to both tangent circles and is distinct from I.
The squared distance to O=(1,0) is the squared circumradius. -/
public theorem solution (ho : normSq s t d u v = u * s)
    (hh : normSq s t d u v = v * t) (hm : 0 < normSq s t d u v) :
    normSq s t d (u - 1) v = r := by
  rw [ho] at hm
  have hu : u ≠ 0 := left_ne_zero_of_mul hm.ne'
  have hs : s ≠ 0 := right_ne_zero_of_mul hm.ne'
  unfold normSq at ho hh
  have id : s * (1 - u - v) = 2 * v * d := by
    apply mul_left_cancel₀ hu
    linear_combination v * (ho - hh) - ho
  have om : normSq s t d (u - 1) v = v * s := by
    unfold normSq
    linear_combination ho + id
  have ratio : v * (s + t + 2 * d) = s := by
    linear_combination ho - hh - id
  rw [om]
  apply mul_left_cancel₀ hs
  linear_combination v * centers f + r * ratio

end Bariz.Turkey.TST2023.P5
