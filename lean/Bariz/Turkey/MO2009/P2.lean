module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2009, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364543p2003329)

## Restatement

Let $\Gamma$ be the circumcircle of triangle $ABC$. Points $D,E$
lie in the interiors of $AB,AC$ respectively. The internal bisector
of $\angle BAC$ meets $\Gamma$ again at $A'$. Lines $A'D,A'E$ meet
$\Gamma$ again at $P,Q$ respectively. Line $AA'$ meets the circumcircles
of $APD,AQE$ again at $R,S$ respectively. Prove that $DS,ER$ and
the tangent to $\Gamma$ at $A$ are concurrent or all parallel.

## Solution

Let $L=AA'\cap BC$. We claim that $DR\parallel BC$. Indeed,
using directed angles modulo $180^\circ$,
$$
\angle ARD=\angle APD=\angle APA'=\angle ACA'.
$$
Since $\angle ACA'=\angle ACB+\angle BCA'$ and
$\angle BCA'=\angle BAA'$, the last angle equals $\angle ALB$.
Hence $RD\parallel LB$, and similarly $SE\parallel LC$.

Take unit vectors along $AB,AC$ as basis with $A$ at the origin.
Put $c=AB,b=AC,d=AD,e=AE$. Then $L=(bc/(b+c),bc/(b+c))$, so
$$
R=(r,r),\quad S=(s,s),\qquad r=\frac{bd}{b+c},\quad s=\frac{ce}{b+c}.
$$
The circumcircle has equation $x^2+2xy\cos A+y^2=cx+by$, so
its tangent at $A$ has direction $(b,-c)$. Substituting $(bt,-ct)$
in the equations of $DS$ and $ER$ gives the same equation
$(b+c)(e-d)t=de$. If $d\ne e$ this gives a common point.
For $d=e$, both lines are parallel to the tangent. $\square$
-/

namespace Bariz.Turkey.MO2009.P2

/-- In unit oblique coordinates, A'=(t,t), D=(d,0), R=(r,r).
Here h is the cosine of the angle at A, and v the second coefficient
of the circle through A,D,P. -/
@[expose] public def Side (b c h t d r : ℝ) : Prop :=
  ∃ l v x y : ℝ, l ≠ 0 ∧ l ≠ 1 ∧
    x = t + l * (d - t) ∧ y = t - l * t ∧
    x ^ 2 + 2 * h * x * y + y ^ 2 = c * x + b * y ∧
    x ^ 2 + 2 * h * x * y + y ^ 2 = d * x + v * y ∧
    2 * (1 + h) * r = d + v

private lemma parallel {b c h t d r : ℝ} (arc : 2 * (1 + h) * t = b + c)
    (side : Side b c h t d r) : (b + c) * r = b * d := by
  obtain ⟨l, v, x, y, hl, hl', rfl, rfl, big, small, root⟩ := side
  have secant : (1 - l) * (d ^ 2 - (b + c) * d + (b + c) * t) = d ^ 2 - c * d := by
    apply mul_left_cancel₀ hl
    linear_combination -big + (1 - l) * (t + l * (d - t)) * arc
  have power : t * (d + v) = b * d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hl'))
    linear_combination big - small + secant
  linear_combination t * root - r * arc + power

/-- The two determinants test whether (bt,−ct) lies on DS and ER.
For parallelism use the direction (b,−c) instead. -/
public theorem solution {b c h t d e r s : ℝ} (hb : 0 < b) (hc : 0 < c)
    (arc : 2 * (1 + h) * t = b + c) (rd : Side b c h t d r) (se : Side c b h t e s) :
    (∃ z : ℝ, (b * z - d) * s = -c * z * (s - d) ∧ b * z * (r - e) = (-c * z - e) * r) ∨
    (b * s = -c * (s - d) ∧ b * (r - e) = -c * r) := by
  have hr := parallel arc rd
  have hs := parallel (show 2 * (1 + h) * t = c + b by linarith) se
  by_cases same : e = d
  · right
    subst e
    constructor <;> linarith
  left
  let z := d * e / ((b + c) * (e - d))
  have hz : z * ((b + c) * (e - d)) = d * e :=
    div_mul_cancel₀ _ (mul_ne_zero (by positivity) (sub_ne_zero.mpr same))
  refine ⟨z, ?_, ?_⟩
  · apply mul_left_cancel₀ (show b + c ≠ 0 by positivity)
    linear_combination c * hz + ((b + c) * z - d) * hs
  · apply mul_left_cancel₀ (show b + c ≠ 0 by positivity)
    linear_combination -b * hz + ((b + c) * z + e) * hr

end Bariz.Turkey.MO2009.P2
