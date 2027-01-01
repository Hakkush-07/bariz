module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1989, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553579p3216018)

## Restatement

Let $AB=AC$ in triangle $ABC$. A circle inside the angle $BAC$ is
externally tangent to the circumcircle of $ABC$ and touches the rays
$AB,AC$ at $P,Q$, respectively. Prove that the midpoint $I$ of $PQ$
is the center of the excircle tangent to the side $BC$.

## Solution

Scale the equal legs to length $1$ and take $A=(0,0)$, $B=(h,b)$,
$C=(h,-b)$ with $h,b>0$. The circumcenter $O=(o,0)$ satisfies
$2ho=h^2+b^2=1$. By symmetry the other center is $T=(t,0)$, and
its distance to each leg is $r=bt$. External tangency gives
$t-o=o+r$, so $ht(1-b)=1$.

The projections of $T$ onto the rays are $P=htB$ and $Q=htC$.
Hence $I=(x,0)$ with $x=h^2t$. In particular
$$
x-h=bx>0.
$$
Thus $I$ lies beyond $BC$, and its distance $x-h$ to $BC$ equals
its distance $bx$ to each of the lines $AB,AC$. This characterizes
the $A$-excenter. $\square$

## Formalization

The tangencies to the rays are given by the signed distances from
$T=(t,u)$ to the lines, and $p,q$ are the projections along the unit
legs. External tangency specifies the intended circle. Internal tangency
would instead give $x=h/(1+b)$, the incenter's abscissa.
-/

namespace Bariz.Turkey.TST1989.P6

@[expose] public def Excenter (h b x y : ℝ) : Prop :=
  y = 0 ∧ h < x ∧ x - h = b * x - h * y ∧ x - h = b * x + h * y

public theorem solution {h b o t u r p q : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : 0 < r)
    (unit : h ^ 2 + b ^ 2 = 1) (circ : (h - o) ^ 2 + b ^ 2 = o ^ 2)
    (upper : b * t - h * u = r) (lower : b * t + h * u = r)
    (touch : (t - o) ^ 2 + u ^ 2 = (o + r) ^ 2)
    (projP : p = h * t + b * u) (projQ : q = h * t - b * u) :
    Excenter h b ((p * h + q * h) / 2) ((p * b - q * b) / 2) := by
  have center : 2 * h * o = 1 := by linear_combination unit - circ
  have hu : u = 0 := by
    apply mul_left_cancel₀ hh.ne'
    linear_combination (lower - upper) / 2
  subst u
  have radius : b * t = r := by simpa using upper
  have ht : 0 < t := pos_of_mul_pos_right (radius.symm ▸ hr : 0 < b * t) hb.le
  have axis : t = 2 * o + r := by
    apply mul_left_cancel₀ (add_pos ht hr).ne'
    linear_combination touch
  have distance : h ^ 2 * t - h = b * (h ^ 2 * t) := by
    linear_combination h ^ 2 * (axis - radius) + h * center
  have hx : (p * h + q * h) / 2 = h ^ 2 * t := by rw [projP, projQ]; ring
  have hy : (p * b - q * b) / 2 = 0 := by rw [projP, projQ]; ring
  rw [hx, hy]
  have beyond : h < h ^ 2 * t := sub_pos.mp (by rw [distance]; positivity)
  exact ⟨rfl, beyond, by simpa using distance, by simpa using distance⟩

end Bariz.Turkey.TST1989.P6
