module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2003, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517344p2910498)

## Restatement

The diagonals of a cyclic quadrilateral $ABCD$ meet at $E$.
Given that $\angle ADB=22.5^\circ$, $BD=6$ and
$AD\cdot CE=DC\cdot AE$, find the area of $ABCD$.

## Solution

The converse of the angle bisector theorem gives
$\angle BDC=\angle ADB=22.5^\circ$. Put $\theta=22.5^\circ$ and
take $D=(0,0)$ and $B=(6,0)$. The circumcircle has equation
$x^2+y^2=6x+ky$ for some $k$. Substituting
$$
A=AD(\cos\theta,\sin\theta),\qquad
C=CD(\cos\theta,-\sin\theta)
$$
gives $AD+CD=12\cos\theta$. Consequently
$$
[ABCD]=3(AD+CD)\sin\theta=18\sin 45^\circ=9\sqrt2.
$$
$\square$

## Formalization

Write $a=AD$, $c=CD$, $A=a(u,v)$ and $C=c(w,-z)$. The given ratio
places $E=(cA+aC)/(a+c)$ on the positive horizontal axis. We derive the
symmetry of the directions before using the two circle equations.
-/

namespace Bariz.Turkey.JMO2003.P1

open Real

public theorem solution {a c u v w z k : ℝ} (ha : 0 < a) (hc : 0 < c)
    (angle : 2 * u * v = √2 / 2) (ad : u ^ 2 + v ^ 2 = 1) (cd : w ^ 2 + z ^ 2 = 1)
    (between : 0 < c * (a * u) + a * (c * w)) (ratio : c * (a * v) = a * (c * z))
    (onA : a ^ 2 = 6 * (a * u) + k * (a * v))
    (onC : c ^ 2 = 6 * (c * w) - k * (c * z)) :
    6 * (a * v + c * z) / 2 = 9 * √2 := by
  have vz : v = z := by
    apply mul_left_cancel₀ (mul_ne_zero ha.ne' hc.ne')
    linear_combination ratio
  subst z
  have uw : u = w := by
    have pos : 0 < a * c * (u + w) := by linarith
    apply mul_right_cancel₀ (right_ne_zero_of_mul pos.ne')
    linear_combination ad - cd
  subst w
  have ea : a = 6 * u + k * v := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination onA
  have ec : c = 6 * u - k * v := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination onC
  rw [ea, ec]
  linear_combination 18 * angle

end Bariz.Turkey.JMO2003.P1
