module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2019, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1802910p11979379)

## Restatement

Let $\omega$ be the circumcircle of a triangle $ABC$ with $AB=AC$.
Choose $D$ on the minor arc $AC$ of $\omega$, distinct from $A,C$.
Let $E$ be the reflection of $B$ in $AD$ and let $BE$ meet $\omega$
again at $F$. The tangent to $\omega$ at $F$ meets $AC$ at $K$, and
$FD$ meets $AB$ at $L$. Prove that $K,L,E$ are collinear.

## Solution

Since $AB=AC$, the line $DA$ bisects the angle between the lines
$DB$ and $DC$. Thus the reflection of $B$ in $AD$ lies on $DC$.

If $F=A$ then $K=L=A$. Otherwise apply Pascal's theorem to $ACDFFB$,
taking the tangent at $F$ for the side $FF$. The intersections of
opposite sides are
$$
AC\cap FF=K,\qquad CD\cap FB=E,\qquad DF\cap BA=L,
$$
which proves the claim. $\square$

## Formalization

We prove this instance of Pascal by coordinates. Take $A=(0,0)$,
$B=(u,1)$ and $D=(u-h,0)$, so $E=(u,-1)$. The circle is
$$
X^2+Y^2=(u-h)X+(1+uh)Y,
$$
and substituting $X=u$ gives $F=(u,uh)$. Since $AB=AC$, the point
$C$ is also on the line $(u-h)X+(1+uh)Y=u^2+1$. Parametrize this
line starting at $B$ and write
$$
C=(u-t(1+uh),1+t(u-h)).
$$
Then $t(1+h^2)=2h$. Substituting $K=kC$ in the tangent equation
and $L=lB$ in the equation of $DF$ now gives the result.
-/

namespace Bariz.Turkey.GTST2019.P3

/-- B=(u,1), D=(u−h,0), F=(u,uh), C=(x,y), K=kC and L=lB. -/
public structure Figure (u h t x y k l : ℝ) : Prop where
  distinct : u ≠ h ∧ t ≠ 0
  chordX : x = u - t * (1 + u * h)
  chordY : y = 1 + t * (u - h)
  equal : x ^ 2 + y ^ 2 = u ^ 2 + 1
  tangent : (u + h) * (k * x) + (u * h - 1) * (k * y) = u ^ 2 * (1 + h ^ 2)
  onFD : l = u * (l * u - (u - h))

variable {u h t x y k l : ℝ}

private lemma parameter (f : Figure u h t x y k l) :
    t * (1 + h ^ 2) = 2 * h := by
  have e := f.equal
  rw [f.chordX, f.chordY] at e
  apply mul_left_cancel₀ (mul_ne_zero f.distinct.2 (by positivity : u ^ 2 + 1 ≠ 0))
  linear_combination e

private lemma coordinates (f : Figure u h t x y k l) :
    (2 * u ^ 2 - u * h - 1) * (k * x) + u * (u * h - 1) * (k * y) =
      2 * u ^ 2 * (u - h) := by
  have eq : (u + h) * x + (u * h - 1) * y = u ^ 2 - 2 * u * h - 1 := by
    rw [f.chordX, f.chordY]
    linear_combination -2 * u * parameter f
  have scale : (u ^ 2 - 2 * u * h - 1) * k = u ^ 2 * (1 + h ^ 2) := by
    linear_combination f.tangent - k * eq
  have abscissa : (1 + h ^ 2) * x = u - 2 * h - u * h ^ 2 := by
    rw [f.chordX]
    linear_combination -(1 + u * h) * parameter f
  linear_combination x * scale + u ^ 2 * abscissa + u * f.tangent

/-- The determinant of EK and EL is zero. -/
public theorem solution (f : Figure u h t x y k l) :
    (k * x - u) * (l + 1) = (k * y + 1) * (l * u - u) := by
  have ratio : (u ^ 2 - 1) * l = u * (u - h) := by linear_combination -f.onFD
  have ne : u ^ 2 - 1 ≠ 0 := by
    intro e
    rw [e, zero_mul] at ratio
    have zero := (mul_eq_zero.mp ratio.symm).resolve_right (sub_ne_zero.mpr f.distinct.1)
    rw [zero] at e
    norm_num at e
  apply mul_left_cancel₀ ne
  linear_combination coordinates f + (k * x - u - u * (k * y + 1)) * ratio

end Bariz.Turkey.GTST2019.P3
