module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2007, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433617p2450201)

## Restatement

Let $\angle ABC=90^\circ$ and let the incircle of $ABC$ touch $BC$
at $D$. The incenters of $ABD$ and $ADC$ are $X$ and $Z$ respectively.
Put $K=XZ\cap AD$. The line $XZ$ cuts the circumcircle of $ABC$
at $U,V$, and $M$ is the midpoint of $UV$. The line $AD$ meets
the same circle again at $Y$. Prove that $CY=2MK$.

## Solution

The incircles of $ABD$ and $ADC$ touch $AD$ at distances
$$
\frac{AB+AD-BD}{2},\qquad\frac{AC+AD-CD}{2}
$$
from $A$. Since $AB-BD=AC-CD$ by equal tangents in $ABC$, the two
points of contact coincide. Thus $K$ is the common point of contact
and $XZ\perp AD$.

The circumcenter $O$ is the midpoint of $AC$. If $L$ is the midpoint
of $AY$, then $OL\parallel CY$ and $OL=CY/2$. Since $AC$ is a
diameter, $CY\perp AD$. Also $OM\perp UV$, so the projections of
$O,L$ onto $XZ$ are $M,K$. Hence $MK=OL=CY/2$. $\square$

## Formalization

Take $A=(0,0)$, $D=(d,0)$, $C=(p,q)$, $X=(x,u)$ and $Z=(z,v)$.
The circle with diameter $AC$ has equation $s^2+t^2=ps+qt$.
-/

namespace Bariz.Turkey.MO2007.P5

public theorem solution {ab ac bd cd d x z u v k p q y r s : ℝ}
    (contact : ab - bd = ac - cd)
    (first : 2 * x = ab + d - bd) (second : 2 * z = ac + d - cd)
    (diff : u ≠ v) (xz : (k - x) * (v - u) = -u * (z - x))
    (hit : y ^ 2 = p * y) (ne : y ≠ 0)
    (upper : k ^ 2 + r ^ 2 = p * k + q * r)
    (lower : k ^ 2 + s ^ 2 = p * k + q * s) (chord : r ≠ s) :
    k = x ∧ (p - y) ^ 2 + q ^ 2 = 4 * ((r + s) / 2) ^ 2 := by
  have same : z = x := by linarith
  subst z
  have h : k = x := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr diff.symm)
    linear_combination xz
  have py : y = p := by
    apply mul_right_cancel₀ ne
    linear_combination hit
  have mid : r + s = q := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr chord)
    linear_combination upper - lower
  exact ⟨h, by rw [py, mid]; ring⟩

end Bariz.Turkey.MO2007.P5
