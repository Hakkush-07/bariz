module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2022, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983571p26754357)

## Restatement

Let $ABC$ be a triangle with $90^\circ>\angle A>\angle B>\angle C$,
circumcenter $O$ and orthocenter $H$. Put $T=OH\cap BC$, and let $X$
be the circumcenter of $AHO$. Prove that the reflection of $H$ across
$XT$ lies on $(ABC)$.

## Solution

Take $O=(0,0)$, $H=(h,0)$ and $A=(u,v)$. Write $r=u^2+v^2$ for the
squared circumradius. Put
$$
X=(h/2,f/2),\qquad T=((h-e)/2,0),
$$
so that $(e,f)$ is a direction vector of $TX$. Since $XA=XO$, we have
$fv=r-hu$. Also $H=A+B+C$ in these coordinates, since $B+C$ is
perpendicular to $BC$, and similarly for the other sides. Thus the
midpoint of $BC$ is $((h-u)/2,-v/2)$. As $BC\perp AH$, we get
$(u-e)(h-u)=v^2$. In particular,
$$
e(h-u)=hu-r=-fv.
$$
Squaring gives
$$
(h-u)^2(e^2-r)=(hu-r)^2-r(h-u)^2=v^2(r-h^2).
$$
Multiplying by $f^2$ and using the previous equality gives
$$
(h^2-r)e^2+(e^2-r)f^2=0.
$$

Let $P=(p,q)$ be the reflection. As $HP$ is perpendicular to $TX$ and
its midpoint lies on $TX$, we have
$$
e(p-h)+fq=0,\qquad f(p+e)=eq.
$$
Consequently $(e^2+f^2)(p-h)=-f^2(e+h)$. Finally $TP=TH$ implies
$$
OP^2=h^2+(h-e)(p-h)
=\frac{h^2e^2+e^2f^2}{e^2+f^2}=r,
$$
as desired. $\square$
-/

namespace Bariz.Turkey.MO2022.P5

/-- Write H=(h,0), A=(u,v) and C=H−A−B, with O at the origin.
BC passes through (H−A)/2 and is perpendicular to H−A. -/
public structure Figure (u v h r e f p q : ℝ) : Prop where
  radius : u ^ 2 + v ^ 2 = r
  offLine : v ≠ 0
  center : (2 * u - h) ^ 2 + (2 * v - f) ^ 2 = h ^ 2 + f ^ 2
  onBC : (u - e) * (h - u) + v * (-v) = 0
  line : e ≠ 0 ∨ f ≠ 0
  perpendicular : e * (p - h) + f * q = 0
  midpoint : f * (p + e) = e * q

variable {u v h r e f p q : ℝ} (g : Figure u v h r e f p q)
include g

private lemma direction : (h ^ 2 - r) * e ^ 2 + (e ^ 2 - r) * f ^ 2 = 0 ∧ f ≠ 0 := by
  have leg : h - u ≠ 0 := by
    intro hzero
    have eq := g.onBC
    rw [hzero, mul_zero] at eq
    nlinarith [sq_pos_of_ne_zero g.offLine]
  have ht : e * (h - u) = h * u - r := by
    linear_combination -g.onBC - g.radius
  have hx : e * (h - u) = -f * v := by
    linear_combination ht + g.radius - g.center / 4
  have scaled : (h - u) ^ 2 * (e ^ 2 - r) = v ^ 2 * (r - h ^ 2) := by
    linear_combination (e * (h - u) + h * u - r) * ht + (h ^ 2 - r) * g.radius
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 leg)
    linear_combination (h ^ 2 - r) * (e * (h - u) - f * v) * hx + f ^ 2 * scaled
  · intro hf
    rw [hf, neg_zero, zero_mul] at hx
    exact (g.line.resolve_right (not_not.mpr hf)) ((mul_eq_zero.mp hx).resolve_right leg)

public theorem solution : p ^ 2 + q ^ 2 = r := by
  obtain ⟨relation, hf⟩ := direction g
  have length : (p - h) * (p + e) + q ^ 2 = 0 := by
    apply mul_left_cancel₀ hf
    linear_combination q * g.perpendicular + (p - h) * g.midpoint
  have component : (e ^ 2 + f ^ 2) * (p - h) = -f ^ 2 * (e + h) := by
    linear_combination e * g.perpendicular + f * g.midpoint
  apply mul_left_cancel₀ (show e ^ 2 + f ^ 2 ≠ 0 by positivity)
  linear_combination (e ^ 2 + f ^ 2) * length + (h - e) * component + relation

end Bariz.Turkey.MO2022.P5
