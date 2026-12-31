module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3041985p27390208)

## Restatement

Let $ABCD$ be a trapezoid with $AB\parallel CD$ and let $T$ be an interior
point with $\angle ATD=\angle CTB$. The lines $AT,BT$ meet $(ACD),(BCD)$
again at $K,L$, respectively. Prove that $KL\parallel AB$.

## Solution

Take $T$ as origin and put $A=(a,1)$, $B=(b,1)$, $C=(c,-h)$,
$D=(d,-h)$, where $a<b$, $d<c$ and $h>0$. Write $K=kA$ and $L=lB$.

Every circle through $C,D$ has equation
$$
(x-c)(x-d)+(y+h)(y-g)=0
$$
for some $g$. For $(ACD)$, substitution of $(x,y)=(ar,r)$ gives a
quadratic in $r$ with roots $1,k$. Thus
$$
(1+h)(g-1)=(a-c)(a-d),\qquad k(a^2+1)=cd-hg.
$$
Eliminating $g$ yields
$$
(1+h)(k+h)=\frac{(c+ha)(d+ha)}{1+a^2}.
$$
The same expression with $a$ replaced by $b$ gives $(1+h)(l+h)$.

Since $T$ is interior, $-ha-d$ and $c+hb$ are positive. Taking
cotangents in the angle equality, we obtain
$$
\frac{ad-h}{-ha-d}=\frac{bc-h}{c+hb}.
$$
Now the difference of our two expressions for $(1+h)(k+h)$ and
$(1+h)(l+h)$ has numerator
$$
(b-a)\big((ad-h)(c+hb)+(bc-h)(d+ha)\big)=0.
$$
Thus $k=l$. This common value cannot be zero, for then the circles would
share $C,D,T$ and hence coincide, with the interior point $T$ on the
circumcircle of $ABCD$. Therefore $KL\parallel AB$. $\square$
-/

namespace Bariz.Turkey.TST2023.P1

/-- The family of circles through C and D. -/
@[expose] public def circle (c d h g x y : ℝ) : Prop :=
  (x - c) * (x - d) + (y + h) * (y - g) = 0

/-- A=(a,1), B=(b,1), C=(c,−h), D=(d,−h). The angles are
specified by dot product divided by positive determinant. -/
public structure Figure (a b c d h k l g j : ℝ) : Prop where
  top : a < b
  height : 0 < h
  inside : d + h * a < 0 ∧ 0 < c + h * b
  angle : (a * d - h) / (-(d + h * a)) = (b * c - h) / (c + h * b)
  first : circle c d h g a 1 ∧ circle c d h g (a * k) k ∧ k ≠ 1
  second : circle c d h j b 1 ∧ circle c d h j (b * l) l ∧ l ≠ 1

variable {a b c d h k l g j : ℝ}

private lemma secant (e : circle c d h g a 1 ∧ circle c d h g (a * k) k ∧ k ≠ 1) :
    k * (a ^ 2 + 1) = c * d - h * g ∧
      (1 + h) * (k + h) * (a ^ 2 + 1) = (c + h * a) * (d + h * a) := by
  obtain ⟨onA, onK, neq⟩ := e
  unfold circle at onA onK
  have prod : k * (a ^ 2 + 1) = c * d - h * g := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm neq))
    linear_combination k * onA - onK
  exact ⟨prod, by linear_combination (1 + h) * prod + h * onA⟩

/-- The second intersections have the same height and are distinct. -/
public theorem solution (f : Figure a b c d h k l g j) : k = l ∧ a * k ≠ b * l := by
  obtain ⟨left, right⟩ := f.inside
  have pos := f.height
  have cot := (div_eq_div_iff (neg_pos.mpr left).ne' right.ne').mp f.angle
  obtain ⟨pk, ek⟩ := secant f.first
  obtain ⟨pl, el⟩ := secant f.second
  have same : k = l := by
    apply mul_left_cancel₀ (show (1 + h) * (a ^ 2 + 1) * (b ^ 2 + 1) ≠ 0 by positivity)
    linear_combination (b ^ 2 + 1) * ek - (a ^ 2 + 1) * el + (b - a) * cot
  refine ⟨same, ?_⟩
  rw [← same]
  intro eq
  suffices hk : k ≠ 0 from f.top.ne (mul_right_cancel₀ hk eq)
  intro hz
  rw [hz] at pk
  rw [← same, hz] at pl
  have circles : g = j := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination pk - pl
  have ea := f.first.1
  have eb := f.second.1
  unfold circle at ea eb
  rw [← circles] at eb
  have sums : a + b = c + d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr f.top.ne)
    linear_combination ea - eb
  have pw : c * d + h * a * b = h * (h + 1) := by
    linear_combination -(1 + h) * pk - h * ea + h * a * sums
  have absurd : (d + h * a) * (c + h * b) = h * ((h + 1) ^ 2 + (c - b) ^ 2) := by
    linear_combination (1 + h) * pw + h * (c - b) * sums
  have contra := mul_neg_of_neg_of_pos left right
  rw [absurd] at contra
  exact contra.not_ge (by positivity)

end Bariz.Turkey.TST2023.P1
