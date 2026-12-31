module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2023, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3038063p27346289)

## Restatement

Let $ABC$ be a scalene triangle. A variable line parallel to the tangent at
$A$ to $(ABC)$ meets the interiors of $AB,AC$ at $X,Y$, respectively.
Let $T=BY\cap CX$, and let $AT$ meet $(ABC)$ again at $Z$. Prove that
$(XYZ)$ passes through a fixed point.

## Solution

The fixed point is the second intersection of the $A$-symmedian with $(ABC)$.
Use $A$ as origin and $\overrightarrow{AB},\overrightarrow{AC}$ as basis.
Write $u=AB^2$, $v=AC^2$, $w=\overrightarrow{AB}\cdot\overrightarrow{AC}$.
Then $(ABC)$ has equation
$$
N(x,y)=ux^2+2wxy+vy^2=ux+vy.
$$
Its tangent at $A$ is $ux+vy=0$, so $X=(t/u,0)$, $Y=(0,t/v)$ for some
$0<t<\min(u,v)$. The equations of $BY,CX$ are $tx+vy=t$ and $ux+ty=t$.
Subtracting gives the equation of $AT$,
$$
(u-t)x=(v-t)y.
$$

Put $D=u(v-t)+v(u-t)$ and $E=4uv-t(u+v+2w)$. Note that
$E=2D+t\cdot BC^2>0$. Consider the circle
$$
E\big(N(x,y)-t(x+y)\big)=2D(ux+vy-t).
$$
It clearly contains $X,Y$. On $(ABC)$ its equation reduces to
$$
E\big((u-t)x+(v-t)y\big)=2D(ux+vy-t).
$$
On $AT$, multiplying the difference of the two sides by $x$ gives
$2t(v-t)(ux+vy-N(x,y))$, as one sees by substituting
$y=(u-t)x/(v-t)$. At $Z$ we have $x\ne0$, so the circle contains $Z$ as well.

On the other hand, for $(x,y)=(vk,uk)$ the reduced equation becomes
$EDk=2D(2uvk-t)$, so it holds for $k=2/(u+v+2w)$. This gives the fixed
point we were looking for, since $(vk,uk)$ also satisfies the equation of
$(ABC)$ and $y/x=AB^2/AC^2$. $\square$
-/

namespace Bariz.Turkey.GTST2023.P6

/-- Equations of circles in the basis AB, AC. -/
@[expose] public def circle (u v w p q r x y : ℝ) : Prop :=
  u * x ^ 2 + 2 * w * x * y + v * y ^ 2 = p * x + q * y + r

/-- T=(a,b) is the intersection of BY and CX. Z=(x,y) lies on AT and (ABC). -/
public structure Figure (u v w t a b x y : ℝ) : Prop where
  cuts : 0 < t ∧ t < u ∧ t < v
  byLine : t * a + v * b = t
  cxLine : u * a + t * b = t
  atLine : ∃ k : ℝ, x = k * a ∧ y = k * b
  onZ : circle u v w u v 0 x y
  second : x ≠ 0 ∨ y ≠ 0

variable {u v w t a b x y : ℝ}

private lemma chord (f : Figure u v w t a b x y) :
    (4 * u * v - t * (u + v + 2 * w)) * ((u - t) * x + (v - t) * y) =
      2 * (u * (v - t) + v * (u - t)) * (u * x + v * y - t) := by
  have ray : (u - t) * x = (v - t) * y := by
    obtain ⟨k, hx, hy⟩ := f.atLine
    rw [hx, hy]
    linear_combination k * (f.cxLine - f.byLine)
  have hx : x ≠ 0 := by
    intro h
    rw [h, mul_zero] at ray
    have hy := (mul_eq_zero.mp ray.symm).resolve_left (sub_pos.mpr f.cuts.2.2).ne'
    exact f.second.elim (· h) (· hy)
  rw [← ray]
  apply mul_left_cancel₀ hx
  have gamma := f.onZ
  unfold circle at gamma
  linear_combination
    2 * ((2 * u * v - t * (v + 2 * w)) * x + v * t * (1 - y)) * ray -
      2 * t * (v - t) * gamma

/-- K=(v k,u k) is fixed before the variable line is chosen. -/
public theorem solution (hab : 0 < u) (hac : 0 < v) (hbc : 0 < u + v - 2 * w)
    (hmed : 0 < u + v + 2 * w) :
    ∃ k : ℝ, 0 < k ∧ circle u v w u v 0 (v * k) (u * k) ∧
      ∀ t a b x y : ℝ, Figure u v w t a b x y →
        ∃ p q r : ℝ, circle u v w p q r (t / u) 0 ∧ circle u v w p q r 0 (t / v) ∧
          circle u v w p q r x y ∧ circle u v w p q r (v * k) (u * k) := by
  let k := 2 / (u + v + 2 * w)
  have hk : (u + v + 2 * w) * k = 2 := mul_div_cancel₀ _ hmed.ne'
  have onK : circle u v w u v 0 (v * k) (u * k) := by
    unfold circle
    linear_combination u * v * k * hk
  refine ⟨k, by unfold k; positivity, onK, ?_⟩
  intro t a b x y f
  let D := u * (v - t) + v * (u - t)
  let E := 4 * u * v - t * (u + v + 2 * w)
  obtain ⟨ht, hu, hv⟩ := f.cuts
  have hD : 0 < D := add_pos (mul_pos hab (sub_pos.mpr hv)) (mul_pos hac (sub_pos.mpr hu))
  have hE : 0 < E := by
    unfold E
    unfold D at hD
    linarith [mul_pos ht hbc]
  refine ⟨t + 2 * D * u / E, t + 2 * D * v / E, -(2 * D * t / E), ?_, ?_, ?_, ?_⟩
  · unfold circle
    field_simp
    ring
  · unfold circle
    field_simp
    ring
  · have gamma := f.onZ
    unfold circle at gamma ⊢
    have he : E * ((u - t) * x + (v - t) * y) = 2 * D * (u * x + v * y - t) := chord f
    field_simp
    linear_combination E * gamma + he
  · unfold circle at onK ⊢
    field_simp
    unfold E D
    linear_combination
      (4 * u * v - t * (u + v + 2 * w)) * onK -
        (u * (v - t) + v * (u - t)) * t * hk

end Bariz.Turkey.GTST2023.P6
