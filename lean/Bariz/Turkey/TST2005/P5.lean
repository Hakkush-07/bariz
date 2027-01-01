module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2005, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433652p2450316)

## Restatement

Let $ABC$ be a right triangle with $\angle A=90^\circ$ and
$\angle B<\angle C$. The tangent at $A$ to its circumcircle $\Gamma$
meets line $BC$ at $D$. Let $E$ be the reflection of $A$ in $BC$,
$X$ the projection of $A$ on line $BE$, and $Y$ the midpoint of $AX$.
Line $BY$ meets $\Gamma$ again at $Z$. Prove that $BD$ is tangent
to the circumcircle of $ADZ$.

## Solution

Take $B=(0,0)$, $C=(1,0)$ and $A=(x,y)$, with $y>0$. Then
$y^2=x(1-x)$ and $x>1/2$. The tangent at $A$ meets the horizontal
axis at $D=(x/(2x-1),0)$.

Since $E=(x,-y)$, projection gives $X=(2x-1)E$ and hence
$Y=(x^2,(1-x)y)$. Write $Z=(u,v)$. We have
$$
u^2+v^2=u,\qquad x^2v=(1-x)yu.
$$
Multiplying the second equation by $y/x$ gives $xyv=(1-x)^2u$.
It follows that
$$
x^2u=x^2u^2+(1-x)yuv=(2x-1)u^2+yuv.
$$
Canceling $u$ yields $(2x-1)u+yv=x^2$.

The circle with equation
$$
\big((2x-1)U-x\big)^2+(2x-1)^2V^2=yV
$$
is tangent to the horizontal axis at $D$. For a point on $\Gamma$
this equation reduces to $(2x-1)U+yV=x^2$. This holds for both
$A$ and $Z$, completing the proof. $\square$
-/

namespace Bariz.Turkey.TST2005.P5

@[expose] public def On (x y u v : ℝ) :=
  ((2 * x - 1) * u - x) ^ 2 + (2 * x - 1) ^ 2 * v ^ 2 = y * v

private lemma on_of_chord {x y u v : ℝ} (z : u ^ 2 + v ^ 2 = u)
    (chord : (2 * x - 1) * u + y * v = x ^ 2) : On x y u v := by
  unfold On
  linear_combination (2 * x - 1) ^ 2 * z - chord

public theorem solution {x y t u v d : ℝ} (hx : 1 / 2 < x)
    (a : x ^ 2 + y ^ 2 = x) (tangent : (2 * x - 1) * d = x)
    (foot : t * x = x ^ 2 - y ^ 2)
    (byLine : (1 + t) * x * v = (1 - t) * y * u)
    (z : u ^ 2 + v ^ 2 = u) (nz : u ≠ 0) :
    On x y x y ∧ On x y u v ∧ ∀ r, On x y r 0 ↔ r = d := by
  have xp : 0 < x := by linarith
  have et : t = 2 * x - 1 := by
    apply mul_right_cancel₀ xp.ne'
    linear_combination foot - a
  rw [et] at byLine
  have line : x ^ 2 * v = (1 - x) * y * u := by linear_combination byLine / 2
  have aux : x * y * v = (1 - x) ^ 2 * u := by
    apply mul_left_cancel₀ xp.ne'
    linear_combination y * line + (1 - x) * u * a
  refine ⟨on_of_chord a ?_, on_of_chord z ?_, ?_⟩
  · linear_combination a
  · apply mul_left_cancel₀ nz
    linear_combination x ^ 2 * z - v * line + u * aux
  · intro r
    simp only [On, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro e
      exact mul_left_cancel₀ (by linarith : 2 * x - 1 ≠ 0) (e.trans tangent.symm)
    · rintro rfl
      exact tangent

end Bariz.Turkey.TST2005.P5
