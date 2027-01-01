module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1993, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h416877p2348815)

## Restatement

On a semicircle of diameter $AB$ and center $O$, take $E,C$ so
that $OE\perp AB$ and $D=AC\cap OE$ is inside the semicircle.
Find all values of $\angle CAB$ for which $OBCD$ has an incircle.

## Solution

Set $O=(0,0)$, $A=(-1,0)$, $B=(1,0)$. Write $\theta=\angle CAB$,
$u=\cos\theta$, $v=\sin\theta$. We have $0<\theta<45^\circ$
since $D=(0,\tan\theta)$ lies inside the semicircle.

A circle of radius $r$ tangent to the coordinate axes inside
the quadrilateral has center $(r,r)$. The unit directions of
$AC$ and $BC$ are $(u,v)$ and $(-v,u)$, since $AC\perp BC$.
The inward distances to $CD$ and $BC$ must both equal $r$, giving
$$
v(1+r)-ur=r,\qquad u(1-r)-vr=r.
$$
These conditions suffice too, since the disk then lies in all four
inward half-planes and touches each supporting line.

The equations say $v=r(1+u-v)$ and $u=r(1+u+v)$. Eliminating $r$
and using $u^2+v^2=1$ gives $(2v-1)(1+u+v)=0$. Thus
$v=1/2$, so $\theta=30^\circ$. Conversely at this angle the positive
radius $r=u/(1+u+v)$ satisfies both equations. $\square$
-/

namespace Bariz.Turkey.TST1993.P5

open Real

@[expose] public def tangential (u v : ℝ) : Prop :=
  ∃ r x y : ℝ, 0 < r ∧ x = r ∧ y = r ∧
    v * (1 + x) - u * y = r ∧ u * (1 - x) - v * y = r

private lemma criterion {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (unit : v ^ 2 + u ^ 2 = 1) : tangential u v ↔ v = 1 / 2 := by
  have pos : 0 < 1 + u + v := by positivity
  constructor
  · rintro ⟨r, x, y, _, rfl, rfl, cd, bc⟩
    apply mul_right_cancel₀ pos.ne'
    linear_combination ((1 + u + v) * cd - (1 + u - v) * bc + unit) / 2
  · intro half
    let r := u / (1 + u + v)
    have bc : u * (1 - r) - v * r = r := by
      linear_combination -(div_mul_cancel₀ u pos.ne')
    refine ⟨r, r, r, by unfold r; positivity, rfl, rfl, ?_, bc⟩
    apply mul_left_cancel₀ pos.ne'
    linear_combination (1 + u - v) * bc + 2 * (1 + u + v) * half - unit

public theorem solution {θ : ℝ} (lo : 0 < θ) (hi : θ < π / 4) :
    tangential (cos θ) (sin θ) ↔ θ = π / 6 := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi lo (by linarith [pi_pos])
  rw [criterion hc hs (sin_sq_add_cos_sq θ), ← sin_pi_div_six]
  exact strictMonoOn_sin.injOn.eq_iff ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

end Bariz.Turkey.TST1993.P5
