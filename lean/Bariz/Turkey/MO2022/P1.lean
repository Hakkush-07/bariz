module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2022, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983567p26754343)

## Restatement

Let $M$ be the midpoint of $BC$ in a triangle $ABC$. The internal bisector
of $\angle BAC$ meets $BC$ at $K$ and $(ABC)$ again at $L$. If the circle
with diameter $BC$ is tangent to the external bisector of $\angle BAC$,
prove that it is also tangent to $(KLM)$, assuming $K\ne M$.

## Solution

The condition $K\ne M$ is implicit in the notation $(KLM)$. In fact the
argument works for the circle with diameter $KL$ even if $K=M$.

Choose $M=(0,0)$, $B=(-1,0)$ and $C=(1,0)$. Write $K=(k,0)$ and
$L=(0,y)$, since $L$ is the midpoint of the arc $BC$ opposite $A$.
Put $A=K+t(L-K)$ with $t<0$. By the power of $K$ with respect to
$(ABC)$,
$$
t\cdot KL^2=k^2-1.
$$
Now the external bisector is perpendicular to $KL$, so its distance
from $M$ is
$$
\frac{|A\cdot(L-K)|}{KL}=\frac{|-k^2+t\cdot KL^2|}{KL}=\frac1{KL}.
$$
This distance is $1$, hence $KL=1$. Since $MK\perp ML$, the circle
$(KLM)$ has diameter $KL$. Its center $(k/2,y/2)$ is at distance $1/2$
from $M$, and its radius is $1/2$. Thus the two circles are internally
tangent at $(k,y)$. $\square$
-/

namespace Bariz.Turkey.MO2022.P1

/-- Take M=(0,0), B=(−1,0), C=(1,0), K=(k,0).
The bisector is parametrized by (k+rx,ry), with r=1 at L and r=t at A. -/
@[expose] public def onABC (z k x y r : ℝ) : Prop :=
  (k + r * x) ^ 2 + (r * y) ^ 2 - z * r * y = 1

/-- The internal bisector is specified by BK/KC = AB/AC and the
external one by its normal (x,y). Its distance from M is one. -/
public structure Figure (z k x y t : ℝ) : Prop where
  inside : -1 < k ∧ k < 1
  order : t < 0
  onA : onABC z k x y t
  onL : onABC z k x y 1
  bisects : (1 + k) ^ 2 * ((k + t * x - 1) ^ 2 + (t * y) ^ 2) =
    (1 - k) ^ 2 * ((k + t * x + 1) ^ 2 + (t * y) ^ 2)
  tangent : ((k + t * x) * x + t * y * y) ^ 2 = x ^ 2 + y ^ 2

/-- The circle with diameter KL. -/
@[expose] public def diameter (k x y : ℝ) (P : ℝ × ℝ) : Prop :=
  (P.1 - k) * (P.1 - (k + x)) + P.2 * (P.2 - y) = 0

public theorem solution {z k x y t : ℝ} (f : Figure z k x y t) :
    diameter k x y (0, 0) ∧
      ∃! P : ℝ × ℝ, P.1 ^ 2 + P.2 ^ 2 = 1 ∧ diameter k x y P := by
  obtain ⟨hl, hr⟩ := f.inside
  have ht := f.order
  have ea := f.onA
  have el := f.onL
  unfold onABC at ea el
  have power : t * (x ^ 2 + y ^ 2) = k ^ 2 - 1 := by
    apply mul_left_cancel₀ (show t - 1 ≠ 0 by linarith)
    linear_combination ea - t * el
  have mid : k + x = 0 := by
    have nk : k ^ 2 - 1 < 0 := by nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]
    apply mul_left_cancel₀ (mul_ne_zero ht.ne nk.ne)
    linear_combination f.bisects / 4 - k * t * power
  have proj : (k + t * x) * x + t * y * y = -1 := by
    linear_combination power + k * mid
  have radius : k ^ 2 + y ^ 2 = 1 := by
    have tang := f.tangent
    rw [proj] at tang
    linear_combination (k - x) * mid - tang
  constructor
  · simp [diameter, mid]
  refine ⟨(k, y), ⟨radius, by simp [diameter]⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨onBC, onKL⟩
  dsimp [diameter] at onBC onKL
  rw [mid] at onKL
  have dist : (p - k) ^ 2 + (q - y) ^ 2 = 0 := by
    linear_combination 2 * onKL - onBC + radius
  exact Prod.ext (by dsimp; nlinarith [sq_nonneg (q - y)])
    (by dsimp; nlinarith [sq_nonneg (p - k)])

end Bariz.Turkey.MO2022.P1
