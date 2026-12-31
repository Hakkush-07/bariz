module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2021, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2752334p24036830)

## Restatement

Let $X$ lie in the interior of side $BC$ of an equilateral triangle $ABC$.
Take $Y,Z$ on the rays $BA,CA$, respectively, so that $AX,BZ,CY$ are
parallel. Write $M=XY\cap AC$ and $N=XZ\cap AB$. Prove that $MN$ is
tangent to the incircle of $ABC$.

## Solution

The archived statement says “tangent to the incenter”. The intended
object is the incircle.

Take $A$ as origin and $\overrightarrow{AB},\overrightarrow{AC}$ as
basis, with side length $1$. Write $X=(b,a)$, where $a+b=1$ and
$a,b>0$. Since $CY,BZ$ are parallel to $AX$,
$$
Y=(-b/a,0),\qquad Z=(0,-a/b).
$$
Thus $M=(0,m)$ and $N=(n,0)$, where
$$
m=\frac{a}{1+a},\qquad n=\frac{b}{1+b}.
$$
It follows at once that $1-2m-2n+3mn=0$.

The incenter is $I=(1/3,1/3)$. The area of $IMN$ is
$\sqrt3\,|m+n-3mn|/12$ since the basis vectors make a $60^\circ$ angle.
But
$$
(m+n-3mn)^2-(m^2-mn+n^2)=3mn(1-2m-2n+3mn)=0.
$$
Hence $|m+n-3mn|=MN$ by the cosine rule, and the distance from $I$ to
$MN$ is $\sqrt3/6$, the inradius. $\square$
-/

namespace Bariz.Turkey.JMO2021.P4

/-- A is the origin, B=(1,0), C=(0,1), X=(b,a), Y=(−u,0), Z=(0,−v),
M=(0,m) and N=(n,0) in the basis AB, AC. -/
public structure Figure (a b u v m n : ℝ) : Prop where
  interior : 0 < a ∧ 0 < b ∧ a + b = 1
  parallelCY : a * u = b
  parallelBZ : b * v = a
  onXY : (b + u) * m = a * u
  onXZ : (a + v) * n = b * v

/-- The squared distance from the incenter to MN in these coordinates. -/
@[expose] public noncomputable def distanceSq (m n : ℝ) : ℝ :=
  (m + n - 3 * m * n) ^ 2 / (12 * (m ^ 2 - m * n + n ^ 2))

public theorem solution {a b u v m n : ℝ} (f : Figure a b u v m n) :
    0 < m ^ 2 - m * n + n ^ 2 ∧ distanceSq m n = 1 / 12 := by
  obtain ⟨ha, hb, sum⟩ := f.interior
  have hm : (1 + a) * m = a := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination a * f.onXY + (a - m) * f.parallelCY
  have hn : (1 + b) * n = b := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination b * f.onXZ + (b - n) * f.parallelBZ
  have rel : 1 - 2 * m - 2 * n + 3 * m * n = 0 := by
    apply mul_left_cancel₀ (show (1 + a) * (1 + b) ≠ 0 by positivity)
    linear_combination (1 + b) * (3 * n - 2) * hm + (a - 2) * hn - sum
  have nz : m ≠ 0 := by intro e; rw [e, mul_zero] at hm; exact ha.ne hm
  have pos : 0 < m ^ 2 - m * n + n ^ 2 := by
    nlinarith [sq_pos_of_ne_zero nz, sq_nonneg (m - 2 * n)]
  refine ⟨pos, ?_⟩
  unfold distanceSq
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination 36 * m * n * rel

end Bariz.Turkey.JMO2021.P4
