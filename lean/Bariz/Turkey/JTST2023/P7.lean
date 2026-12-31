module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2023, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063105p27627655)

## Restatement

In a triangle $ABC$, points $D,E$ lie in the interiors of $AB,AC$,
respectively, with $DE\parallel BC$. The circles $(BDE)$ and $(CDE)$ meet
$(ABC)$ again at $K,L$, respectively. Suppose $BK$ and $CL$ intersect in
a unique point $T$. Prove that $TA$ is tangent to $(ABC)$.

## Solution

Take $A$ as origin, with $\overrightarrow{AB},\overrightarrow{AC}$ as basis.
Write $D=(r,0)$, $E=(0,r)$, and put $u=AB^2$, $v=AC^2$,
$w=\overrightarrow{AB}\cdot\overrightarrow{AC}$. Then
$N(x,y)=ux^2+2wxy+vy^2$ is the squared distance to $A$.
The equations of $(ABC),(BDE),(CDE)$ are respectively
$$
\begin{aligned}
N(x,y)&=ux+vy,\\
N(x,y)&=(1+r)ux+(u+rv)y-ru,\\
N(x,y)&=(v+ru)x+(1+r)vy-rv.
\end{aligned}
$$
Subtracting the first equation from the other two gives the radical axes
$BK$ and $CL$. Thus the coordinates $(x,y)$ of $T$ satisfy
$$
rux+(u-(1-r)v)y=ru,\qquad (v-(1-r)u)x+rvy=rv.
$$
Multiply the first by $v$, the second by $u$ and subtract. We obtain
$$
(1-r)(u-v)(ux+vy)=0.
$$
If $u=v$, both radical axes are $BC$, contrary to the assumption on $T$.
Thus $ux+vy=0$, which is the equation of the tangent at $A$. $\square$
-/

namespace Bariz.Turkey.JTST2023.P7

/-- Circles in the basis AB, AC. -/
@[expose] public def circle (u v w a b c x y : ℝ) : Prop :=
  u * x ^ 2 + 2 * w * x * y + v * y ^ 2 = a * x + b * y + c

/-- K=(k,l), L=(m,n), T=(x,y). The determinant records that
BK and CL define a unique intersection. -/
public structure Figure (u v w r k l m n x y : ℝ) : Prop where
  sides : 0 < u ∧ 0 < v
  ratio : 0 < r ∧ r < 1
  onK : circle u v w u v 0 k l ∧ circle u v w ((1 + r) * u) (u + r * v) (-r * u) k l
  onL : circle u v w u v 0 m n ∧ circle u v w (v + r * u) ((1 + r) * v) (-r * v) m n
  bk : ∃ t : ℝ, x = 1 + t * (k - 1) ∧ y = t * l
  cl : ∃ t : ℝ, x = t * m ∧ y = 1 + t * (n - 1)
  unique : (k - 1) * (n - 1) - l * m ≠ 0

/-- TA is a line and its direction is perpendicular to the radius at A. -/
public theorem solution {u v w r k l m n x y : ℝ} (f : Figure u v w r k l m n x y) :
    (x ≠ 0 ∨ y ≠ 0) ∧ u * x + v * y = 0 := by
  obtain ⟨ak, dk⟩ := f.onK
  obtain ⟨al, dl⟩ := f.onL
  unfold circle at ak dk al dl
  have bk : r * u * k + (u - (1 - r) * v) * l = r * u := by
    linear_combination ak - dk
  have cl : (v - (1 - r) * u) * m + r * v * n = r * v := by
    linear_combination al - dl
  have pos := mul_pos f.ratio.1 f.sides.1
  have diff : u ≠ v := by
    intro eq
    rw [← eq] at bk cl
    have k1 : k - 1 = -l := by
      apply mul_left_cancel₀ pos.ne'
      linear_combination bk
    have n1 : n - 1 = -m := by
      apply mul_left_cancel₀ pos.ne'
      linear_combination cl
    apply f.unique
    rw [k1, n1]
    ring
  have first : r * u * x + (u - (1 - r) * v) * y = r * u := by
    obtain ⟨t, hx, hy⟩ := f.bk
    rw [hx, hy]
    linear_combination t * bk
  have second : (v - (1 - r) * u) * x + r * v * y = r * v := by
    obtain ⟨t, hx, hy⟩ := f.cl
    rw [hx, hy]
    linear_combination t * cl
  constructor
  · by_cases hx : x = 0
    · refine Or.inr fun hy => pos.ne ?_
      simpa [hx, hy] using first
    · exact Or.inl hx
  apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr f.ratio.2).ne' (sub_ne_zero.mpr diff))
  linear_combination v * first - u * second

end Bariz.Turkey.JTST2023.P7
