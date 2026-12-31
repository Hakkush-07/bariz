module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2019, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810177p12054784)

## Restatement

Let $ABC$ be a triangle with $AB>AC$. Let $D$ be the foot of the altitude
from $A$ to $BC$, with $D\ne C$, and let the internal bisector of
$\angle ABC$ meet $AD$ at $K$. Let $M$ be the foot of the perpendicular
from $B$ to $CK$, and put $N=BM\cap AK$. Suppose the line through $N$
parallel to $DM$ meets $AC$ at a unique point $T$. Prove that $BM$
bisects $\angle TBC$.

## Solution

Take $B=(0,0)$, $C=(1,0)$, $A=(d,a)$ and $K=(d,k)$, with $a>0$.
We have $d>1/2$ since $AB>AC$. Put $b=AB$. By the angle bisector
theorem $k=ad/(b+d)$, so
$$
ad=k(b+d),\qquad ak=d(b-d).
$$
The slope of $BM$ is $s=(1-d)/k$, since $BM\perp CK$. Thus
$N=(d,ds)$ and $M=(m,ms)$, where $m=1/(1+s^2)$ by $\angle BMC=90^\circ$.
Now
$$
\frac{m-d}{ms}=k-ds.
$$
Consequently $T=(x,y)$ satisfies
$$
x-d=(k-ds)(y-ds),\qquad ax+(1-d)y=a,
$$
the equations of the parallel and $AC$. Substitution gives
$$
(ak-ads+1-d)y=a(1-d^2-d^2s^2).
$$
Using the two identities above and $ks=1-d$, the coefficient is
$(2d-1)(b-1)$ and the right side is $2d^2(b-1)s$. Since the intersection
is unique, $b\ne1$. Solving for $y$ and then $x$ gives
$$
T=\frac{d^2}{2d-1}(1-s^2,2s).
$$
The reflection of $C$ in $BM$ is $2M-C=m(1-s^2,2s)$, so it lies
on the ray $BT$. Since $M$ is the midpoint of the segment joining $C$
to its reflection, $BM$ is the internal angle bisector. $\square$
-/

namespace Bariz.Turkey.TST2019.P3

/-- A=(d,a), AB=b, K=(d,k), BM has slope s and M=(m,ms).
The determinant for the intersection defining T is nonzero. -/
public structure Figure (a b d k s m x y : ℝ) : Prop where
  positive : 0 < a ∧ 0 < b ∧ 0 < k
  length : b ^ 2 = d ^ 2 + a ^ 2
  longer : (1 - d) ^ 2 + a ^ 2 < b ^ 2
  bisector : k * (b + d) = a * d
  perp : k * s = 1 - d
  foot : m * (1 + s ^ 2) = 1
  parallel : (m - d) * (y - d * s) = m * s * (x - d)
  onAC : a * x + (1 - d) * y = a
  unique : a * (m - d) + (1 - d) * m * s ≠ 0

/-- The reflection of C in BM is a positive multiple of T. -/
public theorem solution {a b d k s m x y : ℝ} (f : Figure a b d k s m x y) :
    ∃ r : ℝ, 0 < r ∧ 2 * m - 1 = r * x ∧ 2 * m * s = r * y := by
  obtain ⟨ha, hb, _⟩ := f.positive
  have hd : 0 < 2 * d - 1 := by linarith [f.longer, f.length]
  have dp : 0 < d := by linarith
  have mp := pos_of_mul_pos_left (f.foot.symm ▸ zero_lt_one : 0 < m * (1 + s ^ 2))
    (by positivity : 0 ≤ 1 + s ^ 2)
  have ak : a * k = d * (b - d) := by
    apply mul_left_cancel₀ (add_pos hb dp).ne'
    linear_combination a * f.bisector - d * f.length
  have dm : m - d = m * s * (k - d * s) := by
    linear_combination d * f.foot - m * f.perp
  have det : a * (k - d * s) + (1 - d) = (2 * d - 1) * (b - 1) := by
    linear_combination ak + s * f.bisector - (b + d) * f.perp
  have nz : m * s * ((2 * d - 1) * (b - 1)) ≠ 0 := by
    rw [← det]
    convert f.unique using 1
    rw [dm]
    ring
  have inc : x = d ^ 2 * (1 + s ^ 2) + (k - d * s) * y := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
    linear_combination -f.parallel + (y - d * s) * dm - m * s * d * f.perp
  have rhs : a * (1 - d ^ 2 - d ^ 2 * s ^ 2) = 2 * d ^ 2 * (b - 1) * s := by
    linear_combination (1 + d) * s * ak + d * s ^ 2 * f.bisector -
      (a * (1 + d) + d * s * (b + d)) * f.perp
  have ty : (2 * d - 1) * y = 2 * d ^ 2 * s := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul (right_ne_zero_of_mul nz))
    linear_combination f.onAC - a * inc - y * det + rhs
  have tx : (2 * d - 1) * x = d ^ 2 * (1 - s ^ 2) := by
    linear_combination (2 * d - 1) * inc + (k - d * s) * ty + 2 * d ^ 2 * f.perp
  refine ⟨m * (2 * d - 1) / d ^ 2, by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination d ^ 2 * f.foot - m * tx
  · rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination -m * ty

end Bariz.Turkey.TST2019.P3
