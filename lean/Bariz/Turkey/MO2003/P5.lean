module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2003, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h260681p1418148)

## Restatement

A circle tangent to the sides $AB$ and $BC$ of triangle $ABC$
is internally tangent to its circumcircle at $T$. If $I$ is the
incenter of $ABC$, prove that $\angle ATI=\angle CTI$.

## Solution

Take $B=(0,0)$, the center of the smaller circle $M=(1,0)$, and
$A=a(c,s)$, $C=b(c,-s)$, where $c^2+s^2=1$ and $c,s>0$.
Write $T=(x,y)$ and let $O=(p,q)$ be the circumcenter, of radius $R$.
The smaller radius is $s$, so for some $t>0$,
$$
p=1+t(1-x),\quad q=-ty,\quad R=(1+t)s.
$$
As $OB^2-OM^2=R^2-(R-s)^2$, we have $2p=c^2+2Rs$.
In particular $2t(x-c^2)=c^2$.

The circumcircle gives $a=2(pc+qs)$, $b=2(pc-qs)$. By the sine
rule $AC=4Rcs$, so projecting $I$ on $BA$ gives
$$
BI=\frac{a+b-AC}{2c}=2p-2Rs=c^2.
$$
Thus $I=(c^2,0)$.

Put $U=sx-cy$, $V=sx+cy$. These are the distances from $T$ to
$BA,BC$, so $TA:TC=U:V$ by the sine rule in the two triangles
with common side $BT$. Since $(x-1)^2+y^2=s^2$, we have
$$
UV=(x-c^2)^2,\qquad Va-Ub=4y\big(c^2+t(c^2-x)\big)=2c^2y.
$$
The determinant of $\overrightarrow{TI}$ and
$V\overrightarrow{TA}+U\overrightarrow{TC}$ is therefore
$$
c^2s(Va-Ub)-(a-b)UV-(U+V)c^2y
=2sy(x-c^2)\big(2t(x-c^2)-c^2\big)=0.
$$
Thus $TI$ passes through the point of $AC$ dividing it in the ratio
$TA:TC$. Since $I$ lies inside $\angle ATC$, this proves the claim.
$\square$
-/

namespace Bariz.Turkey.MO2003.P5

@[expose] public def Bisects (a b c s x y i : ℝ) :=
  let U := s * x - c * y
  let V := s * x + c * y
  (i - x) * (V * (a * s - y) + U * (-b * s - y)) =
    -y * (V * (a * c - x) + U * (b * c - x))

private lemma determinant {a b c s x y t : ℝ}
    (unit : c ^ 2 + s ^ 2 = 1) (small : (x - 1) ^ 2 + y ^ 2 = s ^ 2)
    (hit : 2 * t * (x - c ^ 2) = c ^ 2)
    (ab : a = 2 * ((1 + t * (1 - x)) * c - t * y * s))
    (cb : b = 2 * ((1 + t * (1 - x)) * c + t * y * s)) :
    Bisects a b c s x y (c ^ 2) := by
  let U := s * x - c * y
  let V := s * x + c * y
  have prod : U * V = (x - c ^ 2) ^ 2 := by
    unfold U V
    linear_combination (x ^ 2 - c ^ 2) * unit - c ^ 2 * small
  have diff : V * a - U * b = 2 * c ^ 2 * y := by
    unfold U V
    rw [ab, cb]
    linear_combination -2 * y * hit - 4 * t * x * y * unit
  dsimp [Bisects]
  have sides : a - b = -4 * t * y * s := by rw [ab, cb]; ring
  unfold U V at prod diff
  linear_combination c ^ 2 * s * diff - (a - b) * prod - (x - c ^ 2) ^ 2 * sides
    + 2 * s * y * (x - c ^ 2) * hit

public theorem solution {a b c s x y t i : ℝ} (hc : 0 < c)
    (unit : c ^ 2 + s ^ 2 = 1) (small : (x - 1) ^ 2 + y ^ 2 = s ^ 2)
    (big : (1 + t * (1 - x)) ^ 2 + (-t * y) ^ 2 = ((1 + t) * s) ^ 2)
    (ab : a = 2 * ((1 + t * (1 - x)) * c - t * y * s))
    (cb : b = 2 * ((1 + t * (1 - x)) * c + t * y * s))
    (inc : 2 * c * i = a + b - 4 * ((1 + t) * s) * c * s) :
    Bisects a b c s x y i := by
  have hit : 2 * t * (x - c ^ 2) = c ^ 2 := by
    linear_combination -big + t ^ 2 * small - (1 + 2 * t) * unit
  have ie : i = c ^ 2 := by
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hc).ne'
    linear_combination inc + ab + cb - 2 * c * hit - 4 * c * (1 + t) * unit
  rw [ie]
  exact determinant unit small hit ab cb

end Bariz.Turkey.MO2003.P5
