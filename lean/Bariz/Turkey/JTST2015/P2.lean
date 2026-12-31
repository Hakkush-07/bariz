module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2015, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261874p6553968)

## Restatement

Let $ABCD$ be a convex quadrilateral. A circle $\omega$ is tangent to
$AB$ and $BC$ at $A$ and $C$, respectively. It meets the interiors of
segments $AD$ and $CD$ again at $E$ and $F$, respectively. Let
$G=AF\cap CE$. Given that $\angle ACB=\angle GDC+\angle ACE$, prove
that $AD$ is tangent to the circumcircle of $AGB$.

## Solution

Apply Pascal's theorem to the hexagon $AAFCCE$ on $\omega$, with the
repeated vertices giving the tangents. Its three intersections of opposite
sides are $B,G,D$, so these points are collinear.

Since $AB=BC$, we have $\angle BAC=\angle ACB$. Also
$\angle GAD=\angle FAE=\angle FCE=\angle DCG$. Hence
$$
\begin{aligned}
\angle BAC+\angle GAD
&=\angle GDC+\angle GCA+\angle DCG\\
&=\angle BGC+\angle GCA\\
&=180^\circ-\angle CAG-\angle AGB\\
&=\angle BAC+\angle GBA.
\end{aligned}
$$
Thus $\angle GAD=\angle GBA$, proving tangency. $\square$

## Formalization

Take $A=(-1,0)$, $C=(1,0)$, $B=(0,-b)$ and $D=(x,y)$ with $b,y>0$.
Write $G=(g,h)$, $E=A+s(D-A)$ and $F=C+t(D-C)$. The equation of $\omega$
is $b(X^2+Y^2-1)=2Y$. We prove the Pascal step by eliminating $s,t$.

To encode directed angles, regard vectors as complex numbers. Write $UV$
for the vector from $U$ to $V$. The angle hypothesis says
$CB\cdot DG\cdot CE$ is parallel to $DC\cdot CA^2$. Since $CA$ is real
and $CB=\overline{BA}$, this means $DG\cdot(CE\cdot\overline{DC})$
is parallel to $BA$. Likewise tangency means $BG\cdot(AD\cdot\overline{AF})$
is parallel to $BA$. We expand both products in real coordinates.
-/

namespace Bariz.Turkey.JTST2015.P2

/-- The product of (m + ni) and (u + vi) is parallel to (-1 + bi). -/
@[expose] public def Aligned (b m n u v : ℝ) : Prop :=
  m * (b * u + v) + n * (u - b * v) = 0

public structure Figure (x y b s t g h : ℝ) : Prop where
  hb : 0 < b
  hy : 0 < y
  below : h < y
  interior : s < 1
  onE : b * s * ((x + 1) ^ 2 + y ^ 2) = 2 * (y + b * (x + 1))
  onF : b * t * ((x - 1) ^ 2 + y ^ 2) = 2 * (y - b * (x - 1))
  agf : (g + 1) * t * y = (2 + t * (x - 1)) * h
  cge : (g - 1) * s * y = (s * (x + 1) - 2) * h
  angle : Aligned b (g - x) (h - y) (2 * (x - 1) - s * (x ^ 2 + y ^ 2 - 1))
    (-2 * y * (1 - s))

variable {x y b s t g h : ℝ}

private lemma pascal (p : Figure x y b s t g h) : (y + b) * g = x * (h + b) := by
  have hy := mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) p.hy.ne'
  have af : (y - b * (x - 1)) * (g + 1) = (x - 1 + b * y) * h := by
    apply mul_left_cancel₀ hy
    linear_combination b * ((x - 1) ^ 2 + y ^ 2) * p.agf -
      ((g + 1) * y - (x - 1) * h) * p.onF
  have ce : (y + b * (x + 1)) * (g - 1) = (x + 1 - b * y) * h := by
    apply mul_left_cancel₀ hy
    linear_combination b * ((x + 1) ^ 2 + y ^ 2) * p.cge -
      ((g - 1) * y - (x + 1) * h) * p.onE
  linear_combination (af + ce) / 2

/-- Replace the ray DG by the parallel line BG. -/
private lemma along (p : Figure x y b s t g h) {u v : ℝ}
    (a : Aligned b (g - x) (h - y) u v) : Aligned b g (h + b) u v := by
  unfold Aligned at a ⊢
  apply mul_left_cancel₀ (sub_ne_zero.mpr p.below.ne)
  linear_combination (h + b) * a - (b * u + v) * pascal p

/-- The tangent-chord condition at A. -/
public theorem solution (p : Figure x y b s t g h) :
    Aligned b g (h + b) (2 * (x + 1) + t * (x ^ 2 + y ^ 2 - 1)) (2 * y * (1 - t)) := by
  have cyc : 4 * x - s * ((x + 1) ^ 2 + y ^ 2) + t * ((x - 1) ^ 2 + y ^ 2) = 0 := by
    apply mul_left_cancel₀ p.hb.ne'
    linear_combination p.onF - p.onE
  have a := along p p.angle
  unfold Aligned at a ⊢
  apply mul_left_cancel₀ (sub_pos.mpr p.interior).ne'
  linear_combination (b * g + h + b) * cyc - (1 - t) * a

end Bariz.Turkey.JTST2015.P2
