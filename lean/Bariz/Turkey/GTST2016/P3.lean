module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Turkey EGMO Team Selection Test 2016, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1248647p6419942)

## Restatement

Let $X$ vary in the interior of side $BC$ of triangle $ABC$. Choose $B'$ and
$C'$ on rays $XB$ and $XC$, respectively, with $XB'=XC'=BC$. The line
through $X$ parallel to $AB'$ meets $AC$ at $Y$, and the line through $X$
parallel to $AC'$ meets $AB$ at $Z$. Prove that $YZ$ passes through a fixed
point.

## Solution

**Answer.** The centroid of $ABC$.

Put $t=BX/BC$. By similarity,
$$
\frac{AY}{AC}=1-\frac{CX}{CB'}=1-\frac{1-t}{2-t}=\frac1{2-t},
\qquad
\frac{AZ}{AB}=1-\frac{BX}{BC'}=1-\frac{t}{1+t}=\frac1{1+t}.
$$
The centroid $G$ therefore satisfies
$$
\overrightarrow{AG}
=\frac13\left(\overrightarrow{AC}+\overrightarrow{AB}\right)
=\frac{2-t}{3}\overrightarrow{AY}+\frac{1+t}{3}\overrightarrow{AZ}.
$$
The coefficients add up to one, so $G$ lies on $YZ$. $\square$

## Formalization

Use the affine coordinates $A=(0,0)$, $B=(1,0)$, $C=(0,1)$.
Then $X=(1-t,t)$, $B'=(2-t,t-1)$ and $C'=(-t,1+t)$.
The parallelisms and collinearity are zero determinants.
-/

namespace Bariz.Turkey.GTST2016.P3

public abbrev Point := ℝ × ℝ

@[expose] public def Parallel (A B C D : Point) : Prop :=
  (B.1 - A.1) * (D.2 - C.2) = (B.2 - A.2) * (D.1 - C.1)

/-- Here Y = (0,y), Z = (z,0) and G = (1/3,1/3). -/
public theorem solution {t y z : ℝ}
    (hy : Parallel (1 - t, t) (0, y) (0, 0) (2 - t, t - 1))
    (hz : Parallel (1 - t, t) (z, 0) (0, 0) (-t, 1 + t)) :
    Parallel (0, y) (z, 0) (0, y) (1 / 3, 1 / 3) := by
  simp only [Parallel] at *
  linear_combination z / 3 * hy - y / 3 * hz

end Bariz.Turkey.GTST2016.P3
