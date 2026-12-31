module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2016, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246264p6393948)

## Restatement

Let $AD$ and $CE$ be altitudes of an acute triangle $ABC$, with $D$ on $BC$
and $E$ on $AB$. The parallel to $BC$ through $E$ and the parallel to $AB$
through $D$ meet $AC$ at $F$ and $G$, respectively. Let $K,L$ be the feet
of the perpendiculars from $F$ to $DG,GE$, respectively. Suppose that $KL$
and $ED$ meet at a unique point $M$. Prove that $FM\perp ED$.

## Solution

Since $\angle ADC=\angle AEC=90^\circ$, the points $A,C,D,E$ are concyclic.
Using directed angles modulo $180^\circ$, we have
$$
\angle(FE,DE)=\angle(CD,DE)=\angle(CA,AE)=\angle(FG,DG).
$$
Thus $F,E,D,G$ are concyclic. Now the feet of the perpendiculars from $F$
to the three sidelines of triangle $DEG$ are collinear by the Simson line
theorem. Two of them are $K,L$, so the third is $M$. $\square$

## Formalization

Normalize $D=(0,0)$ and $G=(1,0)$. As $AB$ is horizontal, write $A=(a,y)$,
$E=(x,y)$ and $C=(x,c)$. Put $F=(u,v)=E+sC$. Then $K=(u,0)$,
$L=G+l(E-G)$ and $M=tE$. The determinant of $E$ and $L-K$ is
$y(l+u-1)$, nonzero by the unique intersection. We prove the Simson
step directly from the projection formulas.
-/

namespace Bariz.Turkey.JTST2016.P5

public structure Figure (a c x y u v s l t : ℝ) : Prop where
  altitude : a * x + y * c = 0
  parallelX : u - x = s * x
  parallelY : v - y = s * c
  agf : y * (u - 1) = v * (a - 1)
  cgf : c * (u - 1) = v * (x - 1)
  foot : l * ((x - 1) ^ 2 + y ^ 2) = (u - 1) * (x - 1) + v * y
  meet : t * (l + u - 1) = l * u
  unique : l + u - 1 ≠ 0
  off : y ≠ 0

variable {a c x y u v s l t : ℝ}

private lemma cyclic (h : Figure a c x y u v s l t) :
    y * (u ^ 2 + v ^ 2 - u) = v * (x ^ 2 + y ^ 2 - x) := by
  linear_combination
    (y * (u - 1) + v * x) * h.parallelX + (v * y - x * (u - 1)) * h.parallelY +
    s * (x * (h.agf - h.cgf) + v * h.altitude)

private lemma simson (cyc : y * (u ^ 2 + v ^ 2 - u) = v * (x ^ 2 + y ^ 2 - x))
    (foot : l * ((x - 1) ^ 2 + y ^ 2) = (u - 1) * (x - 1) + v * y)
    (meet : t * (l + u - 1) = l * u) (unique : l + u - 1 ≠ 0) (off : y ≠ 0) :
    t * (x ^ 2 + y ^ 2) = u * x + v * y := by
  have pos : 0 < (x - 1) ^ 2 + y ^ 2 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero unique pos.ne')
  linear_combination
    (x ^ 2 + y ^ 2) * ((x - 1) ^ 2 + y ^ 2) * meet +
    (u * (x ^ 2 + y ^ 2) - (u * x + v * y)) * foot - y * cyc

/-- The dot product of FM with DE is zero. -/
public theorem solution (h : Figure a c x y u v s l t) :
    (t * x - u) * x + (t * y - v) * y = 0 := by
  linear_combination simson (cyclic h) h.foot h.meet h.unique h.off

end Bariz.Turkey.JTST2016.P5
