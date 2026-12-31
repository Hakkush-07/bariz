module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Turkey EGMO Team Selection Test 2016, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1248651p6419966)

## Restatement

An altitude of a convex pentagon is the line through a vertex perpendicular
to the opposite side. Prove that if four altitudes are concurrent, the fifth
passes through the same point.

## Solution

Label the pentagon $ABCDE$ so the given altitudes are those from $A,B,C,D$.
Take their common point as the origin and write $a,b,c,d,e$ for the position
vectors of the vertices. The four perpendicularities give
$$
a\cdot c=a\cdot d,\qquad b\cdot d=b\cdot e,\qquad
c\cdot e=c\cdot a,\qquad d\cdot a=d\cdot b.
$$
Thus $e\cdot c=c\cdot a=a\cdot d=d\cdot b=b\cdot e$. This means
$e\cdot(c-b)=0$, exactly the condition that the fifth altitude passes
through the origin. $\square$
-/

namespace Bariz.Turkey.GTST2016.P4

public abbrev Point := ℝ × ℝ

/-- The line from A perpendicular to BC passes through the origin. -/
@[expose] public def Altitude (A B C : Point) : Prop :=
  A.1 * (C.1 - B.1) + A.2 * (C.2 - B.2) = 0

public theorem solution (A B C D E : Point)
    (ha : Altitude A C D) (hb : Altitude B D E)
    (hc : Altitude C E A) (hd : Altitude D A B) : Altitude E B C := by
  unfold Altitude at *
  linear_combination -ha - hb - hc - hd

end Bariz.Turkey.GTST2016.P4
