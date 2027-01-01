module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2004, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h381951p2115257)

## Restatement

In a triangle $ABC$ with $\angle B>\angle C$, let the altitude,
the internal angle bisector and the median from $A$ meet the line $BC$
at $H,L,D$, respectively. Prove that $\angle HAL=\angle DAL$ if and
only if $\angle BAC=90^\circ$.

## Solution

Put $b=AC$, $c=AB$ and let $u,v$ be the unit vectors from $A$
towards $B,C$, respectively. The rays $AH,AD$ are distinct, since
$b>c$. Thus the two angles are equal exactly when reflection in $AL$
takes $AD$ to $AH$.

The reflection interchanges $u,v$, so it takes $2\overrightarrow{AD}$
to $cv+bu$. This vector points into the angle at $A$. It gives the
altitude precisely when
$$
0=(cv+bu)\cdot(bv-cu)=(b^2-c^2)u\cdot v.
$$
Since $b>c$, this is equivalent to $AB\perp AC$. $\square$
-/

namespace Bariz.Turkey.MO2004.P1

public abbrev Point := ℝ × ℝ
@[expose] public def dot (u v : Point) := u.1 * v.1 + u.2 * v.2
@[expose] public def mul (a : ℝ) (u : Point) : Point := (a * u.1, a * u.2)

public theorem solution {b c : ℝ} (hc : 0 < c) (bc : c < b) {u v : Point}
    (hu : dot u u = 1) (hv : dot v v = 1) :
    dot (mul c v + mul b u) (mul b v - mul c u) = 0 ↔ dot u v = 0 := by
  have eq : dot (mul c v + mul b u) (mul b v - mul c u) = (b ^ 2 - c ^ 2) * dot u v := by
    dsimp [dot, mul] at *
    linear_combination b * c * (hv - hu)
  have h : 0 < b ^ 2 - c ^ 2 := by nlinarith
  rw [eq, mul_eq_zero, or_iff_right h.ne']

end Bariz.Turkey.MO2004.P1
