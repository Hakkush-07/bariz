module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1997, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h448847p2526222)

## Restatement

In triangle $ABC$, $\angle A=90^\circ$ and $H$ is the foot of the
altitude from $A$. Show that the sum of the inradii of triangles
$ABC$, $ABH$ and $AHC$ is $AH$.

## Solution

A right triangle with legs $a,b$ and hypotenuse $c$ has inradius
$$
\frac{ab}{a+b+c}=\frac{a+b-c}{2},
$$
by the area formula and the Pythagorean theorem. Adding the three
expressions gives
$$
\frac{AB+AC-BC+AH+BH-AB+AH+HC-AC}{2}=AH.
$$
$\square$
-/

namespace Bariz.Turkey.TST1997.P1

@[expose] public noncomputable def radius (a b c : ℝ) := a * b / (a + b + c)

private lemma right {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (pyth : a ^ 2 + b ^ 2 = c ^ 2) : radius a b c = (a + b - c) / 2 := by
  unfold radius
  apply (div_eq_iff (by positivity : a + b + c ≠ 0)).mpr
  linear_combination -pyth / 2

/-- The lengths are a = AB, b = AC, x = BH, y = HC and h = AH. -/
public theorem solution {a b x y h : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hh : 0 < h) (abc : a ^ 2 + b ^ 2 = (x + y) ^ 2)
    (abh : h ^ 2 + x ^ 2 = a ^ 2) (ahc : h ^ 2 + y ^ 2 = b ^ 2) :
    radius a b (x + y) + radius h x a + radius h y b = h := by
  rw [right ha hb (add_pos hx hy) abc, right hh hx ha abh, right hh hy hb ahc]
  ring

end Bariz.Turkey.TST1997.P1
