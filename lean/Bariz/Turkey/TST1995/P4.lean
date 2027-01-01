module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1995, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h417053p2350229)

## Restatement

In a convex quadrilateral $ABCD$ we have $\angle CAB=40^\circ$,
$\angle CAD=30^\circ$, $\angle DBA=75^\circ$ and $\angle DBC=25^\circ$.
Find $\angle BDC$.

## Solution

We have $\angle ABC=100^\circ$, so $\angle BCA=40^\circ$
and $AB=BC$. Also $\angle BAD=70^\circ$ and $\angle ADB=35^\circ$.
The sine rule in $ABD$ gives
$$
\frac{BD}{BC}=\frac{\sin70^\circ}{\sin35^\circ}=2\cos35^\circ.
$$
Write $x=\angle BDC$. The sine rule in $BCD$ yields
$$
2\cos35^\circ\sin x=\sin(x+25^\circ).
$$
Now $2\cos35^\circ=2\cos(60^\circ-25^\circ)
=\cos25^\circ+\sqrt3\sin25^\circ$. Expanding and canceling
gives $2\sin25^\circ\sin(x-30^\circ)=0$. Since $0<x<155^\circ$,
the answer is $30^\circ$. $\square$

## Formalization

Let $u=AB$, $v=BC$, $d=BD$. The three sine rules are stated in
cross-multiplied form, with $x$ in radians.
-/

namespace Bariz.Turkey.TST1995.P4

open Real

@[expose] public noncomputable def deg : ℝ := π / 180

private lemma positive {k : ℝ} (lo : 0 < k) (hi : k < 180) : 0 < sin (k * deg) := by
  unfold deg
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  linarith only [mul_lt_mul_of_pos_right hi pi_pos]

public theorem solution {u v d x : ℝ} (hv : 0 < v) (lo : 0 < x) (hi : x < π)
    (abc : u * sin (π - (40 + 75 + 25) * deg) = v * sin (40 * deg))
    (abd : u * sin ((40 + 30) * deg) = d * sin (π - (40 + 30 + 75) * deg))
    (bcd : d * sin x = v * sin (π - (x + 25 * deg))) :
    x = π / 6 := by
  rw [show π - (40 + 75 + 25) * deg = 40 * deg by unfold deg; ring] at abc
  have uv : u = v := mul_right_cancel₀ (positive (by norm_num) (by norm_num)).ne' abc
  subst u
  rw [show π - (40 + 30 + 75) * deg = 35 * deg by unfold deg; ring,
    show (40 + 30) * deg = 2 * (35 * deg) by ring, sin_two_mul] at abd
  have len : d = 2 * v * cos (35 * deg) := by
    apply mul_right_cancel₀ (positive (k := 35) (by norm_num) (by norm_num)).ne'
    linear_combination -abd
  rw [len, sin_pi_sub, sin_add,
    show 35 * deg = π / 3 - 25 * deg by unfold deg; ring,
    cos_sub, cos_pi_div_three, sin_pi_div_three] at bcd
  have eq : sin (x - π / 6) = 0 := by
    have hp := positive (k := 25) (by norm_num) (by norm_num)
    apply mul_left_cancel₀ (show 0 < 2 * v * sin (25 * deg) by positivity).ne'
    rw [sin_sub, sin_pi_div_six, cos_pi_div_six]
    linear_combination bcd
  exact sub_eq_zero.mp ((sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp eq)

end Bariz.Turkey.TST1995.P4
