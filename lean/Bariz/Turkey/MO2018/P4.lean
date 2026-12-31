module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2018, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1747660p11382455)

## Restatement

The internal bisector of $\angle BAC$ in triangle $ABC$ meets the
$A$-excircle at $D$ and $E$, with $D$ between $A$ and $E$. Prove that
$$
\frac{AD}{AE}\le\frac{BC^2}{DE^2}.
$$

## Solution

Let $I$ and $r$ be the center and radius of the excircle, and let $s$
be the length of either tangent from $A$. By the power of $A$,
$AD\cdot AE=s^2$. Since $DE=2r$, it suffices to prove
$$
2rs\le BC\cdot AE.
$$
Put $a=BC$, $b=CA$, $c=AB$, and let $h$ be the altitude from $A$.
By equality of tangent lengths, $a=(s-c)+(s-b)$. Also,
$$
ah=2[ABC]=2[ABI]+2[ACI]-2[BCI]=(b+c-a)r.
$$
Since $A$ and $I$ are on opposite sides of $BC$, we have $AI\ge h+r$.
Consequently
$$
a\cdot AE=a(AI+r)\ge a(h+2r)=(a+b+c)r=2rs.
$$
Equality holds when $AB=AC$. $\square$
-/

namespace Bariz.Turkey.MO2018.P4

/-- The perpendicular distances to BC are h and r, the distance between
the feet is x, and z=AI. The tangent from A has length s. -/
public structure Figure (a b c r h x z s : ℝ) : Prop where
  positive : 0 < a ∧ 0 < r ∧ 0 < h ∧ 0 < z ∧ 0 < s
  tangents : a = (s - c) + (s - b)
  areas : a * h = (b + c - a) * r
  projection : z ^ 2 = x ^ 2 + (h + r) ^ 2
  right : z ^ 2 = s ^ 2 + r ^ 2

public theorem solution {a b c r h x z s : ℝ} (f : Figure a b c r h x z s) :
    (z - r) / (z + r) ≤ a ^ 2 / (2 * r) ^ 2 := by
  obtain ⟨ha, hr, hh, hz, hs⟩ := f.positive
  have altitude : h + r ≤ z := by nlinarith [f.projection, sq_nonneg x]
  have size : 2 * r * s ≤ a * (z + r) := by
    calc
      _ = a * (h + 2 * r) := by linear_combination -f.areas - r * f.tangents
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < z + r by positivity)
  calc
    _ = (2 * r * s) ^ 2 := by linear_combination (2 * r) ^ 2 * f.right
    _ ≤ (a * (z + r)) ^ 2 := by gcongr
    _ = _ := by ring

end Bariz.Turkey.MO2018.P4
