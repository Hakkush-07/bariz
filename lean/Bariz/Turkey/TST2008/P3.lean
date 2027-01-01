module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Team Selection Test 2008, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h197668p1087183)

## Restatement

The polynomial $x^3-ax^2+bx-c$ has three positive real roots, counted
with multiplicity. Find the smallest possible value of
$$
\frac{1+a+b+c}{3+2a+b}-\frac cb.
$$

## Solution

**Answer.** $1/3$.

Write $x,y,z$ for the roots, so $a=x+y+z$, $b=xy+yz+zx$ and $c=xyz$.
After clearing denominators, the desired bound is
$$
ab-9c+2(b^2-3ac)\ge0.
$$
But $ab-9c=\sum_{\rm cyc}x(y-z)^2$ and
$2(b^2-3ac)=\sum_{\rm cyc}(xy-yz)^2$. Equality holds when all three
roots are equal. $\square$
-/

namespace Bariz.Turkey.TST2008.P3

/-- Vieta's formulas parameterize the coefficients, allowing repeated roots. -/
@[expose] public def Values : Set ℝ :=
  {r | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    let a := x + y + z
    let b := x * y + y * z + z * x
    let c := x * y * z
    r = (1 + a + b + c) / (3 + 2 * a + b) - c / b}

public theorem solution : IsLeast Values (1 / 3) := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, by dsimp; norm_num⟩, ?_⟩
  rintro _ ⟨x, y, z, hx, hy, hz, rfl⟩
  field_simp
  have h : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 +
      (x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2 := by positivity
  linarith only [h]

end Bariz.Turkey.TST2008.P3
