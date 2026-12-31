module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2018, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1764789p11549921)

## Restatement

Find all positive real numbers $c$ such that
$$
\frac{x^3y+y^3z+z^3x}{x+y+z}+\frac{4c}{xyz}\ge 2c+2
$$
for all positive real numbers $x,y,z$.

## Solution

**Answer.** $c=1$.

Putting $x=y=z=\sqrt[3]{c+1}$ gives
$$
c+1+\frac{4c}{c+1}\ge 2c+2,
$$
or $(c-1)^2\le0$. Thus $c=1$.

Conversely, we have
$$
x^3y+y^3z+z^3x-xyz(x+y+z)
=xy(x-z)^2+yz(y-x)^2+zx(z-y)^2\ge0.
$$
Hence for $c=1$ the left side is at least $xyz+4/(xyz)\ge4$ by AM–GM.
$\square$
-/

namespace Bariz.Turkey.JMO2018.P4

private lemma cyclic {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * z ≤ (x ^ 3 * y + y ^ 3 * z + z ^ 3 * x) / (x + y + z) := by
  apply (le_div_iff₀ (by positivity : 0 < x + y + z)).mpr
  linarith [mul_nonneg (mul_pos hx hy).le (sq_nonneg (x - z)),
    mul_nonneg (mul_pos hy hz).le (sq_nonneg (y - x)),
    mul_nonneg (mul_pos hz hx).le (sq_nonneg (z - y))]

public theorem solution {c : ℝ} (hc : 0 < c) :
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      2 * c + 2 ≤ (x ^ 3 * y + y ^ 3 * z + z ^ 3 * x) / (x + y + z) + 4 * c / (x * y * z)) ↔
      c = 1 := by
  constructor
  · intro h
    let t := (c + 1) ^ ((3 : ℝ)⁻¹)
    have ht : 0 < t := by unfold t; positivity
    have cube : t ^ 3 = c + 1 := by
      simpa [t] using Real.rpow_inv_natCast_pow (show 0 ≤ c + 1 by positivity) (by decide : 3 ≠ 0)
    have diag := h t t t ht ht ht
    have first : (t ^ 3 * t + t ^ 3 * t + t ^ 3 * t) / (t + t + t) = t ^ 3 :=
      (div_eq_iff (by positivity)).mpr (by ring)
    rw [first, show t * t * t = t ^ 3 by ring, cube] at diag
    have bound := (le_div_iff₀ (show 0 < c + 1 by positivity)).mp
      (show c + 1 ≤ 4 * c / (c + 1) by linarith)
    nlinarith [sq_nonneg (c - 1)]
  · rintro rfl x y z hx hy hz
    have last : 4 - x * y * z ≤ 4 * 1 / (x * y * z) := by
      apply (le_div_iff₀ (by positivity : 0 < x * y * z)).mpr
      linarith [sq_nonneg (x * y * z - 2)]
    linarith [cyclic hx hy hz]

end Bariz.Turkey.JMO2018.P4
