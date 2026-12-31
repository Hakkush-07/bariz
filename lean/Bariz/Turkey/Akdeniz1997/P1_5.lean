module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 1, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191664p5815228)

## Restatement

A line meets the sides $AB$ and $AC$ of a triangle $ABC$ at $D$ and $E$,
respectively, and divides it into two parts of equal area. Prove that
$$
\frac{AD+AE}{BD+DE+EC+CB}>\frac14.
$$

## Solution

Comparing the areas of $ADE$ and $ABC$ gives
$$
\frac{AD}{AB}\cdot\frac{AE}{AC}=\frac12.
$$
Both factors are at most $1$, so both are at least $1/2$. Thus
$BD\le AD$ and $EC\le AE$. By the triangle inequality,
$$
BD+DE+EC+CB < BD+(AD+AE)+EC+(AB+AC)
=2(AB+AC)\le4(AD+AE).
$$
This proves the result. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P1_5

/-- The common angle at A gives 2 · AD · AE = AB · AC.
Use x = AD, y = AE, u = BD, v = EC, p = DE and q = CB. -/
public theorem solution {x y u v p q : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < p) (hq : 0 < q)
    (half : 2 * x * y = (x + u) * (y + v))
    (small : p < x + y) (large : q < (x + u) + (y + v)) :
    (x + y) / (u + p + v + q) > 1 / 4 := by
  have dx : u ≤ x := by
    apply le_of_mul_le_mul_right _ hy
    linarith [mul_nonneg (add_nonneg hx.le hu) hv]
  have dy : v ≤ y := by
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_nonneg hu (add_nonneg hy.le hv)]
  apply (lt_div_iff₀ (by linarith : 0 < u + p + v + q)).mpr
  linarith

end Bariz.Turkey.Akdeniz1997.P1_5
