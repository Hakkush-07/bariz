module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2006, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h87124p508186)

## Restatement

Let $x,y,z$ be positive real numbers such that $xy+yz+zx=1$.
Prove that
$$
\frac{27}4(x+y)(y+z)(z+x)\ge
\left(\sqrt{x+y}+\sqrt{y+z}+\sqrt{z+x}\right)^2\ge6\sqrt3.
$$

## Solution

Write $s=x+y+z$ and let $A$ denote the middle expression.
By Cauchy–Schwarz, $A\le6s$. Moreover,
$$
9(x+y)(y+z)(z+x)-8s
=x(y-z)^2+y(z-x)^2+z(x-y)^2\ge0,
$$
which gives the first inequality.

For the other inequality, note that $(x+y)(z+x)=x^2+1$. Hence
$$
2\sqrt{x+y}\sqrt{z+x}\ge x+\sqrt3,
$$
since the difference of the squares of the two sides is
$(\sqrt3\,x-1)^2$. Expanding $A$ and applying this bound cyclically
gives $A\ge 2s+s+3\sqrt3\ge6\sqrt3$, where we used
$s^2\ge3(xy+yz+zx)=3$. $\square$
-/

namespace Bariz.Turkey.TST2006.P3

private lemma lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y + y * z + z * x = 1) :
    x + √3 ≤ 2 * √(x + y) * √(z + x) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have r : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sq := sq_nonneg (√3 * x - 1)
  rw [sub_sq, mul_pow, r] at sq
  linarith only [r, sq, h]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y + y * z + z * x = 1) :
    let A := (√(x + y) + √(y + z) + √(z + x)) ^ 2
    A ≤ 27 / 4 * (x + y) * (y + z) * (z + x) ∧ 6 * √3 ≤ A := by
  have p := Real.sq_sqrt (show 0 ≤ x + y by positivity)
  have q := Real.sq_sqrt (show 0 ≤ y + z by positivity)
  have r := Real.sq_sqrt (show 0 ≤ z + x by positivity)
  constructor
  · have cs : (√(x + y) + √(y + z) + √(z + x)) ^ 2 ≤ 6 * (x + y + z) := by
      linarith only [p, q, r, sq_nonneg (√(x + y) - √(y + z)),
        sq_nonneg (√(y + z) - √(z + x)), sq_nonneg (√(z + x) - √(x + y))]
    refine cs.trans ?_
    linarith only [congrArg (fun t => (x + y + z) * t) h,
      mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)),
      mul_nonneg hz.le (sq_nonneg (x - y))]
  · have s : √3 ≤ x + y + z := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by
        linarith only [h, sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]⟩
    linarith only [p, q, r, s, lower hx hy hz h,
      lower hy hz hx (by linarith), lower hz hx hy (by linarith)]

end Bariz.Turkey.TST2006.P3
