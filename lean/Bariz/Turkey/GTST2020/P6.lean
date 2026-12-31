module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2020, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2001833p13995244)

## Restatement

Let $x,y,z$ be positive reals satisfying
$$
xyz+x+y+z=6,\qquad xyz+2xy+yz+zx+z=10.
$$
Find the maximum of $(xy+1)(yz+1)(zx+1)$.

## Solution

Subtracting the second equation from twice the first and factoring
gives
$$
(x-1)(y-1)(z-2)=0.
$$
Suppose $x=1$. Then $(y+1)(z+1)=6$, so the expression becomes
$$
6(yz+1)=6(8-(y+1)-(z+1))\le12(4-\sqrt6)
$$
by AM–GM. The case $y=1$ is analogous.

If $z=2$, we have $2xy+x+y=4$, i.e. $(2x+1)(2y+1)=9$.
By AM–GM, $x+y\ge2$, so $xy\le1$ and the expression is at most
$18<12(4-\sqrt6)$.

Hence the maximum is $12(4-\sqrt6)$, attained at
$(x,y,z)=(1,\sqrt6-1,\sqrt6-1)$. $\square$
-/

namespace Bariz.Turkey.GTST2020.P6

open Real

private lemma at_one {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (h : y * z + y + z = 5) :
    (y + 1) * (y * z + 1) * (z + 1) ≤ 12 * (4 - √6) := by
  have e : (y + 1) * (z + 1) = 6 := by linarith
  have lower : 2 * √6 ≤ y + z + 2 := by
    nlinarith [sq_nonneg (y - z), sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  rw [mul_right_comm, e]
  linarith

public theorem solution :
    IsGreatest {s | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x * y * z + x + y + z = 6 ∧ x * y * z + 2 * x * y + y * z + z * x + z = 10 ∧
      (x * y + 1) * (y * z + 1) * (z * x + 1) = s} (12 * (4 - √6)) := by
  have six := sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  constructor
  · have pos : 0 < √6 - 1 := by nlinarith [sqrt_nonneg (6 : ℝ)]
    refine ⟨1, √6 - 1, √6 - 1, by norm_num, pos, pos, by linarith, by linarith, ?_⟩
    rw [mul_right_comm, one_mul, mul_one]
    have eq : (√6 - 1 + 1) * (√6 - 1 + 1) = (6 : ℝ) := by linarith
    rw [eq]
    linarith
  · rintro s ⟨x, y, z, hx, hy, hz, h, g, rfl⟩
    have cases : (x - 1) * (y - 1) * (z - 2) = 0 := by linarith
    simp only [mul_eq_zero, sub_eq_zero] at cases
    rcases cases with (rfl | rfl) | rfl
    · simpa only [one_mul, mul_one] using at_one hy hz (by linarith)
    · rw [mul_one, one_mul, mul_right_comm, mul_comm z x]
      exact at_one hx hz (by linarith)
    · have e : (y * 2 + 1) * (2 * x + 1) = 9 := by linarith
      have bound : 2 ≤ x + y := by nlinarith [sq_nonneg (x - y)]
      rw [mul_assoc, e]
      nlinarith

end Bariz.Turkey.GTST2020.P6
