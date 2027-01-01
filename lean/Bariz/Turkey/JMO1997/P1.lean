module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 1997, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517009p2908447)

## Restatement

Given a real number $a>1$, solve
$$\sqrt{a-\sqrt{a+x}}=x$$
in real numbers.

## Solution

We must have $x\ge0$. Write $y=\sqrt{a+x}$, so $y>0$.
Then $y^2=a+x$ and $x^2=a-y$. Subtracting gives
$(y-x)(y+x)=y+x$, whence $y=x+1$. Thus $x^2+x+1=a$, and the
only nonnegative root is
$$x=\frac{\sqrt{4a-3}-1}{2}.$$
Conversely, this number is positive and satisfies $a+x=(x+1)^2$
and $a-(x+1)=x^2$, so it works. $\square$
-/

namespace Bariz.Turkey.JMO1997.P1

public theorem solution {a : ℝ} (ha : 1 < a) (x : ℝ) :
    √(a - √(a + x)) = x ↔ x = (√(4 * a - 3) - 1) / 2 := by
  constructor
  · intro h
    have hx : 0 ≤ x := h ▸ Real.sqrt_nonneg _
    have hy : 0 < √(a + x) := Real.sqrt_pos.2 (by linarith)
    have rad : 0 ≤ a - √(a + x) := by
      by_contra! bad
      rw [Real.sqrt_eq_zero_of_nonpos bad.le] at h
      rw [← h, add_zero] at bad
      nlinarith [Real.sq_sqrt (show 0 ≤ a by linarith)]
    have s := Real.sq_sqrt rad
    rw [h] at s
    have d : √(a + x) - x = 1 := by
      apply mul_right_cancel₀ (show √(a + x) + x ≠ 0 by positivity)
      linarith only [s, Real.sq_sqrt (show 0 ≤ a + x by linarith)]
    have e : √(4 * a - 3) = 2 * x + 1 := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity)]
      linarith only [d, s]
    linarith
  · intro h
    have hp := Real.sqrt_nonneg (4 * a - 3)
    have sq := Real.sq_sqrt (show 0 ≤ 4 * a - 3 by linarith)
    have hx : 0 ≤ x := by nlinarith
    have eq : a = x ^ 2 + x + 1 := by rw [h]; linarith
    have inner : √(a + x) = x + 1 := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity)]
      linarith
    rw [inner, show a - (x + 1) = x ^ 2 by linarith, Real.sqrt_sq hx]

end Bariz.Turkey.JMO1997.P1
