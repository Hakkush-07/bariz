module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2010, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419973p2371580)

## Restatement

Prove that for all positive real numbers $a,b$,
$$
a^2b^2(a^2+b^2-2)\ge(a+b)(ab-1).
$$

## Solution

Put $s=a+b$ and $t=\sqrt{ab}$. We have $s\ge2t$. The difference of the
two sides is
$$
t^4(s^2-2t^2-2)-s(t^2-1).
$$
For fixed $t$, its value at $s$ exceeds or equals its value at $2t$ since
the difference is
$$
(s-2t)\big(t^4(s+2t)+1-t^2\big)\ge0.
$$
Indeed, the second factor is positive for $t\le1$, and for $t>1$ we
have $t^4(s+2t)\ge4t^5>t^2$. At $s=2t$ the expression is
$2t(t^2-1)(t^3-1)\ge0$. $\square$
-/

namespace Bariz.Turkey.JMO2010.P4

private lemma bound {s t : ℝ} (ht : 0 < t) (hs : 2 * t ≤ s) :
    s * (t ^ 2 - 1) ≤ t ^ 4 * (s ^ 2 - 2 * t ^ 2 - 2) := by
  have coeff : 0 ≤ t ^ 4 * (s + 2 * t) + 1 - t ^ 2 := by
    rcases le_total t 1 with h | h
    · have hp : 0 < s := by linarith
      linarith [show 0 ≤ t ^ 4 * (s + 2 * t) by positivity, pow_le_one₀ ht.le h (n := 2)]
    · have step := pow_le_pow_right₀ h (by decide : 2 ≤ 4)
      have mul := le_mul_of_one_le_right (pow_nonneg ht.le 4)
        (show 1 ≤ s + 2 * t by linarith)
      linarith
  have atMin : 0 ≤ 2 * t * (t - 1) ^ 2 * (t + 1) * (t ^ 2 + t + 1) := by positivity
  linarith only [atMin, mul_nonneg (sub_nonneg.mpr hs) coeff]

public theorem solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * (a * b - 1) ≤ a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2 - 2) := by
  have t := Real.sqrt_pos.mpr (mul_pos ha hb)
  have h := Real.sq_sqrt (mul_pos ha hb).le
  have s : 2 * √(a * b) ≤ a + b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [sq_nonneg (a - b), h]
  have := bound t s
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h] at this
  linarith only [this]

end Bariz.Turkey.JMO2010.P4
