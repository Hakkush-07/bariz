module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2016, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1222296p6119503)

## Restatement

Let $a,b,c$ be nonnegative real numbers such that $a^2+b^2+c^2\le3$.
Prove that
$$
(a+b+c)(a+b+c-abc)\ge2(a^2b+b^2c+c^2a).
$$

## Solution

Write $Q=a^2+b^2+c^2$ and $R=ab+bc+ca$. Using the sum of
$2a^2b\le a^2+a^2b^2$ and its cyclic counterparts, it suffices to show
$$
a^2b^2+b^2c^2+c^2a^2+abc(a+b+c)\le 2R.
$$
Since $Q\le3$, we may replace $2R$ on the right by $2QR/3$. Indeed,
$$
\begin{aligned}
2QR-3\bigl(a^2b^2+b^2c^2+c^2a^2+abc(a+b+c)\bigr)
&=2\sum_{\rm cyc}ab(a-b)^2\\
&\quad+\tfrac12\sum_{\rm cyc}(ab-bc)^2\ge0.
\end{aligned}
$$
This proves the inequality. $\square$
-/

namespace Bariz.Turkey.TST2016.P3

public theorem solution {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3) :
    2 * (a ^ 2 * b + b ^ 2 * c + c ^ 2 * a) ≤
      (a + b + c) * (a + b + c - a * b * c) := by
  let Q := a ^ 2 + b ^ 2 + c ^ 2
  let R := a * b + b * c + c * a
  have bound : 3 * ((a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2 + a * b * c * (a + b + c))
      ≤ 2 * Q * R := by
    rw [← sub_nonneg]
    have eq : 2 * Q * R -
        3 * ((a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2 + a * b * c * (a + b + c)) =
        2 * (a * b * (a - b) ^ 2 + b * c * (b - c) ^ 2 + c * a * (c - a) ^ 2) +
        ((a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2) / 2 := by
      unfold Q R
      ring
    rw [eq]
    positivity
  have cap : 2 * Q * R ≤ 2 * 3 * R := by
    have hr : 0 ≤ R := by unfold R; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hr
  have key := bound.trans cap
  unfold R at key
  linarith only [key, sq_nonneg (a - a * b), sq_nonneg (b - b * c), sq_nonneg (c - c * a)]

end Bariz.Turkey.TST2016.P3
