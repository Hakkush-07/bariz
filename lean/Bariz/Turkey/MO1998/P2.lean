module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1998, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421457p2381005)

## Restatement

Let $0\le a\le b\le c$ be real numbers. Prove that
$$(a+3b)(b+4c)(c+2a)\ge60abc.$$

## Solution

Write $d=b-a$ and $e=c-b$. Substituting and collecting terms gives
$$
\begin{aligned}
&(a+3b)(b+4c)(c+2a)-60abc\\
&\qquad=a^2(5d+8e)+a(20d^2+27de+16e^2)+3d(5d^2+9de+4e^2).
\end{aligned}
$$
All terms on the right are nonnegative. $\square$
-/

namespace Bariz.Turkey.MO1998.P2

public theorem solution {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    60 * a * b * c ≤ (a + 3 * b) * (b + 4 * c) * (c + 2 * a) := by
  let d := b - a
  let e := c - b
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have he : 0 ≤ e := sub_nonneg.mpr hbc
  apply sub_nonneg.mp
  calc
    0 ≤ a ^ 2 * (5 * d + 8 * e) + a * (20 * d ^ 2 + 27 * d * e + 16 * e ^ 2) +
        3 * d * (5 * d ^ 2 + 9 * d * e + 4 * e ^ 2) := by positivity
    _ = _ := by unfold d e; ring

end Bariz.Turkey.MO1998.P2
