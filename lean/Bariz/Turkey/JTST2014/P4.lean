module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2014, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594596p3526776)

## Restatement

Determine the minimum of $(a+5)^2+(b-2)^2+(c-9)^2$ over all real numbers
$a,b,c$ satisfying $a^2+b^2+c^2-ab-bc-ca=3$.

## Solution

**Answer.** $72$.

The condition can be rewritten as
$$
3(a-c)^2+(a+c-2b)^2=12,
$$
so $a-c\ge-2$. Completing squares, we obtain
$$
\begin{aligned}
(a+5)^2+(b-2)^2+(c-9)^2
&=(a-1)^2+(b-2)^2+(c-3)^2+12(a-c)+96\\
&\ge72.
\end{aligned}
$$
Equality holds at $(a,b,c)=(1,2,3)$. $\square$
-/

namespace Bariz.Turkey.JTST2014.P4

public theorem solution :
    (∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a = 3 ∧
      (a + 5) ^ 2 + (b - 2) ^ 2 + (c - 9) ^ 2 = 72) ∧
    ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a = 3 →
      72 ≤ (a + 5) ^ 2 + (b - 2) ^ 2 + (c - 9) ^ 2 := by
  refine ⟨⟨1, 2, 3, by norm_num, by norm_num⟩, ?_⟩
  intro a b c h
  have bound : (a - c) ^ 2 ≤ 4 := by linarith [sq_nonneg (a + c - 2 * b)]
  have low : -2 ≤ a - c := by nlinarith [sq_nonneg (a - c + 2)]
  linarith only [low, sq_nonneg (a - 1), sq_nonneg (b - 2), sq_nonneg (c - 3)]

end Bariz.Turkey.JTST2014.P4
