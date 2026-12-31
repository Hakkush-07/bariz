module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2017, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1560956p9543597)

## Restatement

The diagonals of a convex quadrilateral $ABCD$ meet at $E$. Suppose that
$$
\frac{AB}{CD}=\frac{BC}{AD}=\sqrt{\frac{BE}{ED}}.
$$
Prove that $ABCD$ is a parallelogram or is cyclic.

## Solution

Write $EA=a$, $EB=b$, $EC=c$, $ED=d$ and $t=\cos\angle AEB$.
Squaring the given equalities and applying the cosine rule gives
$$
\begin{aligned}
d(a^2+b^2-2abt)&=b(c^2+d^2-2cdt),\\
d(c^2+b^2+2cbt)&=b(a^2+d^2+2adt).
\end{aligned}
$$
Subtracting, we get $(b+d)(a^2-c^2)=0$, so $a=c$. The first
equation now becomes $(d-b)(a^2-bd)=0$.

If $b=d$, the diagonals bisect each other, so $ABCD$ is a parallelogram.
Otherwise $ac=a^2=bd$, and the converse of the intersecting chords theorem
gives the desired cyclicity. $\square$
-/

namespace Bariz.Turkey.JMO2017.P3

/-- The cosine rule expresses the two squared ratios in terms of the four
segments of the diagonals. Cyclicity is written as equality of powers at E. -/
public theorem solution {a b c d t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (h₁ : d * (a ^ 2 + b ^ 2 - 2 * a * b * t) = b * (c ^ 2 + d ^ 2 - 2 * c * d * t))
    (h₂ : d * (c ^ 2 + b ^ 2 + 2 * c * b * t) = b * (a ^ 2 + d ^ 2 + 2 * a * d * t)) :
    (a = c ∧ b = d) ∨ a * c = b * d := by
  have hac : a = c := by
    apply mul_left_cancel₀ (show (b + d) * (a + c) ≠ 0 by positivity)
    linear_combination h₁ - h₂
  subst c
  have : (d - b) * (a * a - b * d) = 0 := by linear_combination h₁
  rcases mul_eq_zero.mp this with h | h
  · exact .inl ⟨rfl, (sub_eq_zero.mp h).symm⟩
  · exact .inr (sub_eq_zero.mp h)

end Bariz.Turkey.JMO2017.P3
