module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3041975p27390127)

## Restatement

Let $a,b,c,d$ be positive real numbers. Find the minimum value of
$$
\frac{(a^2+b^2+2c^2+3d^2)(2a^2+3b^2+6c^2+6d^2)}{(a+b)^2(c+d)^2}.
$$

## Solution

**Answer.** $6$.

Apply Cauchy–Schwarz to the vectors
$$
(a,b,\sqrt2\,c,\sqrt3\,d),\qquad
(\sqrt6\,c,\sqrt6\,d,\sqrt3\,b,\sqrt2\,a).
$$
The numerator is at least the square of their scalar product, namely
$$
\big(\sqrt6(ac+bd+bc+ad)\big)^2=6(a+b)^2(c+d)^2.
$$
For equality take $c=\sqrt3$, $d=\sqrt2$, $a=tc$, $b=td$, where
$t=\sqrt[4]{6}$. Then the second vector is $t$ times the first. $\square$
-/

namespace Bariz.Turkey.TST2023.P6

/-- Cauchy–Schwarz for the two vectors, in its sum of squares form. -/
private lemma identity (a b c d : ℝ) :
    (a ^ 2 + b ^ 2 + 2 * c ^ 2 + 3 * d ^ 2) *
      (2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2 + 6 * d ^ 2) -
        6 * ((a + b) ^ 2 * (c + d) ^ 2) =
    2 * (a ^ 2 - 3 * (c * d)) ^ 2 + 3 * (b ^ 2 - 2 * (c * d)) ^ 2 +
      3 * (2 * c ^ 2 - a * b) ^ 2 + 2 * (3 * d ^ 2 - a * b) ^ 2 +
      (2 * a * c - 3 * b * d) ^ 2 + 6 * (a * d - b * c) ^ 2 := by
  ring

public theorem solution :
    IsLeast {x : ℝ | ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      (a ^ 2 + b ^ 2 + 2 * c ^ 2 + 3 * d ^ 2) *
        (2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2 + 6 * d ^ 2) /
          ((a + b) ^ 2 * (c + d) ^ 2) = x} 6 := by
  constructor
  · let c := Real.sqrt 3
    let d := Real.sqrt 2
    let t := Real.sqrt (c * d)
    have pc : 0 < c := by unfold c; positivity
    have pd : 0 < d := by unfold d; positivity
    have pt : 0 < t := by unfold t; positivity
    have hc : c ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hd : d ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have ht : t ^ 2 = c * d := Real.sq_sqrt (by positivity)
    refine ⟨t * c, t * d, c, d, by positivity, by positivity, pc, pd, ?_⟩
    apply (div_eq_iff (by positivity)).mpr
    have ab : t * c * (t * d) = 6 := by
      rw [mul_mul_mul_comm, ← sq, ht, ← sq, mul_pow, hc, hd]
      norm_num
    rw [← sub_eq_zero, identity, ab, mul_pow, mul_pow, ht, hc, hd,
      show 2 * (t * c) * c = 3 * (t * d) * d by
        rw [show 2 * (t * c) * c = 2 * t * c ^ 2 by ring,
          show 3 * (t * d) * d = 3 * t * d ^ 2 by ring, hc, hd]
        ring,
      show t * c * d = t * d * c by ring]
    ring
  · rintro _ ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← sub_nonneg, identity]
    positivity

end Bariz.Turkey.TST2023.P6
