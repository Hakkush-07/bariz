module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2014, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614163p3654326)

## Restatement

Let $a,b,c$ be positive real numbers satisfying $a+b+c+abc=4$. Prove that
$$
\left(1+\frac ab+ca\right)\left(1+\frac bc+ab\right)
\left(1+\frac ca+bc\right)\ge27.
$$

## Solution

We have $abc\le 1$. Indeed, if $abc>1$, AM–GM gives $a+b+c>3$, which is
impossible. Applying AM–GM again gives
$$
ab+bc+ca\ge 3\sqrt[3]{(abc)^2}\ge 3abc.
$$

Now the left side of the desired inequality equals
$$
\frac{(4-c)(4-a)(4-b)}{abc}
=\frac{64-16(a+b+c)+4(ab+bc+ca)-abc}{abc}
=15+4\frac{ab+bc+ca}{abc}\ge27.
$$
Equality holds when $a=b=c=1$. $\square$
-/

namespace Bariz.Turkey.JMO2014.P1

private lemma amgm {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  linarith only [mul_le_mul_of_nonneg_right h (add_pos (add_pos ha hb) hc).le,
    mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)),
    mul_nonneg hc.le (sq_nonneg (a - b))]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c + a * b * c = 4) :
    27 ≤ (1 + a / b + c * a) * (1 + b / c + a * b) * (1 + c / a + b * c) := by
  have le : a * b * c ≤ 1 := by
    by_contra! gt
    have lt : (a + b + c) ^ 3 < 3 ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    linarith [amgm ha hb hc]
  have sum : 3 * (a * b * c) ≤ a * b + b * c + c * a := by
    by_contra! gt
    have lt := pow_lt_pow_left₀ gt (by positivity) (by decide : 3 ≠ 0)
    linarith only [lt, mul_le_mul_of_nonneg_right le (sq_nonneg (a * b * c)),
      amgm (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha)]
  have e : (1 + a / b + c * a) * (1 + b / c + a * b) * (1 + c / a + b * c) =
      (4 - c) * (4 - a) * (4 - b) / (a * b * c) := by
    rw [← h]
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end Bariz.Turkey.JMO2014.P1
