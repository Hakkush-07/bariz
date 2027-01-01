module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Team Selection Test 2011, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h401343p2234877)

## Restatement

Let $a,b,c$ be positive real numbers satisfying $a^2+b^2+c^2\ge3$.
Prove that
$$
\frac{(a+1)(b+2)}{(b+1)(b+5)}
+\frac{(b+1)(c+2)}{(c+1)(c+5)}
+\frac{(c+1)(a+2)}{(a+1)(a+5)}\ge\frac32.
$$

## Solution

Since $4(b+2)^2-3(b+1)(b+5)=(b-1)^2$, the first term is at least
$\frac34\frac{a+1}{b+2}$. By Cauchy–Schwarz,
$$
\sum_{\rm cyc}\frac{a+1}{b+2}\ge
\frac{(a+b+c+3)^2}{\sum_{\rm cyc}(a+1)(b+2)}\ge2.
$$
Indeed, the numerator minus twice the denominator is $a^2+b^2+c^2-3$.
Multiplying by $3/4$ finishes the proof. $\square$
-/

namespace Bariz.Turkey.TST2011.P5

private noncomputable def term (a b : ℝ) := (a + 1) * (b + 2) / ((b + 1) * (b + 5))

private lemma estimate {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    3 * (a + 1) * (s - (b + 2)) ≤ s ^ 2 * term a b := by
  have h : 3 / 4 * ((a + 1) / (b + 2)) ≤ term a b := by
    unfold term
    field_simp
    linarith only [sq_nonneg (b - 1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg s))
  field_simp
  linarith only [sq_nonneg (s - 2 * (b + 2))]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 3 ≤ a ^ 2 + b ^ 2 + c ^ 2) :
    3 / 2 ≤ (a + 1) * (b + 2) / ((b + 1) * (b + 5)) +
      (b + 1) * (c + 2) / ((c + 1) * (c + 5)) +
      (c + 1) * (a + 2) / ((a + 1) * (a + 5)) := by
  let s := a + b + c + 3
  change 3 / 2 ≤ term a b + term b c + term c a
  apply le_of_mul_le_mul_left _ (show 0 < s ^ 2 by unfold s; positivity)
  linarith only [h, estimate (s := s) ha hb, estimate (s := s) hb hc, estimate (s := s) hc ha]

end Bariz.Turkey.TST2011.P5
