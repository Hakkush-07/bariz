module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2009, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364546p2003335)

## Restatement

Prove that for all positive real numbers $a,b,c$,
$$
\frac{(b+c)(a^4-b^2c^2)}{ab+2bc+ca}+
\frac{(c+a)(b^4-c^2a^2)}{bc+2ca+ab}+
\frac{(a+b)(c^4-a^2b^2)}{ca+2ab+bc}\ge0.
$$

## Solution

Write $X_a=(b+c)(a^4-b^2c^2)$ and $Y_a=1/(ab+2bc+ca)$, and define
the other terms cyclically. If $a\ge b$ then $Y_a\ge Y_b$. Also
$$
X_a-X_b=ab(a^3-b^3)+c(a^4-b^4)+c^2(a^3-b^3)+c^3(a^2-b^2)\ge0.
$$
Thus the two triples are similarly ordered. By Chebyshev's inequality,
$$
3\sum_{\rm cyc}X_aY_a\ge
\bigg(\sum_{\rm cyc}X_a\bigg)\bigg(\sum_{\rm cyc}Y_a\bigg).
$$
But $\sum_{\rm cyc}X_a=\sum_{\rm cyc}ab(a+b)(a-b)^2\ge0$, as desired.
$\square$
-/

namespace Bariz.Turkey.MO2009.P5

private def X (a b c : ℝ) := (b + c) * (a ^ 4 - b ^ 2 * c ^ 2)
private noncomputable def Y (a b c : ℝ) := 1 / (a * b + 2 * b * c + c * a)

private lemma paired {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ (X a b c - X b c a) * (Y a b c - Y b c a) := by
  let p := (a * b + c ^ 2) * (a ^ 2 + a * b + b ^ 2) +
    c * (a + b) * (a ^ 2 + b ^ 2) + c ^ 3 * (a + b)
  have hp : 0 < p := by unfold p; positivity
  have first : X a b c - X b c a = (a - b) * p := by unfold X p; ring
  have second : Y a b c - Y b c a = (a - b) * c * Y a b c * Y b c a := by
    unfold Y
    field_simp
    ring
  rw [first, second, show (a - b) * p * ((a - b) * c * Y a b c * Y b c a) =
    (a - b) ^ 2 * p * c * Y a b c * Y b c a by ring]
  unfold Y
  positivity

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ (b + c) * (a ^ 4 - b ^ 2 * c ^ 2) / (a * b + 2 * b * c + c * a) +
      (c + a) * (b ^ 4 - c ^ 2 * a ^ 2) / (b * c + 2 * c * a + a * b) +
      (a + b) * (c ^ 4 - a ^ 2 * b ^ 2) / (c * a + 2 * a * b + b * c) := by
  have sx : 0 ≤ X a b c + X b c a + X c a b := by
    have h : 0 ≤ a * b * (a + b) * (a - b) ^ 2 + b * c * (b + c) * (b - c) ^ 2 +
      c * a * (c + a) * (c - a) ^ 2 := by positivity
    unfold X
    linarith only [h]
  have sy : 0 ≤ Y a b c + Y b c a + Y c a b := by unfold Y; positivity
  suffices 0 ≤ X a b c * Y a b c + X b c a * Y b c a + X c a b * Y c a b by
    simpa only [X, Y, ← mul_div_assoc, mul_one] using this
  linarith only [mul_nonneg sx sy, paired ha hb hc, paired hb hc ha, paired hc ha hb]

end Bariz.Turkey.MO2009.P5
