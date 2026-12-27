module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Junior Balkan Mathematical Olympiad 2025, Problem 1

Proposed by Hakan Karakuş, Türkiye.
[Problem on AoPS](https://artofproblemsolving.com/community/c6h3598617p35193254)

For all positive real numbers $a,b,c$, prove that
$$
\frac{(a^2+bc)^2}{b+c}+\frac{(b^2+ca)^2}{c+a}+\frac{(c^2+ab)^2}{a+b}
\ge \frac{2abc(a+b+c)^2}{ab+bc+ca}.
$$

## Solution

Write $s=a+b+c$ and $q=ab+bc+ca$. We use Cauchy–Schwarz in Engel's form three times.
First, the expressions being squared on the left sum to $s^2-q$, and the denominators
sum to $2s$. Thus
$$
\sum_{\rm cyc}\frac{(a^2+bc)^2}{b+c} \ge \frac{(s^2-q)^2}{2s}.
$$
Next, using denominators $1,1,1$ gives $a^2+b^2+c^2 \ge s^2/3$.
Since $a^2+b^2+c^2=s^2-2q$, we have $q\le s^2/3$. Hence
$$
\frac{(s^2-q)^2}{2s} \ge \frac{(2s^2/3)^2}{2s} = \frac{2s^3}{9}.
$$
Finally, using numerators $1,1,1$ gives
$q/(abc) = 1/a+1/b+1/c \ge 9/s$. It follows that $2s^3/9 \ge 2abc\,s^2/q$.
-/

namespace Bariz.International.JBMO2025.P1

/-- Cauchy–Schwarz in Engel's form for three terms. Only the denominators need to be positive. -/
lemma cauchy_three (x y z : ℝ) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (x + y + z) ^ 2 / (u + v + w) ≤ x ^ 2 / u + y ^ 2 / v + z ^ 2 / w := by
  have pos : ∀ i ∈ Finset.univ, 0 < ![u, v, w] i := by
    intro i _
    fin_cases i <;> assumption
  simpa [Fin.sum_univ_three] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ ![x, y, z] pos

lemma pair_products_le (a b c : ℝ) :
    a * b + b * c + c * a ≤ (a + b + c) ^ 2 / 3 := by
  have squares := cauchy_three a b c zero_lt_one zero_lt_one zero_lt_one
  norm_num at squares
  linarith

lemma sum_times_pair_products {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
  have reciprocals := cauchy_three 1 1 1 ha hb hc
  field_simp at reciprocals
  linarith only [reciprocals]

public theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a ^ 2 + b * c) ^ 2 / (b + c) + (b ^ 2 + c * a) ^ 2 / (c + a) +
      (c ^ 2 + a * b) ^ 2 / (a + b) ≥
    2 * a * b * c * (a + b + c) ^ 2 / (a * b + b * c + c * a) := by
  let s := a + b + c
  let q := a * b + b * c + c * a
  have hs : 0 < s := by positivity
  have hq : 0 < q := by positivity
  have lower : 2 * s ^ 2 / 3 ≤ s ^ 2 - q := by
    linarith only [show q ≤ s ^ 2 / 3 from pair_products_le a b c]
  calc
    _ ≥ ((a ^ 2 + b * c) + (b ^ 2 + c * a) + (c ^ 2 + a * b)) ^ 2 /
          ((b + c) + (c + a) + (a + b)) :=
        cauchy_three _ _ _ (add_pos hb hc) (add_pos hc ha) (add_pos ha hb)
    _ = (s ^ 2 - q) ^ 2 / (2 * s) := by
        unfold s q
        ring
    _ ≥ (2 * s ^ 2 / 3) ^ 2 / (2 * s) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) lower 2) (by positivity)
    _ = 2 * s ^ 3 / 9 := by
        field_simp
        ring
    _ ≥ 2 * a * b * c * s ^ 2 / q := by
        have bound : 9 * (a * b * c) ≤ s * q := sum_times_pair_products ha hb hc
        apply (div_le_div_iff₀ hq (by norm_num : (0 : ℝ) < 9)).mpr
        linarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg s)]

end Bariz.International.JBMO2025.P1
