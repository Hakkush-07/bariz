module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2014, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580320p3426170)

## Restatement

Let $a,b,c$ be nonnegative real numbers satisfying $a^2+b^2+c^2=1$.
Prove that
$$
\sqrt{a+b}+\sqrt{a+c}+\sqrt{b+c}\ge 5abc+2.
$$

## Solution

Suppose without loss of generality that $a$ is the largest of the three
numbers. Then $(a+b)(a+c)\ge a^2+b^2+c^2=1$, so by AM–GM
$$
\sqrt{a+b}+\sqrt{a+c}\ge2.
$$
To bound the remaining term, note that $a^2+2bc\le1$. Applying AM–GM to
$a^2,2bc$ and to $a^2,bc,bc$ gives
$$
a^2bc\le\frac18,\qquad a^2b^2c^2\le\frac1{27}.
$$
Consequently
$$
(5abc)^4=625(a^2bc)(a^2b^2c^2)bc\le\frac{625}{216}bc
\le4bc\le(b+c)^2.
$$
Thus $\sqrt{b+c}\ge5abc$, as desired. $\square$
-/

namespace Bariz.Turkey.TST2014.P6

open Real

private lemma product_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + 2 * y ≤ 1) :
    625 * (x * y) * (x * y ^ 2) ≤ 4 := by
  have two : x * y ≤ 1 / 8 := by nlinarith [sq_nonneg (x - 2 * y)]
  have three : x * y ^ 2 ≤ 1 / 27 := by
    linarith only [pow_le_pow_left₀ (by positivity) h 3,
      show 0 ≤ (x - y) ^ 2 * (x + 8 * y) by positivity]
  linarith only [mul_le_mul two three (by positivity) (by positivity)]

private lemma largest {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ab : b ≤ a) (ac : c ≤ a) :
    5 * a * b * c + 2 ≤ √(a + b) + √(a + c) + √(b + c) := by
  have pair : 1 ≤ √(a + b) * √(a + c) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    nlinarith
  have first : 2 ≤ √(a + b) + √(a + c) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [pair, sq_nonneg (√(a + b) - √(a + c))]
  have last : 5 * a * b * c ≤ √(b + c) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    have hxy := product_bound (sq_nonneg a) (mul_nonneg hb hc)
      (by linarith [sq_nonneg (b - c)])
    linarith only [mul_le_mul_of_nonneg_right hxy (mul_nonneg hb hc), sq_nonneg (b - c)]
  linarith only [first, last]

public theorem solution {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    5 * a * b * c + 2 ≤ √(a + b) + √(a + c) + √(b + c) := by
  rcases le_total b a with ab | ba
  · rcases le_total c a with ac | ca
    · exact largest ha hb hc h ab ac
    · simpa only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        largest hc ha hb (by linarith) ca (ab.trans ca)
  · rcases le_total c b with bc | cb
    · simpa only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        largest hb ha hc (by linarith) ba bc
    · simpa only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        largest hc ha hb (by linarith) (ba.trans cb) cb

end Bariz.Turkey.TST2014.P6
