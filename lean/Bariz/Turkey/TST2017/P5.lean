module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2017, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455842p8375615)

## Restatement

Let $a,b,c$ be positive real numbers with $a+b+c=3$. Prove that
$$
a^3b+b^3c+c^3a+9\ge 4(ab+bc+ca).
$$

## Solution

By AM–GM, $a^3b+b+b\ge3ab$. Summing cyclically gives
$$
a^3b+b^3c+c^3a+6\ge3(ab+bc+ca).
$$
It remains to add $3\ge ab+bc+ca$, which follows from
$(a+b+c)^2\ge3(ab+bc+ca)$. Equality holds at $a=b=c=1$. $\square$

## Formalization

The same argument works for any positive integer exponent $k$, since
$a^kb+(k-1)b\ge kab$ by Bernoulli’s inequality. The constants $9$ and $4$
then become $3k$ and $k+1$.
-/

namespace Bariz.Turkey.TST2017.P5

public theorem cyclic_power (k : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 3) :
    (k + 1 : ℝ) * (a * b + b * c + c * a) ≤ a ^ k * b + b ^ k * c + c ^ k * a + 3 * k := by
  have h : a * b + b * c + c * a ≤ 3 := by
    have hsq : (a + b + c) ^ 2 = (3 : ℝ) ^ 2 := by rw [hs]
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have term {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (1 + k * (x - 1)) * y ≤ x ^ k * y :=
    mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow (by linarith) k) hy.le
  linarith [term ha hb, term hb hc, term hc ha, congrArg (fun t => (k : ℝ) * t) hs]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 3) :
    4 * (a * b + b * c + c * a) ≤ a ^ 3 * b + b ^ 3 * c + c ^ 3 * a + 9 := by
  have h := cyclic_power 3 ha hb hc hs
  norm_num at h
  exact h

end Bariz.Turkey.TST2017.P5
