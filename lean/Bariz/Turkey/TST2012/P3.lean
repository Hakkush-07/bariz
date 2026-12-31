module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2012, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471782p2641332)

## Restatement

Let $a,b,c$ be positive real numbers with $ab+bc+ca\le1$. Prove that
$$
a+b+c+\sqrt3\ge8abc
\left(\frac1{a^2+1}+\frac1{b^2+1}+\frac1{c^2+1}\right).
$$

## Solution

Put $p=a+b+c$, $q=ab+bc+ca$ and $r=abc$. By AM–GM,
$pq\ge9r$ and $q^3\ge27r^2$. Since $q\le1$, the latter gives
$9r\le\sqrt3\,q$.

Now $a^2+1\ge a^2+q=(a+b)(a+c)$, and similarly for $b,c$. Thus
$$
8r\sum_{\rm cyc}\frac1{a^2+1}
\le\frac{16rp}{(a+b)(b+c)(c+a)}
=\frac{16rp}{pq-r}
\le\frac{18r}{q}
\le p+\sqrt3.
$$
Here the penultimate inequality follows from $pq-r\ge8pq/9$. $\square$
-/

namespace Bariz.Turkey.TST2012.P3

private lemma bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b + b * c + c * a ≤ 1) :
    9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) ∧
    9 * (a * b * c) ≤ √3 * (a * b + b * c + c * a) := by
  constructor
  · linarith only [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)),
      mul_nonneg hc.le (sq_nonneg (a - b))]
  · have amgm {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
        27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
      have aux : 0 ≤ (x - y) ^ 2 * (x + y + 7 * z) +
          (y - z) ^ 2 * (y + z + 7 * x) + (z - x) ^ 2 * (z + x + 7 * y) := by positivity
      linarith only [aux]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow (√3), Real.sq_sqrt (by positivity)]
    linarith only [amgm (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha),
      mul_le_mul_of_nonneg_right h (sq_nonneg (a * b + b * c + c * a))]

private lemma estimate {p q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hpq : 9 * r ≤ p * q) (hs : 9 * r ≤ √3 * q) :
    16 * r * p / (p * q - r) ≤ p + √3 := by
  calc
    _ ≤ 18 * r / q := by
      rw [div_le_div_iff₀ (by linarith) hq]
      linarith only [mul_le_mul_of_nonneg_right hpq hr.le]
    _ ≤ _ := by rw [div_le_iff₀ hq]; linarith

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b + b * c + c * a ≤ 1) :
    8 * a * b * c * (1 / (a ^ 2 + 1) + 1 / (b ^ 2 + 1) + 1 / (c ^ 2 + 1)) ≤
      a + b + c + √3 := by
  obtain ⟨hpq, hs⟩ := bounds ha hb hc h
  calc
    _ ≤ 8 * a * b * c * (1 / ((a + b) * (c + a)) + 1 / ((a + b) * (b + c)) +
        1 / ((b + c) * (c + a))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
      all_goals exact one_div_le_one_div_of_le (by positivity) (by linarith only [h])
    _ = 16 * (a * b * c) * (a + b + c) /
        ((a + b + c) * (a * b + b * c + c * a) - a * b * c) := by
      rw [show (a + b + c) * (a * b + b * c + c * a) - a * b * c =
        (a + b) * (b + c) * (c + a) by ring]
      field_simp
      ring
    _ ≤ _ := estimate (by positivity) (by positivity) hpq hs

end Bariz.Turkey.TST2012.P3
