module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2024, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3319001p30687815)

## Restatement

Two real sequences start with $a_0=40$, $b_0=41$ and satisfy
$$
a_{n+1}=a_n+\frac1{b_n},\qquad b_{n+1}=b_n+\frac1{a_n}
$$
for all $n\ge 0$. Find the least positive integer $k$ for which $a_k>80$.

## Solution

**Answer.** $2460$.

Both sequences stay positive. Since
$$
a_{n+1}b_n=a_nb_n+1=a_nb_{n+1},
$$
the ratio $a_n/b_n$ stays equal to $40/41$. Thus $a_n>80$ if and only if
$p_n=a_nb_n>80\cdot82=6560$.

Multiplication of the recurrences gives
$$
p_{n+1}=p_n+2+\frac1{p_n}.
$$
As $p_n\ge p_0=1640$, summing the increments gives, for $n>0$,
$$
1640+2n<p_n\le 1640+\left(2+\frac1{1640}\right)n.
$$
At $n=2460$ the lower bound is $6560$, while for $n\le2459$ the upper
bound is at most $6558+2459/1640<6560$. This proves the claim. $\square$
-/

namespace Bariz.Turkey.JTST2024.P6

/-- Track the invariant ratio and bound the accumulated error in the product. -/
lemma estimates (a b : ℕ → ℝ) (a₀ : a 0 = 40) (b₀ : b 0 = 41)
    (ha : ∀ n, a (n + 1) = a n + 1 / b n) (hb : ∀ n, b (n + 1) = b n + 1 / a n)
    (n : ℕ) :
    0 < a n ∧ 0 < b n ∧ 41 * a n = 40 * b n ∧
    1640 + 2 * n ≤ a n * b n ∧ (0 < n → 1640 + 2 * n < a n * b n) ∧
    a n * b n ≤ 1640 + (2 + 1 / 1640) * n := by
  induction n with
  | zero => norm_num [a₀, b₀]
  | succ n ih =>
    obtain ⟨pa, pb, ratio, lo, _, hi⟩ := ih
    have step : a (n + 1) * b (n + 1) = a n * b n + 2 + 1 / (a n * b n) := by
      rw [ha, hb]
      field_simp
      ring
    have inc := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1640)
      (show 1640 ≤ a n * b n by linarith)
    have strict : 1640 + 2 * (↑(n + 1) : ℝ) < a (n + 1) * b (n + 1) := by
      push_cast
      linarith [show 0 < 1 / (a n * b n) by positivity]
    refine ⟨by rw [ha]; positivity, by rw [hb]; positivity, ?_, strict.le, fun _ => strict, ?_⟩
    · rw [ha, hb, mul_add, mul_add, ratio]
      congr 1
      field_simp
      linarith
    · push_cast
      linarith

public theorem solution (a b : ℕ → ℝ) (a₀ : a 0 = 40) (b₀ : b 0 = 41)
    (ha : ∀ n, a (n + 1) = a n + 1 / b n) (hb : ∀ n, b (n + 1) = b n + 1 / a n) :
    IsLeast {k : ℕ | 0 < k ∧ 80 < a k} 2460 := by
  constructor
  · obtain ⟨pa, pb, ratio, _, lo, _⟩ := estimates a b a₀ b₀ ha hb 2460
    refine ⟨by decide, ?_⟩
    by_contra! h
    have smaller := mul_le_mul h (show b 2460 ≤ 82 by linarith) pb.le (by norm_num)
    norm_num at smaller
    have large := lo (by decide)
    norm_num at large
    linarith
  · rintro k ⟨_, hk⟩
    obtain ⟨_, _, ratio, _, _, hi⟩ := estimates a b a₀ b₀ ha hb k
    have bigger := mul_lt_mul_of_pos_right hk (show 0 < b k by linarith)
    by_contra! h
    have small : (k : ℝ) ≤ 2459 := by exact_mod_cast (show k ≤ 2459 by omega)
    linarith

end Bariz.Turkey.JTST2024.P6
