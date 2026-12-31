module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Akdeniz University Mathematical Olympiad 2011, High School 1, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192107p5819015)

## Restatement

For every positive integer $n$, let $I_n=\{k/n:k=0,1,2,\ldots\}$.

a) Prove that for every $n$ there is a point of $I_n$ at distance less
than $1/(2n)$ from $\sqrt2$.

b) Prove that for some $n$ there is a point of $I_n$ at distance less
than $1/(2011n)$ from $\sqrt2$.

## Solution

**a)** Take $k$ to be the nearest integer to $n\sqrt2$. Then
$|n\sqrt2-k|<1/2$, since $n\sqrt2$ is irrational and therefore cannot be
halfway between two integers. Dividing by $n$ gives the result.

**b)** To get a better approximation, take the eighth power of $1+\sqrt2$.
We get $577+408\sqrt2$. Multiplying by $3+2\sqrt2$ gives
$3363+2378\sqrt2$. Since $3363^2-2\cdot2378^2=1$,
$$
3363-2378\sqrt2=\frac1{3363+2378\sqrt2}<\frac1{2011}.
$$
Thus $n=2378$ and $k=3363$ work. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P1_5

private lemma scale {n k : ℕ} {c : ℝ} (hn : 0 < n)
    (h : |Real.sqrt 2 * n - k| < 1 / c) :
    |Real.sqrt 2 - k / (n : ℝ)| < 1 / (c * n) := by
  have pos : 0 < (n : ℝ) := by positivity
  rw [show Real.sqrt 2 - k / (n : ℝ) = (Real.sqrt 2 * n - k) / n by field_simp,
    abs_div, abs_of_pos pos, ← div_div]
  exact div_lt_div_of_pos_right h pos

private lemma nearest (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, |Real.sqrt 2 - k / (n : ℝ)| < 1 / (2 * n) := by
  let x := Real.sqrt 2 * n
  let m := ⌊x⌋₊
  have floor : (m : ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have ceil : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have half : x ≠ (m : ℝ) + 1 / 2 := by
    intro e
    have irr := irrational_sqrt_two.mul_natCast
      (show 2 * n ≠ 0 from Nat.mul_ne_zero (by decide) hn.ne')
    apply irr.ne_nat (2 * m + 1)
    unfold x at e
    push_cast
    linarith
  rcases lt_or_gt_of_ne half with lt | gt
  · refine ⟨m, scale hn ?_⟩
    change |x - (m : ℝ)| < 1 / 2
    rw [abs_of_nonneg (sub_nonneg.mpr floor)]
    linarith
  · refine ⟨m + 1, scale hn ?_⟩
    change |x - (↑(m + 1) : ℝ)| < 1 / 2
    push_cast
    rw [abs_of_neg (sub_neg.mpr ceil)]
    linarith

public theorem solution :
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, |Real.sqrt 2 - k / (n : ℝ)| < 1 / (2 * n)) ∧
    (∃ n k : ℕ, 0 < n ∧ |Real.sqrt 2 - k / (n : ℝ)| < 1 / (2011 * n)) := by
  refine ⟨nearest, 2378, 3363, by decide, scale (by decide) ?_⟩
  push_cast
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e : (3363 - Real.sqrt 2 * 2378) * (3363 + Real.sqrt 2 * 2378) = 1 := by
    linarith
  have pos : 0 < 3363 + Real.sqrt 2 * 2378 := by positivity
  rw [abs_sub_comm, (eq_div_iff pos.ne').mpr e, abs_of_pos (by positivity)]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.sqrt_nonneg 2])

end Bariz.Turkey.Akdeniz2011.P1_5
