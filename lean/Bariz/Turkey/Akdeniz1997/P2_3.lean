module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 2, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191673p5815283)

## Restatement

A sequence of real numbers satisfies $x_1=0$ and
$$
x_{n+1}=5x_n+\sqrt{24x_n^2+1}
$$
for every $n\ge1$. Prove that $x_k$ is a positive integer for every $k\ge2$.

## Solution

Write $y_n=\sqrt{24x_n^2+1}$. We have $x_1=0$, $y_1=1$.
Since $y_n^2-24x_n^2=1$, we get
$$
(24x_n+5y_n)^2-24(5x_n+y_n)^2=1.
$$
Thus $x_{n+1}=5x_n+y_n$ and $y_{n+1}=24x_n+5y_n$.
Starting with $(x_2,y_2)=(1,5)$, both are positive integers for every
$n\ge2$ by induction. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P2_3

private lemma next_pair (a b : ℕ) (h : (b : ℝ) ^ 2 = 24 * (a : ℝ) ^ 2 + 1) :
    (↑(24 * a + 5 * b) : ℝ) ^ 2 = 24 * (↑(5 * a + b) : ℝ) ^ 2 + 1 := by
  push_cast
  linarith

public theorem solution (x : ℕ → ℝ) (first : x 1 = 0)
    (step : ∀ n, 1 ≤ n → x (n + 1) = 5 * x n + Real.sqrt (24 * x n ^ 2 + 1))
    (k : ℕ) (hk : 2 ≤ k) : ∃ m : ℕ, 0 < m ∧ x k = m := by
  have pair (n : ℕ) (hn : 1 ≤ n) :
      ∃ a b : ℕ, x n = a ∧ 0 < b ∧ (b : ℝ) ^ 2 = 24 * (a : ℝ) ^ 2 + 1 := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨0, 1, by simpa using first, by decide, by simp⟩
    | succ n hn ih =>
      obtain ⟨a, b, ha, hb, e⟩ := ih
      refine ⟨5 * a + b, 24 * a + 5 * b, ?_, by omega, next_pair a b e⟩
      rw [step n hn, ha, ← e, Real.sqrt_sq (Nat.cast_nonneg b)]
      push_cast
      rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a, b, ha, hb, e⟩ := pair n (by omega)
  refine ⟨5 * a + b, by omega, ?_⟩
  rw [step n (by omega), ha, ← e, Real.sqrt_sq (Nat.cast_nonneg b)]
  push_cast
  rfl

end Bariz.Turkey.Akdeniz1997.P2_3
