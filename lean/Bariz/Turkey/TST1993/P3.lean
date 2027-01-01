module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1993, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h416875p2348803)

## Restatement

Let $b_1>0$ and $b_n\ge0$ for $n\ge2$. Suppose that for every $n\ge1$,
$$
b_{n+1}^2\ge\sum_{i=1}^n\frac{b_i^2}{i^3}.
$$
Prove that for some positive integer $K$,
$$
\sum_{n=1}^K\frac{b_{n+1}}{b_1+\cdots+b_n}\ge\frac{1993}{1000}.
$$

## Solution

Put $S_n=b_1+\cdots+b_n$. By Cauchy–Schwarz,
$$
S_n^2\le\left(\sum_{i=1}^n i^3\right)
\left(\sum_{i=1}^n\frac{b_i^2}{i^3}\right)
\le\left(\frac{n(n+1)}2b_{n+1}\right)^2.
$$
The sum of cubes formula follows by subtracting consecutive squares
of triangular numbers. Since $S_n>0$, we obtain
$$
\frac{b_{n+1}}{S_n}\ge\frac{2}{n(n+1)}=\frac2n-\frac2{n+1}.
$$
Summing up to $K=285$ gives at least $2-2/286>1993/1000$. $\square$
-/

namespace Bariz.Turkey.TST1993.P3

open Finset

private lemma cubes (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ 3 = ((n : ℝ) * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

public theorem solution (b : ℕ → ℝ) (first : 0 < b 1) (pos : ∀ i ≥ 1, 0 ≤ b i)
    (step : ∀ n ≥ 1, (∑ i ∈ range n, b (i + 1) ^ 2 / ((i : ℝ) + 1) ^ 3) ≤ b (n + 1) ^ 2) :
    ∃ K : ℕ, 0 < K ∧
      1993 / 1000 ≤ ∑ i ∈ range K, b (i + 2) / ∑ j ∈ range (i + 1), b (j + 1) := by
  let S (n) := ∑ j ∈ range n, b (j + 1)
  have bound (n : ℕ) (hn : 1 ≤ n) :
      2 / (n : ℝ) - 2 / (n + 1 : ℝ) ≤ b (n + 1) / S n := by
    have sp : 0 < S n := sum_pos' (fun i _ => pos _ (by omega)) ⟨0, mem_range.mpr hn, first⟩
    have cs := (sq_sum_div_le_sum_sq_div (range n) (fun i => b (i + 1))
      (g := fun i => ((i : ℝ) + 1) ^ 3) (by intros; positivity)).trans (step n hn)
    rw [cubes, div_le_iff₀ (by positivity)] at cs
    have bp := pos (n + 1) (by omega)
    have e : S n ≤ b (n + 1) * (n * (n + 1 : ℝ) / 2) := by
      apply (sq_le_sq₀ sp.le (by positivity)).mp
      rw [mul_pow]
      exact cs
    field_simp
    linarith only [e]
  let t (i : ℕ) := 2 / ((i : ℝ) + 1)
  refine ⟨285, by decide, ?_⟩
  calc
    _ ≤ t 0 - t 285 := by norm_num [t]
    _ = ∑ i ∈ range 285, (t i - t (i + 1)) := (sum_range_sub' t 285).symm
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa only [t, S, Nat.cast_succ] using bound (i + 1) (by omega)

end Bariz.Turkey.TST1993.P3
