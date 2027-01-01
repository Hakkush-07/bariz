module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 1990, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553552p3215950)

## Restatement

Suppose that the real numbers $x_1,\ldots,x_n$ sum to zero and
write $x_{n+1}=x_1$. Prove that for $n=3$ we have
$$
\sum_{i=1}^{n} x_i x_{i+1}\le0.
$$
For which integers $n\ge4$ does the inequality always hold?

## Solution

For $n=3$, squaring $x_1+x_2+x_3=0$ gives
$$
2(x_1x_2+x_2x_3+x_3x_1)=-(x_1^2+x_2^2+x_3^2)\le0.
$$
For $n=4$ the cyclic sum factors as
$$
(x_1+x_3)(x_2+x_4)=-(x_1+x_3)^2\le0.
$$
For every $n\ge5$ take $x_1=x_2=-1$, $x_4=2$ and all other entries
zero. Their sum is zero, but the only nonzero product is $x_1x_2=1$.
Thus among integers $n\ge4$, only $n=4$ works. $\square$
-/

namespace Bariz.Turkey.TST1990.P2

open Finset

private lemma truncate {n : ℕ} (hn : 4 ≤ n) (f : ℕ → ℝ) (hf : ∀ i ≥ 4, f i = 0) :
    ∑ i ∈ range n, f i = ∑ i ∈ range 4, f i :=
  (sum_subset (range_mono hn) fun i _ hi => hf i (not_lt.mp (mt mem_range.mpr hi))).symm

public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    (∀ x : ℕ → ℝ, ∑ i ∈ range n, x i = 0 →
      ∑ i ∈ range n, x i * x ((i + 1) % n) ≤ 0) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra! big
    let x (i : ℕ) : ℝ := if i ≤ 1 then -1 else if i = 3 then 2 else 0
    have tail (i : ℕ) (hi : 4 ≤ i) : x i = 0 := by
      simp [x, show ¬i ≤ 1 by omega, show i ≠ 3 by omega]
    have bad := h x (by
      rw [truncate big.le x tail]
      norm_num [sum_range_succ, x])
    rw [truncate big.le _ (fun i hi => by rw [tail i hi, zero_mul])] at bad
    norm_num [sum_range_succ, x, Nat.mod_eq_of_lt big,
      Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 2 < n by omega)] at bad
  · intro small x h
    rcases show n = 3 ∨ n = 4 by omega with rfl | rfl
    · norm_num [sum_range_succ] at h ⊢
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        congrArg (fun t => t ^ 2) h]
    · norm_num [sum_range_succ] at h ⊢
      nlinarith [sq_nonneg (x 0 + x 2), congrArg (fun t => (x 0 + x 2) * t) h]

end Bariz.Turkey.TST1990.P2
