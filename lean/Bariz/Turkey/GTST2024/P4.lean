module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Linarith

/-!
# Turkey EGMO Team Selection Test 2024, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3254483p29882965)

## Restatement

Let $a_1,a_2,\ldots$ be a strictly increasing sequence of real numbers satisfying
$$
a_n(a_n-2a_{n-1})+a_{n-1}(a_{n-1}-2a_{n-2})\ge 0
$$
for all $n\ge 3$. Prove that $a_n\ge a_1+\cdots+a_{n-1}$ for all $n\ge 2$.

## Solution

Put $S_k=a_1+\cdots+a_k$. We prove the claim by strong induction. It is clear for
$n=2$. Suppose $n\ge 3$. We have to show that $a_n-a_{n-1}\ge S_{n-2}$, which
is immediate if $S_{n-2}\le 0$.

Otherwise, by induction $a_{n-1}\ge S_{n-2}$ and $2a_{n-2}\ge S_{n-2}$. The latter
follows from $a_{n-2}\ge S_{n-3}$ for $n\ge 4$ and from $a_1>0$ for $n=3$.
Rearranging the given inequality, we get
$$
(a_n-a_{n-1})^2\ge 2a_{n-2}a_{n-1}\ge S_{n-2}^2.
$$
Since the sequence is increasing, this finishes the induction. $\square$
-/

namespace Bariz.Turkey.GTST2024.P4

open Finset

/-- Indices start at zero. In fact, nondecreasing sequences suffice. -/
public theorem prefix_bound (a : ℕ → ℝ) (mono : Monotone a)
    (h : ∀ n, 0 ≤ a (n + 2) * (a (n + 2) - 2 * a (n + 1)) +
        a (n + 1) * (a (n + 1) - 2 * a n)) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, a i ≤ a k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simpa using mono (show 0 ≤ 1 by decide)
    | n + 2 =>
      rw [sum_range_succ]
      let s := ∑ i ∈ range (n + 1), a i
      have gap := mono (show n + 1 ≤ n + 2 by omega)
      change s + _ ≤ _
      rcases le_or_gt s 0 with hs | hs
      · linarith
      have h₁ : s ≤ a (n + 1) := ih _ (by omega) (by omega)
      have h₂ : s ≤ 2 * a n := by
        cases n with
        | zero => simp [s] at hs ⊢; linarith
        | succ m =>
          unfold s
          rw [sum_range_succ]
          linarith [ih (m + 1) (by omega) (by omega)]
      have prod := mul_le_mul h₁ h₂ hs.le (hs.le.trans h₁)
      by_contra! small
      nlinarith [h n, mul_pos (show 0 < s + a (n + 1) - a (n + 2) by linarith)
        (show 0 < s + a (n + 2) - a (n + 1) by linarith)]

public theorem solution (a : ℕ → ℝ) (increasing : StrictMono a)
    (h : ∀ n, 0 ≤ a (n + 2) * (a (n + 2) - 2 * a (n + 1)) +
        a (n + 1) * (a (n + 1) - 2 * a n)) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, a i ≤ a k :=
  prefix_bound a increasing.monotone h k hk

end Bariz.Turkey.GTST2024.P4
