module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Turkey EGMO Team Selection Test 2016, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1248657p6419988)

## Restatement

Let $a_1,a_2,\ldots$ be a sequence of zeros and ones such that for every
$k>2016$,
$$
a_k=0\quad\Longleftrightarrow\quad a_{k-1}+\cdots+a_{k-2016}>23.
$$
Prove that there exist positive integers $N,T$ such that $a_{k+T}=a_k$ for
all $k>N$.

## Solution

In fact we can take $T=2017$. If the sequence is eventually constant, this is
clear. Otherwise choose $k>2016$ with $a_k\ne a_{k+1}$.

Consider the block of $2017$ terms ending at $a_k$. If $a_k=1$, the first
$2016$ terms have sum at most $23$, whereas the last $2016$ have sum at
least $24$ since $a_{k+1}=0$. Thus the whole block has sum $24$.
If $a_k=0$, the first $2016$ terms have sum at least $24$ and the last
$2016$ have sum at most $23$. Again the block has sum $24$.

Whenever a block of $2017$ terms has sum $24$, the rule makes the next term
equal to the first term of the block. Sliding the block one place to the right
therefore preserves the sum. Repetition gives the desired periodicity. $\square$

## Formalization

We use an arbitrary block length $d+1$ and threshold $h$. Index zero is unused.
-/

namespace Bariz.Turkey.GTST2016.P5

open Finset

@[expose] public def window (a : ℕ → ℕ) (d r : ℕ) := ∑ i ∈ range d, a (r + 1 + i)

private lemma last (a : ℕ → ℕ) (d r : ℕ) :
    window a (d + 1) r = window a d r + a (r + 1 + d) := by
  unfold window
  rw [sum_range_succ]

private lemma first (a : ℕ → ℕ) (d r : ℕ) :
    window a (d + 1) r = window a d (r + 1) + a (r + 1) := by
  unfold window
  rw [sum_range_succ']
  rw [Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  omega

public theorem periodic (a : ℕ → ℕ) (d h : ℕ) (bit : ∀ i, 0 < i → a i ≤ 1)
    (rule : ∀ r, a (r + 1 + d) = 0 ↔ h < window a d r) :
    ∃ N : ℕ, 0 < N ∧ ∀ k > N, a (k + (d + 1)) = a k := by
  by_cases change : ∃ r, a (r + 1 + d) ≠ a (r + 1 + 1 + d)
  · obtain ⟨r, hr⟩ := change
    have start : window a (d + 1) r = h + 1 := by
      have b := bit (r + 1 + d) (by omega)
      have c := bit (r + 1) (by omega)
      have next := bit (r + 1 + 1 + d) (by omega)
      have e := last a d r
      have f := first a d r
      have x := rule r
      have y := rule (r + 1)
      omega
    have slide (t : ℕ) (ht : window a (d + 1) t = h + 1) :
        a (t + 1 + 1 + d) = a (t + 1) ∧ window a (d + 1) (t + 1) = h + 1 := by
      have b := bit (t + 1 + 1 + d) (by omega)
      have c := bit (t + 1) (by omega)
      have e := first a d t
      have f := last a d (t + 1)
      have x := rule (t + 1)
      omega
    have stable (t : ℕ) (ht : r ≤ t) : window a (d + 1) t = h + 1 := by
      induction ht with
      | refl => exact start
      | step _ ih => exact (slide _ ih).2
    refine ⟨r + 1, by omega, ?_⟩
    rintro (_ | t) ht
    · omega
    rw [show t.succ + (d + 1) = t + 1 + 1 + d by omega]
    exact (slide t (stable _ (by omega))).1
  · refine ⟨d + 1, by omega, fun k hk => ?_⟩
    have fixed (j : ℕ) : a (k + j) = a k := by
      induction j with
      | zero => simp
      | succ j ih =>
        have e : a (k + j) = a (k + (j + 1)) := by
          by_contra hne
          apply change
          refine ⟨k + j - d - 1, ?_⟩
          rw [show k + j - d - 1 + 1 + d = k + j by omega,
            show k + j - d - 1 + 1 + 1 + d = k + (j + 1) by omega]
          exact hne
        exact e.symm.trans ih
    exact fixed _

public theorem solution (a : ℕ → ℕ) (bit : ∀ i, 0 < i → a i ≤ 1)
    (rule : ∀ r, a (r + 1 + 2016) = 0 ↔ 23 < window a 2016 r) :
    ∃ N T : ℕ, 0 < N ∧ 0 < T ∧ ∀ k > N, a (k + T) = a k := by
  obtain ⟨N, pos, per⟩ := periodic a 2016 23 bit rule
  exact ⟨N, 2017, pos, by decide, per⟩

end Bariz.Turkey.GTST2016.P5
