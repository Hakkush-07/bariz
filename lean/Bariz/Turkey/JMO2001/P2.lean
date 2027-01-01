module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey Junior Mathematical Olympiad 2001, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517025p2908485)

## Restatement

Let $N>1$ be an integer. The sum of the remainders when $N$ is divided
by all positive integers less than $N$ is less than $N$. Find $N$.

## Solution

The answers are $2,3,4,5,6$. For $N\ge12$ put $m=\lfloor N/2\rfloor$.
The four divisors $m+1,\ldots,m+4$ all give quotient $1$, so their
remainders alone add up to
$$
4N-4m-10\ge 2N-10>N.
$$
For $N=2,3,\ldots,11$ the sums are respectively
$0,1,1,4,3,8,8,12,13,22$. $\square$
-/

namespace Bariz.Turkey.JMO2001.P2

open Finset

public def total (N : ℕ) := ∑ i ∈ range (N - 1), N % (i + 1)

private lemma large (N : ℕ) (h : 12 ≤ N) : N ≤ total N := by
  let m := N / 2
  have sub : (range 4).image (fun i ↦ m + i) ⊆ range (N - 1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    exact mem_range.mpr (by unfold m; omega)
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image (fun _ _ _ _ e ↦ Nat.add_left_cancel e)]
  have rem (i : ℕ) (hi : i < 4) : N % (m + i + 1) = N - (m + i + 1) := by
    unfold m
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero, rem 0 (by decide), rem 1 (by decide), rem 2 (by decide), rem 3 (by decide)]
  unfold m
  omega

public theorem solution {N : ℕ} (h : 1 < N) : total N < N ↔ N ≤ 6 := by
  by_cases h' : 12 ≤ N
  · have := large N h'
    omega
  have check : ∀ n : Fin 12, 1 < n.val → (total n.val < n.val ↔ n.val ≤ 6) := by
    decide +kernel
  exact check ⟨N, by omega⟩ h

end Bariz.Turkey.JMO2001.P2
