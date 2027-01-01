module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Turkey Junior Mathematical Olympiad 2003, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517345p2910499)

## Restatement

Among the positive integers $m,m+1,\ldots,m+n$, only the first and last
have decimal digit sum divisible by $8$. Find the greatest possible $n$.

## Solution

The answer is $15$. Write $m=10a+b$ with $0\le b\le9$.
Each of the blocks
$$
10a+2,\ldots,10a+9\quad\text{and}\quad10a+10,\ldots,10a+17
$$
has eight consecutive digit sums, so each contains a number with digit
sum divisible by $8$. If $b<2$, use the first block. Otherwise use the
second. In either case such a number occurs within the next $15$ integers.

Equality is attained for $m=9999992$. The digit sums up to $10000007$
are $56,57,\ldots,63,1,2,\ldots,8$. $\square$
-/

namespace Bariz.Turkey.JMO2003.P2

public def hit (m : ℕ) : Prop := 8 ∣ (Nat.digits 10 m).sum

public def Gap (n : ℕ) : Prop :=
  ∃ m, 0 < m ∧ hit m ∧ hit (m + n) ∧ ∀ i : Fin n, 0 < i.val → ¬ hit (m + i.val)

private lemma block (a b : ℕ) (hb : b ≤ 2) (h : 0 < a + b) :
    ∃ j, b ≤ j ∧ j ≤ b + 7 ∧ hit (10 * a + j) := by
  let s := (Nat.digits 10 a).sum
  let j := b + (8 - (s + b) % 8) % 8
  have le : b ≤ j ∧ j ≤ b + 7 := by unfold j; omega
  refine ⟨j, le.1, le.2, ?_⟩
  rw [hit, Nat.add_comm, Nat.digits_add 10 (by decide) j a (by omega) (by omega),
    List.sum_cons]
  change 8 ∣ j + s
  unfold j
  omega

private lemma nearby (m : ℕ) : ∃ k, m < k ∧ k ≤ m + 15 ∧ hit k := by
  by_cases h : m % 10 < 2
  · obtain ⟨j, lo, hi, hj⟩ := block (m / 10) 2 (by decide) (by omega)
    exact ⟨_, by omega, by omega, hj⟩
  · obtain ⟨j, lo, hi, hj⟩ := block (m / 10 + 1) 0 (by decide) (by omega)
    exact ⟨_, by omega, by omega, hj⟩

public theorem solution : IsGreatest {n : ℕ | Gap n} 15 := by
  constructor
  · refine ⟨9999992, by decide, ?_⟩
    unfold hit
    decide +kernel
  · rintro n ⟨m, _, _, _, h⟩
    obtain ⟨k, lo, hi, hk⟩ := nearby m
    by_contra! bad
    exact h ⟨k - m, by omega⟩ (by dsimp; omega) (by simpa [Nat.add_sub_of_le lo.le] using hk)

end Bariz.Turkey.JMO2003.P2
