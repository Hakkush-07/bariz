module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Turkey Mathematical Olympiad 1995, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112708p640339)

## Restatement

Let $m_1,\ldots,m_k$ be integers with $m_1\ge2$ and
$m_{i+1}\ge2m_i$ for $1\le i<k$. Prove that for any integers
$a_1,\ldots,a_k$ there are infinitely many integers $x$ satisfying
none of the congruences
$$x\equiv a_i\pmod{m_i},\qquad i=1,\ldots,k.$$

## Solution

Every block of $2^k$ consecutive integers contains a suitable $x$.
For $k=0$ this is immediate. Split a block of length $2^k$ into equal
halves. By induction we can choose one number from each half avoiding
the first $k-1$ congruences. Their positive difference is less than
$2^k\le m_k$, so they cannot both satisfy the last congruence.
This proves the claim, which supplies arbitrarily large solutions. $\square$
-/

namespace Bariz.Turkey.MO1995.P1

private lemma block (m a : ℕ → ℤ) (k : ℕ)
    (bound : ∀ i < k, 2 ^ (i + 1) ≤ m i) (b : ℤ) :
    ∃ x : ℤ, b < x ∧ x ≤ b + 2 ^ k ∧ ∀ i < k, ¬ x ≡ a i [ZMOD m i] := by
  induction k generalizing b with
  | zero => exact ⟨b + 1, by omega, by simp, by simp⟩
  | succ k ih =>
    have h (i : ℕ) (hi : i < k) := bound i (by omega)
    obtain ⟨x, hx, lx, ax⟩ := ih h b
    obtain ⟨y, hy, ly, ay⟩ := ih h (b + 2 ^ k)
    have u := bound k (by omega)
    rw [pow_succ] at u ⊢
    by_cases ex : x ≡ a k [ZMOD m k]
    · refine ⟨y, by omega, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact ay i lt
      intro ey
      have le := Int.le_of_dvd (show 0 < y - x by omega) (ex.trans ey.symm).dvd
      omega
    · refine ⟨x, hx, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · exact ax i lt
      exact ex

public theorem solution (k : ℕ) (m a : ℕ → ℤ) (first : 2 ≤ m 0)
    (step : ∀ i, i + 1 < k → 2 * m i ≤ m (i + 1)) :
    {x : ℤ | ∀ i < k, ¬ x ≡ a i [ZMOD m i]}.Infinite := by
  have bound (i : ℕ) (hi : i < k) : 2 ^ (i + 1) ≤ m i := by
    induction i with
    | zero => simpa using first
    | succ i ih =>
      rw [pow_succ]
      have := step i hi
      have := ih (by omega)
      omega
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨x, hx, _, ax⟩ := block m a k bound b
  exact ⟨x, ax, hx⟩

end Bariz.Turkey.MO1995.P1
