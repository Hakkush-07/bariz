module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Turkey Junior Mathematical Olympiad 2022, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983565p26754329)

## Restatement

Let $m,n,a,k$ be positive integers with $k>1$ such that
$$
5^m+63n+49=a^k.
$$
Find the minimum value of $k$.

## Solution

**Answer.** $5$, attained for $m=1$, $n=3$ and $a=3$.

Suppose the left side is a square. Modulo $3$ we get $(-1)^m+1$,
so $m$ must be odd. But then modulo $7$ the left side is one of
$5,6,3$, none of which is a square. This also rules out $k=4$.

If it is a cube, then $5^m\equiv\pm1\pmod7$. As $5$ has order $6$
modulo $7$, we get $3\mid m$. Now $5^3\equiv-1\pmod9$, so
$$
a^3\equiv(-1)^{m/3}+4\equiv3\ \text{or}\ 5\pmod9,
$$
whereas the only cubes modulo $9$ are $0,1,-1$. $\square$
-/

namespace Bariz.Turkey.JMO2022.P3

private lemma reduce {d : ℕ} [NeZero d] (h : (5 : ZMod d) ^ 6 = 1) (m : ℕ) :
    (5 : ZMod d) ^ m = 5 ^ (m % 6) := by
  calc
    _ = (5 : ZMod d) ^ (m % 6 + 6 * (m / 6)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

private lemma impossible {m n a k : ℕ} (h : 5 ^ m + 63 * n + 49 = a ^ k)
    (hk : k = 2 ∨ k = 3) : False := by
  have h7 := congrArg (fun b : ℕ => (b : ZMod 7)) h
  have h9 := congrArg (fun b : ℕ => (b : ZMod 9)) h
  push_cast at h7 h9
  rw [reduce (by decide : (5 : ZMod 7) ^ 6 = 1),
    show (63 : ZMod 7) = 0 by decide, zero_mul, add_zero] at h7
  rw [reduce (by decide : (5 : ZMod 9) ^ 6 = 1),
    show (63 : ZMod 9) = 0 by decide, zero_mul, add_zero] at h9
  -- For each remainder modulo six, one of the two congruences is impossible.
  have check : ∀ r : Fin 6,
      (∀ x : ZMod 7, 5 ^ r.val + 49 ≠ x ^ k) ∨ (∀ x : ZMod 9, 5 ^ r.val + 49 ≠ x ^ k) := by
    rcases hk with rfl | rfl <;> decide +kernel
  rcases check ⟨m % 6, Nat.mod_lt _ (by decide)⟩ with h | h
  · exact h a h7
  · exact h a h9

public theorem solution :
    IsLeast {k : ℕ | 1 < k ∧ ∃ m n a : ℕ, 0 < m ∧ 0 < n ∧ 0 < a ∧
      5 ^ m + 63 * n + 49 = a ^ k} 5 := by
  constructor
  · exact ⟨by decide, 1, 3, 3, by decide, by decide, by decide, by decide⟩
  · rintro k ⟨hk, m, n, a, _, _, _, h⟩
    by_contra! lt
    by_cases k4 : k = 4
    · rw [k4, show 4 = 2 * 2 by decide, pow_mul] at h
      exact impossible h (Or.inl rfl)
    exact impossible h (by omega)

end Bariz.Turkey.JMO2022.P3
