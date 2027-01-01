module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 1998, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421462p2381021)

## Restatement

Find all positive integers $x,n$ satisfying
$$
x^3+3367=2^n.
$$

## Solution

Modulo $7$ the cubes are $0,\pm1$, and $7\mid3367$. As $2^n$ cycles
through $1,2,4$, we get $3\mid n$. Write $n=3k$. Modulo $9$, cubes are
again $0,\pm1$, and $3367\equiv1$. Thus $(-1)^k\equiv x^3+1$ forces
$k$ even.

Now $n$ is a multiple of $6$ and $2^n>3367$, so $n\ge12$. If $n\ge18$
then $a=2^k\ge64$ and $x<a$. But
$$
a^3-x^3\ge a^3-(a-1)^3=3a(a-1)+1>3367,
$$
which is impossible. Hence $n=12$, giving $x^3=729$. The sole solution
is $(x,n)=(9,12)$. $\square$
-/

namespace Bariz.Turkey.MO1998.P4

private lemma exponent {x n : ℕ} (h : x ^ 3 + 3367 = 2 ^ n) : 6 ∣ n := by
  have e : (x : ZMod 7) ^ 3 + 3367 = 2 ^ n := by
    simpa using congrArg (Nat.cast : ℕ → ZMod 7) h
  conv at e => rhs; rw [← Nat.mod_add_div n 3, pow_add, pow_mul]
  rw [show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, mul_one] at e
  have d : n % 3 = 0 :=
    (by decide +kernel : ∀ i : Fin 3, ∀ a : ZMod 7,
      a ^ 3 + 3367 = 2 ^ i.val → i.val = 0) ⟨_, Nat.mod_lt n (by decide)⟩ x e
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero d
  have f : (x : ZMod 9) ^ 3 + 3367 = 2 ^ (3 * k) := by
    simpa using congrArg (Nat.cast : ℕ → ZMod 9) h
  by_contra bad
  rw [show 3 * k = 3 + 6 * (k / 2) by omega, pow_add, pow_mul,
    show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, mul_one] at f
  exact (by decide +kernel : ∀ a : ZMod 9, a ^ 3 + 3367 ≠ 2 ^ 3) x f

public theorem solution (x n : ℕ) :
    x ^ 3 + 3367 = 2 ^ n ↔ x = 9 ∧ n = 12 := by
  constructor
  · intro h
    have d := exponent h
    have lo : 6 < n :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [← h]; omega)
    have hi : n < 18 := by
      by_contra! bad
      let k := n / 3
      have hk : n = k * 3 := by unfold k; omega
      have ha : 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 6 ≤ k by omega)
      rw [hk, pow_mul] at h
      have lt : x < 2 ^ k :=
        (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
      have le := Nat.pow_le_pow_left (show x ≤ 2 ^ k - 1 by omega) 3
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ha
      rw [ht] at h le
      rw [show 64 + t - 1 = 63 + t by omega] at le
      nlinarith
    have hn : n = 12 := by omega
    rw [hn] at h
    exact ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) (show x ^ 3 = 9 ^ 3 by omega), hn⟩
  · rintro ⟨rfl, rfl⟩
    decide

end Bariz.Turkey.MO1998.P4
