module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2008, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517361p2910523)

## Restatement

Find all triples of positive integers $(x,y,z)$ satisfying
$$
4^x+3^y=z^2.
$$

## Solution

**Answer.** $(2,2,5)$.

The factors in
$$
(z-2^x)(z+2^x)=3^y
$$
are powers of $3$. The smaller therefore divides their difference $2^{x+1}$,
so $z-2^x=1$. Thus $3^y=2^{x+1}+1\equiv1\pmod4$, and $y=2k$ is even.

Now $(3^k-1)(3^k+1)=2^{x+1}$. Again the smaller factor divides the
difference, which is $2$. Since $k\ge1$, we get $3^k-1=2$. Hence $y=2$,
$x=2$ and $z=5$, which indeed works. $\square$
-/

namespace Bariz.Turkey.JMO2008.P2

private lemma smaller {a b p n : ℕ} (pp : p.Prime) (h : a * b = p ^ n)
    (le : a ≤ b) : a ∣ b - a := by
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow pp).mp (show a ∣ p ^ n from ⟨b, h.symm⟩)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow pp).mp
    (show b ∣ p ^ n by rw [← h]; exact dvd_mul_left _ _)
  rw [hi, hj] at le ⊢
  exact Nat.dvd_sub (Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right pp.one_lt).mp le)) dvd_rfl

public theorem solution {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    4 ^ x + 3 ^ y = z ^ 2 ↔ x = 2 ∧ y = 2 ∧ z = 5 := by
  constructor
  · intro h
    rw [show 4 = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 x, pow_mul] at h
    have pos := Nat.one_lt_pow hy.ne' (by decide : 1 < 3)
    have le : 2 ^ x ≤ z := by nlinarith
    have prod : (z - 2 ^ x) * (z + 2 ^ x) = 3 ^ y := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
      have a : z * z + z * 2 ^ x = 3 ^ y + (2 ^ x * z + 2 ^ x * 2 ^ x) := by nlinarith
      omega
    have d := smaller Nat.prime_three prod ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    rw [show z + 2 ^ x - (z - 2 ^ x) = 2 ^ (x + 1) by rw [pow_succ]; omega] at d
    have e := Nat.eq_one_of_dvd_coprimes
      (((show Nat.Coprime 3 2 by decide).pow_left y).pow_right (x + 1)) (Dvd.intro _ prod) d
    rw [e, one_mul] at prod
    have t : 3 ^ y = 2 ^ (x + 1) + 1 := by rw [pow_succ]; omega
    have even : Even y := by
      rcases Nat.even_or_odd y with he | ⟨q, rfl⟩
      · exact he
      have eq : 3 ^ (2 * q + 1) ≡ 3 [MOD 4] := by
        rw [pow_succ, pow_mul]
        simpa using ((show 3 ^ 2 ≡ 1 [MOD 4] by decide).pow q).mul_right 3
      have dvd : 4 ∣ 2 ^ (x + 1) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ x + 1)
      unfold Nat.ModEq at eq
      rw [t, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd] at eq
      contradiction
    obtain ⟨k, rfl⟩ := even
    have pk : 3 ≤ 3 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ k by omega)
    rw [pow_add] at t
    have mul : (3 ^ k - 1) * (3 ^ k + 1) = 2 ^ (x + 1) := by
      rw [Nat.sub_mul, Nat.mul_add, one_mul, mul_one]
      omega
    have dd := smaller Nat.prime_two mul (by omega)
    rw [show 3 ^ k + 1 - (3 ^ k - 1) = 2 by omega] at dd
    have := Nat.le_of_dvd (by decide) dd
    have hk : k = 1 := Nat.pow_right_injective (by decide : 2 ≤ 3)
      (show 3 ^ k = 3 ^ 1 by omega)
    subst k
    have ex : x + 1 = 3 := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show 2 ^ (x + 1) = 2 ^ 3 by omega)
    have : x = 2 := by omega
    subst x
    exact ⟨rfl, rfl, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.JMO2008.P2
