module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2013, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527840p2999865)

## Restatement

Find all pairs of integers $(m,n)$ for which
$$
m^6=n^{n+1}+n-1.
$$

## Solution

**Answer.** $(1,1)$ and $(-1,1)$.

For $n<0$ we have $|n^{n+1}|\le1$, and for $n=0$ the right side is $-1$.
Thus $n>0$. The case $n=1$ gives both listed solutions.

Suppose $n>1$. Neither $2$ nor $3$ can divide $n+1$. Indeed, if $d=2$
or $3$ divides $n+1$, put $a=n^{(n+1)/d}\ge n$. Then
$$
a^d<n^{n+1}+n-1<(a+1)^d,
$$
although $m^6$ is a perfect $d$th power. Also $3\nmid n$, since otherwise
$m^6\equiv-1\pmod3$. Hence $n+1$ is odd and congruent to $2$ modulo $3$.

Take a prime divisor $p\equiv2\pmod3$ of $n+1$. Such a divisor exists
since a product of numbers congruent to $1$ modulo $3$ cannot be $2$
modulo $3$. As $n\equiv-1\pmod p$ and $n+1$ is odd, we obtain
$m^6\equiv-3\pmod p$. Put $u=(m^3-1)/2$ modulo $p$, which is possible
since $p$ is odd. Then
$$
u^2+u+1\equiv0,\qquad u^3\equiv1\pmod p.
$$
By Fermat's little theorem, $u\equiv u^p\equiv u^2\pmod p$, so $u\equiv1$.
It follows that $p\mid3$, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2013.P4

private lemma gap {x n d : ℕ} (hn : 1 < n) (hd : d = 2 ∨ d = 3) (div : d ∣ n + 1)
    (eq : x ^ d + 1 = n ^ (n + 1) + n) : False := by
  obtain ⟨t, ht⟩ := div
  have tn : t ≠ 0 := by rintro rfl; simp at ht
  have lo := Nat.le_self_pow tn n
  rw [ht, mul_comm d t, pow_mul] at eq
  have hi : n ^ t < x := by
    by_contra! hx
    have := Nat.pow_le_pow_left hx d
    omega
  have le := Nat.pow_le_pow_left hi d
  rcases hd with rfl | rfl <;> nlinarith

private lemma factor (n : ℕ) (h : n % 3 = 2) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => contradiction
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul a b iha ihb =>
    have alt : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! no
      have ha : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hb : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases ha with u | u <;> rcases hb with v | v <;> rw [u, v] at h <;> contradiction
    rcases alt with x | x
    · obtain ⟨p, hp, d, r⟩ := iha x
      exact ⟨p, hp, d.trans (dvd_mul_right _ _), r⟩
    · obtain ⟨p, hp, d, r⟩ := ihb x
      exact ⟨p, hp, d.trans (dvd_mul_left _ _), r⟩

private lemma obstruction {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (res : p % 3 = 2)
    (z : ZMod p) (eq : z ^ 2 = -3) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  let u := (z - 1) / 2
  have root : u ^ 2 + u + 1 = 0 := by
    unfold u
    field_simp
    linear_combination eq
  have cube : u ^ 3 = 1 := by linear_combination (u - 1) * root
  have f : u ^ (3 * (p / 3) + 2) = u := by
    rw [show 3 * (p / 3) + 2 = p by omega, ZMod.pow_card]
  rw [pow_add, pow_mul, cube, one_pow, one_mul] at f
  have one : u = 1 := by linear_combination cube - (u + 1) * f
  have zero : (3 : ZMod p) = 0 := by rw [one] at root; linear_combination root
  have div : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using zero)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp div
  omega

private lemma large {a n : ℕ} (hn : 1 < n) (eq : a ^ 6 + 1 = n ^ (n + 1) + n) : False := by
  have odd : Odd (n + 1) := by
    rcases Nat.even_or_odd (n + 1) with e | e
    · exact (gap hn (.inl rfl) (even_iff_two_dvd.mp e)
        (x := a ^ 3) (by rw [← pow_mul]; exact eq)).elim
    · exact e
  have nd : ¬3 ∣ n + 1 := fun h =>
    gap hn (.inr rfl) h (x := a ^ 2) (by rw [← pow_mul]; exact eq)
  have nn : ¬3 ∣ n := by
    intro h
    have red := congrArg (fun i : ℕ => (i : ZMod 3)) eq
    push_cast at red
    rw [(ZMod.natCast_eq_zero_iff n 3).mpr h, zero_pow (by omega), zero_add] at red
    exact (by decide : ∀ x : ZMod 3, x ^ 6 + 1 ≠ 0) _ red
  obtain ⟨p, hp, d, res⟩ := factor (n + 1) (by omega)
  have ne : p ≠ 2 := by rw [Nat.odd_iff] at odd; rintro rfl; omega
  have e : (n : ZMod p) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    exact eq_neg_iff_add_eq_zero.mpr z
  have red := congrArg (fun i : ℕ => (i : ZMod p)) eq
  push_cast at red
  rw [e, odd.neg_one_pow] at red
  apply obstruction hp ne res ((a : ZMod p) ^ 3)
  linear_combination red

public theorem solution (m n : ℤ) :
    (m : ℚ) ^ 6 = (n : ℚ) ^ (n + 1) + n - 1 ↔ n = 1 ∧ (m = 1 ∨ m = -1) := by
  constructor
  · intro e
    have nonneg := show 0 ≤ (m : ℚ) ^ 6 by positivity
    have pos : 0 < n := by
      rcases lt_trichotomy n 0 with neg | rfl | pos
      · have lt : (n : ℚ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have bound := zpow_le_one_of_nonpos₀ (show 1 ≤ |(n : ℚ)| by
          rw [abs_of_neg (by linarith : (n : ℚ) < 0)]; linarith)
          (show n + 1 ≤ 0 by omega)
        rw [← abs_zpow] at bound
        linarith [(abs_le.mp bound).2]
      · norm_num at e
        linarith
      · exact pos
    have h : m.natAbs ^ 6 + 1 = n.toNat ^ (n.toNat + 1) + n.toNat := by
      have q : ((m.natAbs : ℚ) ^ 6 + 1) =
          (n.toNat : ℚ) ^ (n.toNat + 1) + n.toNat := by
        have z : (n.toNat : ℚ) = n := by exact_mod_cast Int.toNat_of_nonneg pos.le
        have exp : ((n.toNat + 1 : ℕ) : ℤ) = n + 1 := by
          rw [Nat.cast_add, Int.toNat_of_nonneg pos.le, Nat.cast_one]
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Even.pow_abs (by decide),
          z, ← zpow_natCast (n : ℚ) (n.toNat + 1), exp]
        linarith
      exact_mod_cast q
    have hn : n = 1 := by by_contra! bad; exact large (by omega) h
    rw [hn] at h
    change m.natAbs ^ 6 + 1 = 2 at h
    have := Nat.le_self_pow (by decide : 6 ≠ 0) m.natAbs
    have nz : m.natAbs ≠ 0 := by intro hz; rw [hz] at h; contradiction
    omega
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

end Bariz.Turkey.TST2013.P4
