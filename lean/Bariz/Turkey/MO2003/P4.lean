module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2003, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h427154p2418528)

## Restatement

Find all positive integers $n$ for which
$$2^{2n+1}+2^n+1=x^k$$
for some positive integers $x,k$ with $k\ge2$.

## Solution

The answer is $n=4$, giving $529=23^2$.

First suppose that $k$ is odd. We have $x^k\equiv1\pmod{2^n}$.
The order of $x$ divides both $k$ and $\varphi(2^n)=2^{n-1}$,
so $x\equiv1\pmod{2^n}$. But then $x\ge2^n+1$ and
$$x^k\ge(2^n+1)^3>2^{2n+1}+2^n+1.$$

For even $k$ the expression must be a square. The values for
$n=1,2,3$ are $11,37,137$, none a square. For $n\ge5$ put $q=2^{n-2}$.
Writing the square as $(2u+1)^2$ gives
$$u(u+1)=q(8q+1).$$
Since $q>4$,
$$2q(2q+1)<q(8q+1)<(3q-1)3q.$$
Thus $2q<u<u+1<3q$. But $q$ is a power of two dividing the product
of consecutive integers, so it must divide one of them, a contradiction.
$\square$
-/

namespace Bariz.Turkey.MO2003.P4

private lemma odd_exponent {n x k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (odd : Odd k)
    (h : 2 * (2 ^ n) ^ 2 + 2 ^ n + 1 = x ^ k) : False := by
  have h₀ : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hx : 1 < x := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad k
    rw [one_pow] at this
    omega
  have e : (x : ZMod (2 ^ n)) ^ k = 1 := by
    rw [← Nat.cast_pow, ← h]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have z : (2 : ZMod (2 ^ n)) ^ n = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ n)
    simp [z]
  have hu := IsUnit.of_pow_eq_one e (by omega)
  have ht : (x : ZMod (2 ^ n)) ^ (2 ^ (n - 1)) = 1 := by
    have g := congrArg Units.val (pow_card_eq_one (x := hu.unit))
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hn,
      show (2 : ℕ) - 1 = 1 by decide, mul_one, Units.val_pow_eq_pow_val, hu.unit_spec] at g
    exact g
  have eq := pow_gcd_eq_one.mpr ⟨ht, e⟩
  rw [((Nat.coprime_two_left.mpr odd).pow_left _).gcd_eq_one, pow_one] at eq
  have hm : 1 ≡ x [MOD 2 ^ n] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one, eq])
  have le := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hx.le).mp hm)
  have gt : (2 ^ n + 1) ^ 3 ≤ x ^ k :=
    (Nat.pow_le_pow_left (by omega : 2 ^ n + 1 ≤ x) 3).trans
      (Nat.pow_le_pow_right (by omega) (by rw [Nat.odd_iff] at odd; omega))
  nlinarith [Nat.zero_le ((2 ^ n) ^ 3)]

private lemma middle {q u : ℕ} (hq : 4 < q) (lo : 2 * q < u) (hi : u < 3 * q)
    (d : q ∣ u) : False := by
  obtain ⟨t, rfl⟩ := d
  have a := (Nat.mul_lt_mul_left (show 0 < q by omega)).mp
    (show q * 2 < q * t by rwa [mul_comm q 2])
  have b := (Nat.mul_lt_mul_left (show 0 < q by omega)).mp
    (show q * t < q * 3 by rwa [mul_comm q 3])
  omega

private lemma square {n z : ℕ} (hn : 0 < n)
    (h : 2 * (2 ^ n) ^ 2 + 2 ^ n + 1 = z ^ 2) : n = 4 := by
  by_cases small : n ≤ 4
  · interval_cases n
    · by_cases hz : z ≤ 3 <;> nlinarith
    · by_cases hz : z ≤ 6 <;> nlinarith
    · by_cases hz : z ≤ 11 <;> nlinarith
    · rfl
  let q := 2 ^ (n - 2)
  have big : 4 < q := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2 < n - 2)
  have e : 2 ^ n = 4 * q := by
    unfold q
    rw [show 4 = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ n)]
  rw [e] at h
  have odd : Odd z := by
    rcases Nat.even_or_odd z with ⟨t, rfl⟩ | o
    · have : 2 * (16 * q ^ 2 + 2 * q) + 1 = 2 * (2 * t ^ 2) := by linarith only [h]
      omega
    · exact o
  obtain ⟨u, rfl⟩ := odd
  have eq : u * (u + 1) = q * (8 * q + 1) := by linarith only [h]
  have lo : 2 * q < u := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul bad (Nat.succ_le_succ bad)]
  have hi : u + 1 < 3 * q := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul bad bad, Nat.mul_le_mul_right (u + 1) bad,
      Nat.mul_le_mul_left (3 * q) bad]
  have d : q ∣ u * (u + 1) := by rw [eq]; exact dvd_mul_right _ _
  rcases Nat.even_or_odd u with a | a
  · have c : Nat.Coprime q (u + 1) :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by rw [Nat.even_iff] at a; omega))).pow_left _
    exact (middle big lo (by omega) (c.dvd_of_dvd_mul_right d)).elim
  · have c : Nat.Coprime q u := (Nat.coprime_two_left.mpr a).pow_left _
    exact (middle big (by omega) hi (c.dvd_of_dvd_mul_left d)).elim

public theorem solution {n : ℕ} (hn : 0 < n) :
    (∃ x k : ℕ, 0 < x ∧ 2 ≤ k ∧ 2 ^ (2 * n + 1) + 2 ^ n + 1 = x ^ k) ↔ n = 4 := by
  constructor
  · rintro ⟨x, k, _, hk, h⟩
    rw [pow_succ, mul_comm 2 n, pow_mul, mul_comm _ 2] at h
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | odd
    · rw [← mul_two, pow_mul] at h
      exact square hn h
    · exact (odd_exponent hn hk odd h).elim
  · rintro rfl
    exact ⟨23, 2, by decide⟩

end Bariz.Turkey.MO2003.P4
