module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2017, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455792p8375089)

## Restatement

Find all triples $(m,k,n)$ of positive integers satisfying
$$
3^m5^k=n^3+125.
$$

## Solution

**Answer.** $(2,3,10)$.

Reducing modulo $5$ gives $5\mid n$. Write $n=5(a+1)$ with $a\ge0$.
Then
$$
3^m5^k=125(a+2)(a^2+a+1).
$$
The possible residues of $a^2+a+1$ modulo $5$ are $1,2,3$, and its
possible residues modulo $9$ are $1,3,4,7$. Thus it has no prime divisor
other than $3$ and is not divisible by $9$. Hence $a^2+a+1$ is $1$ or $3$.

If $a=0$, the right side is $250$, which is not divisible by $3$.
We must therefore have $a=1$, giving $n=10$ and
$10^3+125=1125=3^2\cdot5^3$. $\square$
-/

namespace Bariz.Turkey.GTST2017.P1

private lemma residue (a d : ℕ) (hd : 0 < d)
    (table : ∀ i : Fin d, (i.val ^ 2 + i.val + 1) % d ≠ 0) :
    ¬d ∣ a ^ 2 + a + 1 := by
  intro h
  apply table ⟨a % d, Nat.mod_lt a hd⟩
  change ((a % d) ^ 2 + a % d + 1) % d = 0
  rw [← Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.mod_add_mod ((a % d) ^ 2) d a,
    ← Nat.pow_mod, Nat.mod_add_mod (a ^ 2) d a, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd h

private lemma small (a m k : ℕ) (h : a ^ 2 + a + 1 ∣ 3 ^ m * 5 ^ k) :
    a ^ 2 + a + 1 ≤ 3 := by
  have co := (Nat.prime_five.coprime_iff_not_dvd.mpr
    (residue a 5 (by decide) (by decide))).symm
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((co.pow_right k).dvd_of_dvd_mul_right h)
  have le : e < 2 := by
    by_contra! hge
    apply residue a 9 (by decide) (by decide)
    rw [he]
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mpr hge
  rw [he]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) (show e ≤ 1 by omega)

private lemma exponents {m k : ℕ} (he : 3 ^ m * 5 ^ k = 3 ^ 2 * 5 ^ 3) :
    m = 2 ∧ k = 3 := by
  have h : Nat.Coprime 3 5 := by decide
  have d : 3 ^ m ∣ 5 ^ 3 * 3 ^ 2 := by rw [mul_comm, ← he]; exact dvd_mul_right _ _
  have e : 3 ^ 2 ∣ 5 ^ k * 3 ^ m := by rw [mul_comm, he]; exact dvd_mul_right _ _
  have s := Nat.pow_dvd_pow_iff_le_right (k := m) (l := 2) (by decide : 1 < 3)
  have hm := le_antisymm (s.mp (((h.pow_left m).pow_right 3).dvd_of_dvd_mul_left d))
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp
      (((h.pow_left 2).pow_right k).dvd_of_dvd_mul_left e))
  subst m
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 5)
    (Nat.mul_left_cancel (by decide : 0 < 3 ^ 2) he)⟩

public theorem solution (m k n : ℕ) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    3 ^ m * 5 ^ k = n ^ 3 + 125 ↔ m = 2 ∧ k = 3 ∧ n = 10 := by
  constructor
  · intro h
    have five : 5 ∣ n ^ 3 + 125 := h ▸ dvd_mul_of_dvd_right (dvd_pow_self 5 hk.ne') _
    obtain ⟨t, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow
      (show 5 ∣ n ^ 3 by simpa using Nat.dvd_sub five (by decide : 5 ∣ 125))
    obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t - 1, by omega⟩
    have fact : 3 ^ m * 5 ^ k = 125 * (a + 2) * (a ^ 2 + a + 1) := by rw [h]; ring
    have le := small a m k (fact.symm ▸ dvd_mul_left _ _)
    have ne : a ≠ 0 := by
      intro zero
      subst a
      have three : 3 ∣ 3 ^ m * 5 ^ k := dvd_mul_of_dvd_left (dvd_pow_self 3 hm.ne') _
      rw [h] at three
      exact (by decide : ¬3 ∣ 250) three
    have eq : a = 1 := by nlinarith [show 1 ≤ a by omega]
    subst a
    obtain ⟨e, f⟩ := exponents h
    exact ⟨e, f, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.GTST2017.P1
