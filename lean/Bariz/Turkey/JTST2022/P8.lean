module

public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2022, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802505p24693248)

## Restatement

Find all primes $p$ for which $3^p+4^p+5^p+9^p-98$ has at most six
positive divisors.

## Solution

Write $N=3^p+4^p+5^p+9^p-98$. For $p=2,3,5$ its values are
$3\cdot11$, $7\cdot11^2$ and $7\cdot9049$, respectively, with $9049$
prime. Thus all three primes work.

Now let $p\ge7$. Since $p$ is odd, $7$ divides both $3^p+4^p$ and
$5^p+9^p$, so $7\mid N$. Also $3,4,5,9$ are precisely the nontrivial
fifth roots of unity modulo $11$. Raising them to the power $p$ permutes
them, so their powers sum to $21\equiv98\pmod{11}$. Hence $77\mid N$.

But $N>77^2$, so the four divisors $1,7,11,77$ and their complementary
divisors give eight distinct divisors of $N$, a contradiction. $\square$
-/

namespace Bariz.Turkey.JTST2022.P8

open Finset

private lemma big_terms {p : ℕ} (large : 7 ≤ p) :
    77 ^ 2 + 98 < 3 ^ p + 4 ^ p + 5 ^ p + 9 ^ p :=
  lt_of_lt_of_le (by decide : 77 ^ 2 + 98 < 9 ^ 7)
    ((Nat.pow_le_pow_right (by decide : 0 < 9) large).trans (Nat.le_add_left _ _))

private lemma residue (a : ZMod 77) (ha : a ^ 30 = 1) (p : ℕ) : a ^ p = a ^ (p % 30) := by
  calc
    _ = a ^ (p % 30 + 30 * (p / 30)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, ha, one_pow, mul_one]

/-- Check the two congruences together, using a common period of 30. -/
private lemma multiple {p : ℕ} (hp : p.Prime) (large : 7 ≤ p) :
    77 ∣ 3 ^ p + 4 ^ p + 5 ^ p + 9 ^ p - 98 := by
  have five : p % 5 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  obtain ⟨k, odd⟩ := hp.odd_of_ne_two (by omega)
  have test : ∀ r : Fin 30, r.val % 2 = 1 → r.val % 5 ≠ 0 →
      (3 : ZMod 77) ^ r.val + 4 ^ r.val + 5 ^ r.val + 9 ^ r.val = 98 := by decide +kernel
  have big := big_terms large
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub ((Nat.le_add_left _ _).trans big.le)]
  push_cast
  rw [residue 3 (by decide), residue 4 (by decide), residue 5 (by decide),
    residue 9 (by decide), sub_eq_zero]
  exact test ⟨_, Nat.mod_lt p (by decide : 0 < 30)⟩ (by dsimp; omega) (by dsimp; omega)

private lemma eight (m : ℕ) (hm : 77 < m) : 8 ≤ (77 * m).divisors.card := by
  let D : Finset ℕ := {1, 7, 11, 77, m, 7 * m, 11 * m, 77 * m}
  have size : D.card = 8 := by
    unfold D
    repeat rw [card_insert_of_notMem (by simp; omega)]
    rw [card_singleton]
  have sub : D ⊆ (77 * m).divisors := by
    intro d hd
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    simp only [D, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_of_dvd_left (by decide : 7 ∣ 77) _
    · exact dvd_mul_of_dvd_left (by decide : 11 ∣ 77) _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨11, by ring⟩
    · exact ⟨7, by ring⟩
    · exact dvd_refl _
  exact size ▸ card_le_card sub

public theorem solution {p : ℕ} (hp : p.Prime) :
    (3 ^ p + 4 ^ p + 5 ^ p + 9 ^ p - 98 : ℕ).divisors.card ≤ 6 ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
  constructor
  · intro small
    by_contra! h
    have large : 7 ≤ p := by
      by_contra! lt
      have check : ∀ r : Fin 7, r.val.Prime → r.val = 2 ∨ r.val = 3 ∨ r.val = 5 := by decide
      have bad := check ⟨p, lt⟩ hp
      dsimp at bad
      omega
    obtain ⟨m, hm⟩ := multiple hp large
    rw [hm] at small
    have big := big_terms large
    have e : 77 ^ 2 < 77 * m := by rw [← hm]; exact Nat.lt_sub_of_add_lt big
    have := eight m (by omega)
    omega
  · rintro (rfl | rfl | rfl)
    · change (3 * 11 : ℕ).divisors.card ≤ 6
      rw [Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 3 11),
        Nat.Prime.divisors (by decide : Nat.Prime 3), Nat.Prime.divisors (by decide : Nat.Prime 11)]
      decide
    · change (7 * 11 ^ 2 : ℕ).divisors.card ≤ 6
      rw [Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 7 (11 ^ 2)),
        Nat.Prime.divisors (by decide : Nat.Prime 7),
        Nat.divisors_prime_pow (by decide : Nat.Prime 11), card_map, card_range]
      decide
    · change (7 * 9049 : ℕ).divisors.card ≤ 6
      rw [Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime 7 9049),
        Nat.Prime.divisors (by decide : Nat.Prime 7),
        Nat.Prime.divisors (by norm_num : Nat.Prime 9049)]
      decide

end Bariz.Turkey.JTST2022.P8
