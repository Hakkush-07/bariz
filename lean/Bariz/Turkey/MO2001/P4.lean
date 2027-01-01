module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2001, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434855p2453896)

## Restatement

Find all ordered triples of positive integers $(x,y,z)$ satisfying
$$3^x+11^y=z^2.$$

## Solution

The only solution is $(5,4,122)$. Modulo $3$ we see that $y=2s$ is even.
Then
$$
(z-11^s)(z+11^s)=3^x.
$$
The two factors cannot both be divisible by $3$ since their difference
is $2\cdot11^s$. Hence the smaller one equals $1$, and
$$
3^x-1=2\cdot11^s.
$$
Since $3$ has order $5$ modulo $11$, write $x=5t$ and put $a=3^t$.
Thus
$$
(a-1)(a^4+a^3+a^2+a+1)=2\cdot11^s.
$$
The second factor is greater than $2$, hence divisible by $11$.
If $11\mid a-1$ it would be $5$ modulo $11$. Consequently $a-1\mid2$,
so $a=3$ and $x=5$. We get $11^s=121$ and $z=122$, as claimed. $\square$
-/

namespace Bariz.Turkey.MO2001.P4

private lemma even_y {x y z : ℕ} (hx : 0 < x) (h : 3 ^ x + 11 ^ y = z ^ 2) :
    ∃ s, y = 2 * s := by
  have e : (3 : ZMod 3) ^ x + 11 ^ y = z ^ 2 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod 3) h
  rw [show (3 : ZMod 3) = 0 by decide, zero_pow hx.ne', zero_add] at e
  by_cases hd : 2 ∣ y
  · exact hd
  obtain ⟨s, hs⟩ := (show ∃ s, y = 2 * s + 1 from ⟨y / 2, by omega⟩)
  rw [hs, pow_succ, pow_mul, show (11 : ZMod 3) ^ 2 = 1 by decide, one_pow] at e
  exact False.elim ((by decide : ∀ w : ZMod 3, 1 * 11 ≠ w ^ 2) z e)

private lemma split {x s z : ℕ} (h : 3 ^ x + (11 ^ s) ^ 2 = z ^ 2) :
    z = 11 ^ s + 1 ∧ 3 ^ x = 2 * 11 ^ s + 1 := by
  have gt : 11 ^ s < z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
    rw [← h]; exact Nat.lt_add_of_pos_left (Nat.pow_pos (by decide)))
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le gt.le
  have f : u * (11 ^ s + u + 11 ^ s) = 3 ^ x := by linarith only [h]
  have p : Nat.Prime 3 := by decide
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow p).mp
    (show 11 ^ s + u + 11 ^ s ∣ 3 ^ x by rw [← f]; exact dvd_mul_left _ _)
  have d : 3 ∣ 11 ^ s + u + 11 ^ s := by
    have := Nat.one_le_pow s 11 (by decide)
    cases j with
    | zero => simp only [pow_zero] at hj; omega
    | succ j => rw [hj, pow_succ]; exact dvd_mul_left _ _
  have nu : ¬ 3 ∣ u := by
    intro hu
    have bad : 3 ∣ 2 * 11 ^ s := by omega
    exact p.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).mul_right
      ((by decide : Nat.Coprime 3 11).pow_right s)) bad
  have hu : u = 1 := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow p).mp
      (show u ∣ 3 ^ x by rw [← f]; exact dvd_mul_right _ _)
    cases i with
    | zero => exact hi
    | succ i => exact (nu (by rw [hi, pow_succ]; exact dvd_mul_left _ _)).elim
  rw [hu] at f ⊢
  omega

private lemma exponent {x s : ℕ} (hx : 0 < x) (hs : 0 < s)
    (h : 3 ^ x = 2 * 11 ^ s + 1) : x = 5 := by
  have e : (3 : ZMod 11) ^ x = 2 * 11 ^ s + 1 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod 11) h
  conv at e => lhs; rw [← Nat.mod_add_div x 5, pow_add, pow_mul]
  rw [show (3 : ZMod 11) ^ 5 = 1 by decide, one_pow, mul_one,
    show (11 : ZMod 11) = 0 by decide, zero_pow hs.ne', mul_zero, zero_add] at e
  have d : x % 5 = 0 :=
    (by decide : ∀ i : Fin 5, (3 : ZMod 11) ^ i.val = 1 → i.val = 0)
      ⟨x % 5, Nat.mod_lt _ (by decide)⟩ e
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero d
  rw [mul_comm 5, pow_mul] at h
  let a := 3 ^ t
  let b := a ^ 4 + a ^ 3 + a ^ 2 + a + 1
  have lt : 1 < a := Nat.one_lt_pow (by omega : t ≠ 0) (by decide)
  have f : (a - 1) * b = 2 * 11 ^ s := by
    change a ^ 5 = 2 * 11 ^ s + 1 at h
    unfold b
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le lt.le
    rw [hu, Nat.add_sub_cancel_left]
    rw [hu] at h
    linarith only [h]
  have p : Nat.Prime 11 := by decide
  have db : 11 ∣ b := by
    by_contra bad
    have cop := (p.coprime_iff_not_dvd.mpr bad).symm.pow_right s
    have h₂ := cop.dvd_of_dvd_mul_right (show b ∣ 2 * 11 ^ s by rw [← f]; exact dvd_mul_left _ _)
    have lb : 2 < b := by unfold b; omega
    exact (not_le.mpr lb) (Nat.le_of_dvd (by decide) h₂)
  have na : ¬ 11 ∣ a - 1 := by
    intro da
    have eq := (Nat.modEq_iff_dvd' lt.le).mpr da
    have m := ((((eq.pow 4).add (eq.pow 3)).add (eq.pow 2)).add eq).add_right 1
    exact (by decide : ¬ 11 ∣ 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1) ((m.dvd_iff (dvd_refl 11)).mpr db)
  have cop := (p.coprime_iff_not_dvd.mpr na).symm.pow_right s
  have da := cop.dvd_of_dvd_mul_right
    (show a - 1 ∣ 2 * 11 ^ s by rw [← f]; exact dvd_mul_right _ _)
  have := Nat.le_of_dvd (by decide) da
  have le : 3 ^ t ≤ 3 ^ 1 := by change a ≤ 3; omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp le
  omega

public theorem solution {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z) :
    3 ^ x + 11 ^ y = z ^ 2 ↔ x = 5 ∧ y = 4 ∧ z = 122 := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := even_y hx h
    rw [mul_comm 2, pow_mul] at h
    obtain ⟨hz, he⟩ := split h
    have ex := exponent hx (by omega : 0 < s) he
    rw [ex] at he
    have es : s = 2 := Nat.pow_right_injective (by decide : 2 ≤ 11) (by
      change 11 ^ s = 121
      omega)
    exact ⟨ex, by omega, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.MO2001.P4
