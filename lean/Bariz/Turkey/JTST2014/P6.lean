module

public import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2014, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594598p3526778)

## Restatement

Find all triples $(a,b,c)$ of positive integers satisfying
$$
(a^3+b)(b^3+a)=2^c.
$$

## Solution

**Answer.** $(1,1,2)$, $(5,3,12)$ and $(3,5,12)$.

Suppose $a\ge b$. Both factors are powers of $2$, and
$a^3+b\ge b^3+a$ since $a^3-b^3\ge a-b$. Thus $b^3+a\mid a^3+b$.
Substituting $a\equiv-b^3\pmod{b^3+a}$ gives
$$
b^3+a\mid b(b^8-1).
$$
If $b$ is even, the second factor is odd, so $b^3+a\mid b$, a contradiction.
If $b=1$, the odd factor $a^2-a+1$ of $a^3+1$ must be $1$, giving $a=1$.

Let $b\ge3$ be odd. In
$$
b(b^8-1)=b(b^4+1)(b^2+1)(b^2-1)
$$
each of $b^4+1,b^2+1$ contains exactly one factor of $2$. Hence
$b^3+a\mid4(b^2-1)$ and $b^3<4b^2$, forcing $b=3$. Now $27+a$ is
a power of $2$ between $30$ and $32$, so $a=5$. Substitution gives the
listed triples, including the one obtained by symmetry. $\square$
-/

namespace Bariz.Turkey.JTST2014.P6

private lemma cancel {n x y : ℕ} (hx : Odd x) (h : 2 ^ n ∣ x * y) : 2 ^ n ∣ y :=
  ((Nat.coprime_two_left.mpr hx).pow_left n).dvd_of_dvd_mul_left h

private lemma strip {n x y : ℕ} (hx : Odd x) (h : 2 ^ n ∣ (x ^ 2 + 1) * y) :
    2 ^ n ∣ 2 * y := by
  obtain ⟨k, rfl⟩ := hx
  apply cancel (x := 2 * (k ^ 2 + k) + 1) ⟨_, rfl⟩
  convert h using 1
  ring

private lemma ordered {a b c : ℕ} (hb : 0 < b) (le : b ≤ a)
    (eq : (a ^ 3 + b) * (b ^ 3 + a) = 2 ^ c) :
    (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 5 ∧ b = 3 ∧ c = 12) := by
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show a ^ 3 + b ∣ 2 ^ c by rw [← eq]; exact dvd_mul_right _ _)
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show b ^ 3 + a ∣ 2 ^ c by rw [← eq]; exact dvd_mul_left _ _)
  have vu : v ≤ u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hv, ← hu]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
    nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) t, Nat.zero_le (b * t * (b + t))]
  have d : 2 ^ v ∣ b * (b ^ 8 - 1) := by
    have dx : 2 ^ v ∣ a ^ 3 + b := by rw [hu]; exact Nat.pow_dvd_pow _ vu
    have dy : 2 ^ v ∣ (b ^ 3) ^ 3 + a ^ 3 := by
      rw [← hv]
      exact (show Odd 3 from ⟨1, rfl⟩).nat_add_dvd_pow_add_pow _ _
    apply (Nat.dvd_add_iff_right dx).mpr
    have he : 1 ≤ b ^ 8 := pow_pos hb _
    rw [← show (b ^ 3) ^ 3 + a ^ 3 = a ^ 3 + b + b * (b ^ 8 - 1) by
      rw [Nat.mul_sub, Nat.mul_one, add_assoc, Nat.add_sub_of_le (by nlinarith)]
      ring]
    exact dy
  have odd : Odd b := by
    rw [Nat.odd_iff]
    by_contra! ne
    have bm : b ≡ 0 [MOD 2] := by unfold Nat.ModEq; omega
    have bo : Odd (b ^ 8 - 1) := by
      have even := bm.pow 8
      have he : 1 ≤ b ^ 8 := pow_pos hb _
      rw [Nat.odd_iff]
      unfold Nat.ModEq at even
      omega
    rw [mul_comm] at d
    have bd := Nat.le_of_dvd hb (cancel bo d)
    nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) b]
  by_cases one : b = 1
  · subst b
    have hd : a * (a - 1) + 1 ∣ 2 ^ u := by
      refine ⟨a + 1, ?_⟩
      rw [← hu]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [Nat.add_sub_cancel_left]
      ring
    have od : Odd (a * (a - 1) + 1) := by
      rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · rw [h, zero_mul]; decide
      · rw [h, show (a - 1) % 2 = 0 by omega]
    have he := (((Nat.coprime_two_right.mpr od).pow_right u).eq_one_of_dvd hd)
    have ao : a = 1 := by
      by_contra! ne
      have : 0 < a * (a - 1) := Nat.mul_pos le (by omega)
      omega
    subst a
    left
    exact ⟨rfl, rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) eq.symm⟩
  have h8 := cancel odd d
  have hfact : b ^ 8 - 1 = ((b ^ 2) ^ 2 + 1) * ((b ^ 2 + 1) * (b ^ 2 - 1)) := by
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b ^ 2 from pow_pos hb _)
    rw [show b ^ 8 = (b ^ 2) ^ 4 by ring, hx, Nat.add_sub_cancel_left,
      Nat.sub_eq_iff_eq_add (by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) (1 + x)])]
    ring
  rw [hfact] at h8
  have h4 := strip odd.pow h8
  rw [mul_left_comm] at h4
  have bound := Nat.le_of_dvd (show 0 < 2 * (2 * (b ^ 2 - 1)) by
    have : 0 < b ^ 2 - 1 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) b; omega
    positivity) (strip odd h4)
  have b3 : b = 3 := by
    have lt : b < 4 := by
      by_contra! ge
      nlinarith [Nat.mul_le_mul_right (b ^ 2) ge, Nat.sub_le (b ^ 2) 1]
    rw [Nat.odd_iff] at odd
    omega
  subst b
  norm_num at bound hv
  have vl : 5 ≤ v := by
    by_contra! lt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ 4 by omega)
    omega
  have vv := Nat.pow_le_pow_right (by decide : 0 < 2) vl
  have a5 : a = 5 := by omega
  subst a
  right
  exact ⟨rfl, rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) eq.symm⟩

public theorem solution (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    (a ^ 3 + b) * (b ^ 3 + a) = 2 ^ c ↔
    (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 5 ∧ b = 3 ∧ c = 12) ∨ (a = 3 ∧ b = 5 ∧ c = 12) := by
  constructor
  · intro eq
    rcases le_total b a with le | le
    · rcases ordered hb le eq with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rw [mul_comm] at eq
      rcases ordered ha le eq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end Bariz.Turkey.JTST2014.P6
