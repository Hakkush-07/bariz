module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2017, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455798p8375130)

## Restatement

Find all pairs of primes $(p,q)$ such that both
$$
\frac{(2p^2-1)^q+1}{p+q}
\qquad\text{and}\qquad
\frac{(2q^2-1)^p+1}{p+q}
$$
are integers.

## Solution

**Answer.** $(p,p)$ for every odd prime $p$.

Work modulo $p+q$. Since $p\equiv-q$, the two bases are congruent.
Writing $a=2p^2-1$, we have $a^p\equiv a^q\equiv-1$.

Suppose $p\ne q$. Then $a^{2p}\equiv a^{2q}\equiv1$, so the order
of $a$ divides $\gcd(2p,2q)=2$. Thus $a^2\equiv1$. At least one of
$p,q$ is odd, so $a\equiv-1$. This means that $p+q$ divides $2p^2$.
But $\gcd(p+q,p)=1$, forcing $p+q\mid2$, a contradiction.

For $p=q$, we have $2p^2-1\equiv-1\pmod{2p}$. Thus the condition
holds for every odd prime and fails for $p=2$. $\square$
-/

namespace Bariz.Turkey.GTST2017.P6

private lemma cast {p m : ℕ} (hp : p.Prime) (q : ℕ) :
    m ∣ (2 * p ^ 2 - 1) ^ q + 1 ↔ (2 * (p : ZMod m) ^ 2 - 1) ^ q = -1 := by
  have h : 1 ≤ 2 * p ^ 2 := by nlinarith [hp.two_le]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_eq_zero_iff_eq_neg]

private lemma common {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (a : ZMod (p + q)) (h₁ : a ^ p = -1) (h₂ : a ^ q = -1) : a = -1 := by
  have first : a ^ (2 * p) = 1 := by rw [mul_comm, pow_mul, h₁]; simp
  have second : a ^ (2 * q) = 1 := by rw [mul_comm, pow_mul, h₂]; simp
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one first) (orderOf_dvd_of_pow_eq_one second)
  rw [Nat.gcd_mul_left, ((Nat.coprime_primes hp hq).mpr hne).gcd_eq_one, mul_one] at d
  have sq : a ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp d
  obtain ⟨r, hr, he⟩ : ∃ r : ℕ, Odd r ∧ a ^ r = -1 := by
    by_cases h : p = 2
    · exact ⟨q, hq.odd_of_ne_two (by omega), h₂⟩
    · exact ⟨p, hp.odd_of_ne_two h, h₁⟩
  obtain ⟨k, rfl⟩ := hr
  rwa [pow_succ, pow_mul, sq, one_pow, one_mul] at he

public theorem solution (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (p + q ∣ (2 * p ^ 2 - 1) ^ q + 1 ∧ p + q ∣ (2 * q ^ 2 - 1) ^ p + 1) ↔
    p = q ∧ Odd p := by
  rw [cast hp, cast hq]
  have e : (p : ZMod (p + q)) = -q := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_self]
  have same : (q : ZMod (p + q)) ^ 2 = (p : ZMod (p + q)) ^ 2 := by
    rw [e, neg_sq]
  rw [same]
  by_cases h : p = q
  · subst q
    have z : (2 : ZMod (p + p)) * (p : ZMod (p + p)) ^ 2 = 0 := by
      rw [sq, ← mul_assoc, two_mul, ← Nat.cast_add, ZMod.natCast_self, zero_mul]
    rw [z, zero_sub, and_self, and_iff_right rfl]
    constructor
    · intro he
      apply hp.odd_of_ne_two
      rintro rfl
      exact (by decide : (-1 : ZMod (2 + 2)) ^ 2 ≠ -1) he
    · exact fun odd => odd.neg_one_pow
  · refine iff_of_false ?_ (fun a => h a.1)
    rintro ⟨u, v⟩
    have eq := common hp hq h _ v u
    have dvd : p + q ∣ 2 * p ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      simpa using sub_eq_iff_eq_add.mp eq
    have co : (p + q).Coprime p := Nat.coprime_self_add_left.mpr
      ((Nat.coprime_primes hp hq).mpr h).symm
    have le := Nat.le_of_dvd (by decide : 0 < 2) ((co.pow_right 2).dvd_of_dvd_mul_right dvd)
    have lp := hp.two_le
    have := hq.two_le
    omega

end Bariz.Turkey.GTST2017.P6
