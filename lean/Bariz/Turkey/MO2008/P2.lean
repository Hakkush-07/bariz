module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2008, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h242919p1336387)

## Restatement

In each part, find all primes $p$ for which the given expression is a
perfect square.

(a) $\dfrac{7^{p-1}-1}{p}$.

(b) $\dfrac{11^{p-1}-1}{p}$.

## Solution

**Answer.** (a) $p=3$. (b) There are no such primes.

Neither expression works for $p=2$. For an odd prime write $p=2k+1$.
If $u^2-1=pz^2$ with $u$ odd, $z$ must be even and the consecutive
integers $(u-1)/2,(u+1)/2$ have product $p(z/2)^2$. By coprimality
one is a square and the other is $p$ times a square. This observation
also holds for $p=2$, since $4\mid u^2-1$ forces $2\mid z$.

(a) Take $u=7^k$. Since $2x^2\equiv-1\pmod7$ is impossible, we have
$$
7^k-1=2px^2,\qquad 7^k+1=2y^2.
$$
For $p\ne3$ the first equality gives $3\mid x$, hence
$7^k\equiv1\pmod9$ and $3\mid k$. Put $v=7^{k/3}$. Now
$$
y^2=\frac{v+1}2(v^2-v+1).
$$
The factors are coprime since a common divisor would divide $3$ and
$v\equiv1\pmod3$. But the second factor lies strictly between
$(v-1)^2$ and $v^2$. This leaves $p=3$, which gives $16$.

(b) Take $u=11^k$. This time $2y^2\equiv1\pmod{11}$ is impossible,
so $11^k-1=2x^2$ and $p\mid11^k+1$. Thus $x^2\equiv-1\pmod p$,
forcing $p\equiv1\pmod4$. Write $v=11^{k/2}$. Applying the observation
to $v^2-1=2x^2$ gives either $v+1=2t^2$, impossible modulo $11$,
or $v+1=4t^2$. The latter gives $(2t-1)(2t+1)=v$, impossible since
the smaller factor would divide $2$ as well as $v$, forcing $t=1$
and $v=3<11$. $\square$
-/

namespace Bariz.Turkey.MO2008.P2

private lemma splitProduct {p a b z : ℕ} (hp : p.Prime) (co : a.Coprime b)
    (h : a * b = p * z ^ 2) (ha : p ∣ a) :
    ∃ x y : ℕ, a = p * x ^ 2 ∧ b = y ^ 2 := by
  obtain ⟨u, rfl⟩ := ha
  have eq : u * b = z ^ 2 := by rw [mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have cop := co.of_dvd_left (dvd_mul_left u p)
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) eq
  rw [mul_comm] at eq
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one) eq
  exact ⟨x, y, by rw [hx], hy⟩

private lemma splitOdd {p u z : ℕ} (hp : p.Prime) (hu : Odd u)
    (h : u ^ 2 = p * z ^ 2 + 1) :
    ∃ x y : ℕ, (u = 2 * p * x ^ 2 + 1 ∧ u + 1 = 2 * y ^ 2) ∨
      (u = 2 * x ^ 2 + 1 ∧ u + 1 = 2 * p * y ^ 2) := by
  obtain ⟨a, rfl⟩ := hu
  have h4 : 4 ∣ p * z ^ 2 := ⟨a * (a + 1), by nlinarith⟩
  have ev : 2 ∣ z := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ z ^ 2 by omega)
    · exact Nat.prime_two.dvd_of_dvd_pow
        ((Nat.prime_two.dvd_mul.mp (show 2 ∣ p * z ^ 2 by omega)).resolve_left (by omega))
  obtain ⟨t, rfl⟩ := ev
  have eq : a * (a + 1) = p * t ^ 2 := by nlinarith
  have co : a.Coprime (a + 1) := Nat.coprime_self_add_right.mpr (by simp)
  rcases hp.dvd_mul.mp (show p ∣ a * (a + 1) by rw [eq]; exact dvd_mul_right _ _) with d | d
  · obtain ⟨x, y, hx, hy⟩ := splitProduct hp co eq d
    exact ⟨x, y, .inl ⟨by rw [hx]; ring, by omega⟩⟩
  · rw [mul_comm a] at eq
    obtain ⟨y, x, hy, hx⟩ := splitProduct hp co.symm eq d
    exact ⟨x, y, .inr ⟨by rw [hx], by linarith⟩⟩

private lemma noCube {v y : ℕ} (hv : 1 < v) (ho : Odd v) (hm : v % 3 = 1)
    (h : v ^ 3 + 1 = 2 * y ^ 2) : False := by
  let b := v ^ 2 + 1 - v
  have eb : b + v = v ^ 2 + 1 := Nat.sub_add_cancel (by nlinarith)
  have co : (v + 1).Coprime b := by
    apply Nat.coprime_of_dvd
    intro q hq h₁ h₂
    have a : q ∣ b + (v + 1) * 2 := dvd_add h₂ (dvd_mul_of_dvd_left h₁ _)
    rw [show b + (v + 1) * 2 = (v + 1) * v + 3 by nlinarith] at a
    have d : q ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h₁ v)).mpr a
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d
    subst q
    omega
  obtain ⟨a, ha⟩ := ho
  have e : v + 1 = (a + 1) * 2 := by omega
  have c := co.of_dvd_left (show a + 1 ∣ v + 1 from ⟨2, e⟩)
  have prod : b * (a + 1) = y ^ 2 := by
    have key : b * (v + 1) = v ^ 3 + 1 := by nlinarith [congrArg (· * v) eb]
    rw [e, ← mul_assoc, h] at key
    omega
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr c.symm.gcd_eq_one) prod
  have : v - 1 + 1 = v := by omega
  exact Nat.not_exists_sq' (m := v - 1) (n := b)
    (by nlinarith [congrArg (· ^ 2) this]) (by rw [this]; omega) ⟨u, hu.symm⟩

private lemma seven {p k z : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : (7 ^ k) ^ 2 = p * z ^ 2 + 1) : p = 3 := by
  by_contra ne
  obtain ⟨x, y, h₁ | h₂⟩ := splitOdd hp (show Odd (7 ^ k) from (by decide : Odd 7).pow) h
  · have one : 7 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
    have d : 3 ∣ 2 * p * x ^ 2 := by omega
    have dx := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp d).resolve_left
      (fun ht => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        ((Nat.prime_three.dvd_mul.mp ht).resolve_left (by decide))).symm))
    have d9 : 9 ∣ 2 * p * x ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
    have rem : 7 ^ k % 9 = 1 := by omega
    have eq : 7 ^ k ≡ 7 ^ (k % 3) [MOD 9] := by
      have t := (show 7 ^ 3 ≡ 1 [MOD 9] by decide).pow (k / 3)
      rw [one_pow, ← pow_mul] at t
      have r := t.mul_left (7 ^ (k % 3))
      rwa [← pow_add, Nat.mod_add_div, mul_one] at r
    have r : k % 3 = 0 := by
      have s : 7 ^ (k % 3) % 9 = 1 := Eq.trans eq.symm rem
      have := Nat.mod_lt k (by decide : 0 < 3)
      interval_cases k % 3 <;> norm_num at *
    obtain ⟨l, rfl⟩ := Nat.dvd_of_mod_eq_zero r
    have hz : 7 ^ l % 3 = 1 := by rw [Nat.pow_mod]; simp
    apply noCube (y := y) (Nat.one_lt_pow (by omega : l ≠ 0) (by decide : 1 < 7))
      ((by decide : Odd 7).pow) hz
    rw [← pow_mul, mul_comm l]
    exact h₁.2
  · have d : 7 ∣ 2 * x ^ 2 + 1 := h₂.1 ▸ dvd_pow_self 7 hk.ne'
    have z := (ZMod.natCast_eq_zero_iff _ 7).mpr d
    push_cast at z
    exact (show ∀ x : ZMod 7, 2 * x ^ 2 + 1 ≠ 0 by decide) _ z

private lemma noSquare {k u : ℕ} (hk : 0 < k) (eq : 11 ^ k + 1 = 2 * u ^ 2) : False := by
  have h := (ZMod.natCast_eq_zero_iff _ 11).mpr (dvd_pow_self 11 hk.ne')
  have hz := congrArg (fun n : ℕ => (n : ZMod 11)) eq
  push_cast at hz h
  rw [h, zero_add] at hz
  exact (show ∀ x : ZMod 11, 1 ≠ 2 * x ^ 2 by decide) _ hz

private lemma eleven {p k z : ℕ} (hp : p.Prime) (hk : 0 < k) (ep : p = 2 * k + 1)
    (h : (11 ^ k) ^ 2 = p * z ^ 2 + 1) : False := by
  obtain ⟨x, y, h₁ | h₂⟩ := splitOdd hp (show Odd (11 ^ k) from (by decide : Odd 11).pow) h
  · exact noSquare hk h₁.2
  have : Fact p.Prime := ⟨hp⟩
  have d : p ∣ 2 * (x ^ 2 + 1) := ⟨2 * y ^ 2, by nlinarith [h₂.1, h₂.2]⟩
  have dd := (hp.dvd_mul.mp d).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega)
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr dd
  push_cast at hz
  have mod := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)
  obtain ⟨l, eq⟩ : 2 ∣ k := by omega
  subst k
  have pos : 0 < l := by omega
  have hs : (11 ^ l) ^ 2 = 2 * x ^ 2 + 1 := by rw [← pow_mul, mul_comm l]; exact h₂.1
  obtain ⟨r, s, h₃ | h₄⟩ := splitOdd Nat.prime_two (show Odd (11 ^ l) from
    (by decide : Odd 11).pow) hs
  · exact noSquare pos h₃.2
  have a := Nat.one_lt_pow pos.ne' (by decide : 1 < 11)
  have b : 1 < 2 * s := by nlinarith [h₄.2]
  have f : (2 * s - 1) * (2 * s + 1) = 11 ^ l := by
    nlinarith [h₄.2, congrArg (· * (2 * s + 1)) (Nat.sub_add_cancel b.le)]
  have pr : Nat.Prime 11 := by decide
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow pr).mp (show 2 * s - 1 ∣ 11 ^ l from ⟨_, f.symm⟩)
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow pr).mp
    (show 2 * s + 1 ∣ 11 ^ l by rw [← f]; exact dvd_mul_left _ _)
  have vs : 0 < v := by by_contra! e; rw [Nat.eq_zero_of_le_zero e, pow_zero] at hv; omega
  have dv := dvd_pow_self 11 vs.ne'
  rw [← hv] at dv
  cases u with
  | zero => rw [pow_zero] at hu; omega
  | succ u =>
    have du := dvd_pow_self 11 (Nat.succ_ne_zero u)
    rw [← hu] at du
    omega

@[expose] public def Works (q p : ℕ) := ∃ z : ℕ, q ^ (p - 1) = p * z ^ 2 + 1

public theorem solution {p : ℕ} (hp : p.Prime) :
    (Works 7 p ↔ p = 3) ∧ ¬Works 11 p := by
  rcases hp.eq_two_or_odd' with rfl | ⟨k, ep⟩
  · have bad (q : ℕ) (h : q = 7 ∨ q = 11) : ¬Works q 2 := by
      rintro ⟨z, hz⟩
      norm_num at hz
      rcases h with rfl | rfl <;> by_cases h : z ≤ 1 <;> by_cases u : z ≤ 2 <;> nlinarith
    exact ⟨iff_of_false (bad 7 (.inl rfl)) (by decide), bad 11 (.inr rfl)⟩
  have hk : 0 < k := by have := hp.two_le; omega
  have key (q : ℕ) (h : Works q p) : ∃ z : ℕ, (q ^ k) ^ 2 = p * z ^ 2 + 1 := by
    rw [Works, show p - 1 = k * 2 by omega, pow_mul] at h
    exact h
  constructor
  · constructor
    · intro w
      obtain ⟨z, hz⟩ := key 7 w
      exact seven hp hk hz
    · rintro rfl
      exact ⟨4, by decide⟩
  · intro w
    obtain ⟨z, hz⟩ := key 11 w
    exact eleven hp hk ep hz

end Bariz.Turkey.MO2008.P2
