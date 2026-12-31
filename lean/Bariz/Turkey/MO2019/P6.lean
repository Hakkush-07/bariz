module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2019, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974975p13702168)

## Restatement

Let $n>2$ be an integer. We call an integer $a$ $n$-separating if for some
positive integer $d$ we have
$$
a^d\equiv1\pmod n,\qquad 1+a+\cdots+a^{d-1}\not\equiv0\pmod n.
$$
The defect of $n$ is the number of integers $0<a<n$ coprime to $n$
which are not $n$-separating. Determine all $n$ of minimum defect.

## Solution

**Answer.** The minimum is $1$, attained by $2^k$ and $3\cdot2^k$
among the integers greater than $2$.

Write $S_d=1+a+\cdots+a^{d-1}$. The residue $-1$ is never separating,
since $a^d\equiv1$ then forces $d$ even and $S_d\equiv0$.

Write $n=2^k m$ with $m$ odd. First suppose $m=1$ or $3$. Take a unit
$a$ other than $-1$. We have $a^2\equiv1\pmod m$. If $2^k\mid a+1$,
then $d=2$ works, as $n\nmid a+1$.

Otherwise $a$ is odd. Start with $d=2$ and keep doubling it. Since
$$
S_{2d}=S_d(1+a^d),\qquad a^d\equiv1\pmod4,
$$
the exponent of $2$ in $S_d$ increases by exactly one each time.
We start below $k$, so we can stop when this exponent is $k-1$.
Then $2^k\mid(a-1)S_d=a^d-1$, and $m\mid a^d-1$ since $d$ is even.
Thus $a$ is separating.

Conversely suppose $m>3$ and the defect is $1$. By the Chinese
remainder theorem take $a\equiv-1\pmod{2^k}$ and $a\equiv2\pmod m$.
This is a unit different from $-1$, so it must be separating. Its
witness $d$ is odd. Indeed $m\mid S_d$ since $a-1\equiv1\pmod m$,
and for even $d$ we would also have $2^k\mid S_d$.

It follows that $2^d\equiv1\pmod m$, so $3\nmid m$. Now take
$b\equiv-1\pmod{2^k}$ and $b\equiv-2\pmod m$. Again this is a unit
different from $-1$, and $\gcd(b-1,m)=1$ since $3\nmid m$. Thus it
must have an odd witness $e$ too. But raising $2^d\equiv1$ to the
power $e$ and $(-2)^e\equiv1$ to the power $d$ gives $1\equiv-1\pmod m$,
a contradiction. $\square$
-/

namespace Bariz.Turkey.MO2019.P6

open Finset

variable {a b d k m n q : ℕ}

@[expose] public def S (a d : ℕ) := ∑ i ∈ range d, a ^ i

@[expose] public def Separating (n a : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ a ^ d ≡ 1 [MOD n] ∧ ¬ n ∣ S a d

open scoped Classical in
public noncomputable def exceptions (n : ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun a => a.Coprime n ∧ ¬Separating n a

@[expose] public noncomputable def defect (n : ℕ) := (exceptions n).card

private lemma mem : a ∈ exceptions n ↔ 1 ≤ a ∧ a < n ∧ a.Coprime n ∧ ¬Separating n a := by
  classical
  rw [exceptions, mem_filter, mem_Ico, and_assoc]

private lemma telescope (ha : 1 ≤ a) : a ^ d ≡ 1 [MOD n] ↔ n ∣ S a d * (a - 1) := by
  have e : S a d * (a - 1) + 1 = a ^ d := by
    simpa [S, Nat.sub_add_cancel ha] using geom_sum_mul_add (a - 1) d
  rw [← e]
  exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by simpa using h)),
    fun h => by simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_right 1⟩

private lemma split_sum (a i j : ℕ) : S a (i + j) = S a i + a ^ i * S a j := by
  simp [S, sum_range_add, pow_add, mul_sum]

private lemma pair (a : ℕ) : S a 2 = a + 1 := geom_sum_two

private lemma even_sum (neg : n ∣ a + 1) (ed : Even d) : n ∣ S a d := by
  obtain ⟨i, rfl⟩ := ed
  induction i with
  | zero => simp [S]
  | succ i ih =>
    rw [show i + 1 + (i + 1) = (i + i) + 2 by omega, split_sum, pair]
    exact dvd_add ih (dvd_mul_of_dvd_right neg _)

private lemma minus_one (hn : 2 < n) : n - 1 ∈ exceptions n := by
  have eq := Nat.sub_add_cancel (show 1 ≤ n by omega)
  have co : (n - 1).Coprime n := by
    simpa only [eq] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n - 1))
  refine mem.mpr ⟨by omega, by omega, co, ?_⟩
  rintro ⟨d, _, e, bad⟩
  have neg : n ∣ n - 1 + 1 := by rw [eq]
  apply bad
  apply even_sum neg
  by_contra h
  obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.mp h
  have sq : (n - 1) ^ 2 ≡ 1 [MOD n] :=
    (telescope (by omega)).mpr (dvd_mul_of_dvd_left (by rw [pair]; exact neg) _)
  rw [pow_succ, pow_mul] at e
  have minus := (sq.pow i).mul_right (n - 1)
  rw [one_pow, one_mul] at minus
  have := (minus.symm.trans e).eq_of_lt_of_lt (by omega) (by omega)
  omega

public lemma lower (hn : 2 < n) : 1 ≤ defect n :=
  card_pos.mpr ⟨_, minus_one hn⟩

private lemma even_power (e : a ^ 2 ≡ 1 [MOD m]) (ed : Even d) : a ^ d ≡ 1 [MOD m] := by
  obtain ⟨i, rfl⟩ := ed
  rw [← two_mul, pow_mul]
  simpa using e.pow i

private lemma odd_square (h : Odd a) : a ^ 2 ≡ 1 [MOD 4] := by
  obtain ⟨i, rfl⟩ := h
  rw [show (2 * i + 1) ^ 2 = 4 * (i ^ 2 + i) + 1 by ring]
  exact Nat.ModEq.modulus_mul_add

/-- Starting from S₂, each doubling introduces exactly one new factor of two. -/
private lemma double (odd : Odd a) (k : ℕ) (nd : ¬2 ^ (k + 1) ∣ a + 1) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ 2 ^ k ∣ S a d ∧ ¬2 ^ (k + 1) ∣ S a d := by
  induction k with
  | zero => exact ⟨2, by decide, by decide, by simp, by rw [pair]; exact nd⟩
  | succ k ih =>
    by_cases stop : 2 ^ (k + 1) ∣ a + 1
    · exact ⟨2, by decide, by decide, by rw [pair]; exact stop, by rw [pair]; exact nd⟩
    obtain ⟨d, pos, ed, dv, no⟩ := ih stop
    have mod4 := even_power (odd_square odd) ed
    have t : ∃ r, Odd r ∧ a ^ d + 1 = 2 * r := by
      change a ^ d % 4 = 1 % 4 at mod4
      exact ⟨(a ^ d + 1)/2, Nat.odd_iff.mpr (by omega), by omega⟩
    obtain ⟨r, hr, eq⟩ := t
    have sum : S a (d + d) = 2 * (r * S a d) := by
      rw [split_sum, ← mul_assoc, ← eq]
      ring
    refine ⟨d + d, by omega, ⟨d, rfl⟩, ?_, ?_⟩
    · rw [sum, pow_succ']
      exact Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_right dv _)
    · rw [sum, pow_succ' 2 (k + 1)]
      exact fun h => no (((Nat.coprime_two_left.mpr hr).pow_left (k + 1)).dvd_of_dvd_mul_left
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))

private lemma small_odd (hm : m = 1 ∨ m = 3) (co : a.Coprime m) : a ^ 2 ≡ 1 [MOD m] := by
  rcases hm with rfl | rfl
  · exact Nat.modEq_one
  · have ne := Nat.prime_three.coprime_iff_not_dvd.mp co.symm
    rw [Nat.dvd_iff_mod_eq_zero] at ne
    have cases : a ≡ 1 [MOD 3] ∨ a ≡ 2 [MOD 3] := by unfold Nat.ModEq; omega
    rcases cases with h | h
    · exact h.pow 2
    · exact (h.pow 2).trans (by decide : 2 ^ 2 ≡ 1 [MOD 3])

private lemma enough (hn : 2 < 2 ^ k * m) (hm : m = 1 ∨ m = 3) :
    defect (2 ^ k * m) = 1 := by
  have odd : Odd m := by rcases hm with rfl | rfl <;> decide
  have co := (Nat.coprime_two_left.mpr odd).pow_left k
  apply le_antisymm _ (lower hn)
  suffices ∀ x ∈ exceptions (2 ^ k * m), x = 2 ^ k * m - 1 by
    exact card_le_one.mpr fun x hx y hy => (this x hx).trans (this y hy).symm
  intro a ha
  obtain ⟨pos, lt, unit, bad⟩ := mem.mp ha
  obtain ⟨ca, cm⟩ := Nat.coprime_mul_iff_right.mp unit
  have sq := small_odd hm cm
  by_contra diff
  apply bad
  by_cases neg : 2 ^ k ∣ a + 1
  · refine ⟨2, by decide, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, sq⟩, ?_⟩
    · rw [telescope pos, pair]
      exact dvd_mul_of_dvd_left neg _
    · rw [pair]
      exact fun h => (show a + 1 < 2 ^ k * m by omega).not_ge (Nat.le_of_dvd (by omega) h)
  cases k with
  | zero => exact (neg (by simp)).elim
  | succ k =>
    have oa := Nat.coprime_two_right.mp (ca.of_dvd_right (dvd_pow_self 2 (by omega)))
    obtain ⟨d, pd, ed, dv, no⟩ := double oa k neg
    refine ⟨d, pd, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, even_power sq ed⟩,
      fun h => no ((dvd_mul_right _ _).trans h)⟩
    rw [telescope pos, pow_succ]
    have := Nat.odd_iff.mp oa
    exact Nat.mul_dvd_mul dv (by omega)

/-- Prescribe the residue a modulo the odd part and −1 modulo the other part. -/
private lemma odd_witness (hq : 0 < q) (hm : 3 < m) (co : q.Coprime m)
    (one : defect (q * m) = 1) (ha : 1 ≤ a) (small : a + 1 < m)
    (ca : a.Coprime m) (prev : (a - 1).Coprime m) :
    ∃ d : ℕ, Odd d ∧ a ^ d ≡ 1 [MOD m] := by
  let x : ℕ := Nat.chineseRemainder co (q - 1) a
  have lt : x < q * m := Nat.chineseRemainder_lt_mul co _ _ hq.ne' (by omega)
  have hx : x ≡ q - 1 [MOD q] ∧ x ≡ a [MOD m] :=
    (Nat.chineseRemainder co (q - 1) a).property
  have unit : x.Coprime (q * m) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, hx.1.gcd_eq,
      ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_self_sub_left hq]
    exact ⟨Nat.coprime_one_left _, hx.2.gcd_eq.trans ca⟩
  have big : 2 < q * m := by nlinarith
  have pos : 1 ≤ x := by
    by_contra! hp
    rw [show x = 0 by omega, Nat.coprime_zero_left] at unit
    omega
  have sep : Separating (q * m) x := by
    by_contra bad
    have e := card_le_one.mp (show (exceptions (q * m)).card ≤ 1 from one.le)
      x (mem.mpr ⟨pos, lt, unit, bad⟩) _ (minus_one big)
    have neg : m ∣ x + 1 := by
      rw [e, Nat.sub_add_cancel (by omega)]
      exact dvd_mul_left _ _
    exact small.not_ge (Nat.le_of_dvd (by omega) (((hx.2.add_right 1).dvd_iff dvd_rfl).mp neg))
  obtain ⟨d, _, e, no⟩ := sep
  have em := e.of_dvd (dvd_mul_left m q)
  refine ⟨d, Nat.not_even_iff_odd.mp ?_, (hx.2.pow d).symm.trans em⟩
  intro ev
  have neg : q ∣ x + 1 := by
    rw [(hx.1.add_right 1).dvd_iff dvd_rfl, Nat.sub_add_cancel hq]
  have rel : (x - 1).Coprime m := (hx.2.sub_right pos ha).gcd_eq.trans prev
  exact no (co.mul_dvd_of_dvd_of_dvd (even_sum neg ev)
    (rel.symm.dvd_of_dvd_mul_right ((telescope pos).mp em)))

private lemma odd_sum (h : Odd d) (a b : ℕ) : a + b ∣ a ^ d + b ^ d := by
  exact_mod_cast h.add_dvd_pow_add_pow (a : ℤ) (b : ℤ)

private lemma necessary (odd : Odd m) (one : defect (2 ^ k * m) = 1) :
    m = 1 ∨ m = 3 := by
  by_contra other
  have big : 3 < m := by rw [Nat.odd_iff] at odd; omega
  have co := Nat.coprime_two_left.mpr odd
  have get (a : ℕ) := odd_witness (a := a) (show 0 < 2 ^ k by simp) big (co.pow_left k) one
  obtain ⟨d, od, ed⟩ := get 2 (by decide) big co (Nat.coprime_one_left _)
  have cm : ¬ 3 ∣ m := by
    intro dv
    have e := (ed.of_dvd dv).add_right 1
    have bad := (e.dvd_iff dvd_rfl).mp (by simpa using odd_sum od 2 1)
    exact (by decide : ¬3 ∣ 1 + 1) bad
  have unit := (Nat.coprime_self_sub_left (show 2 ≤ m by omega)).mpr co
  have prev : (m - 2 - 1).Coprime m := by
    rw [show m - 2 - 1 = m - 3 by omega, Nat.coprime_self_sub_left big.le]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr cm
  obtain ⟨e, oe, ee⟩ := get (m - 2) (by omega) (by omega) unit prev
  have power := (ed.pow e).add (ee.pow d)
  rw [← pow_mul, ← pow_mul, mul_comm e d, one_pow, one_pow] at power
  have dvd := odd_sum (od.mul oe) 2 (m - 2)
  rw [Nat.add_sub_of_le (show 2 ≤ m by omega)] at dvd
  have bad := (power.dvd_iff dvd_rfl).mp dvd
  exact (by omega : ¬ m ≤ 1 + 1) (Nat.le_of_dvd (by decide) bad)

public theorem solution (hn : 2 < n) :
    IsLeast {d | ∃ t : ℕ, 2 < t ∧ defect t = d} 1 ∧
      (defect n = 1 ↔ ∃ k : ℕ, n = 2 ^ k ∨ n = 3 * 2 ^ k) := by
  have three : defect 3 = 1 := enough (k := 0) (m := 3) (by decide) (.inr rfl)
  refine ⟨⟨⟨3, by decide, three⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact lower ht
  · constructor
    · obtain ⟨k, m, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
      intro one
      refine ⟨k, ?_⟩
      rcases necessary odd one with rfl | rfl
      · exact Or.inl (mul_one _)
      · exact Or.inr (mul_comm _ _)
    · rintro ⟨k, rfl | rfl⟩
      · simpa using enough (m := 1) (k := k) (by simpa using hn) (Or.inl rfl)
      · rw [mul_comm] at hn ⊢
        exact enough hn (Or.inr rfl)

end Bariz.Turkey.MO2019.P6
