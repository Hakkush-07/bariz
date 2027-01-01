module

public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2004, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h378494p2091056)

## Restatement

(a) For each $k=1,2,3$, determine whether there exists an integer $n$
such that $n^2-k$ has exactly ten positive divisors.

(b) Prove that $n^2-4$ never has exactly ten positive divisors.

## Solution

(a) Yes in each case. We have
$$
7^2-1=3\cdot2^4,\quad 235^2-2=23\cdot7^4,\quad
4936^2-3=13\cdot37^4.
$$
Each has $(1+1)(4+1)=10$ divisors.

(b) We may take $n\ge0$. The cases $n\le3$ are immediate.
Suppose $n\ge4$ and $n^2-4$ has ten positive divisors.

If $n$ is even, let $e$ be the exponent of $2$ in $n^2-4$.
Then $e+1$ divides $10$. If $4\mid n$, then $e=2$, impossible.
If $n\equiv2\pmod4$, then both $n-2$ and $n+2$ are divisible by $4$,
and one by $8$. Thus $e\ge5$, forcing $e=9$ and $n^2-4=2^9$.
But $516$ is not a square.

If $n$ is odd, $n-2$ and $n+2$ are coprime and greater than $1$.
Their divisor counts multiply to $10$, so one has two divisors and the
other five. Thus one is prime and the other is $q^4$ for a prime $q$.
This is impossible, since both
$$
q^4-4=(q^2-2)(q^2+2),\qquad
q^4+4=(q^2-2q+2)(q^2+2q+2)
$$
are composite. $\square$
-/

namespace Bariz.Turkey.MO2004.P3

open Finset

public def Ten (z : ℤ) : Prop := z ≠ 0 ∧ #z.natAbs.divisors = 10

private lemma prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    #(p ^ k).divisors = k + 1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma example_of {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p.Coprime q) (eq : n = p * q ^ 4) : #(n.divisors) = 10 := by
  rw [eq, (h.pow_right 4).card_divisors_mul, prime_power hq]
  have e := prime_power hp 1
  rw [pow_one] at e
  rw [e]

private lemma factor {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    #m.divisors = (m.factorization p + 1) * #(m / p ^ m.factorization p).divisors := by
  have h := ((Nat.coprime_ordCompl hp hm).pow_left (m.factorization p)).card_divisors_mul
  rwa [Nat.ordProj_mul_ordCompl_eq_self, prime_power hp] at h

private lemma exact_power {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (eq : #m.divisors = m.factorization p + 1) : m = p ^ m.factorization p := by
  have e := factor hm hp
  rw [eq] at e
  have one : m / p ^ m.factorization p = 1 := by
    apply (Nat.divisors_card_eq_one_iff _).mp
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (e.symm.trans (Nat.mul_one _).symm)
  have f := Nat.ordProj_mul_ordCompl_eq_self m p
  rw [one, mul_one] at f
  exact f.symm

private lemma few {m k : ℕ} (hm : 1 < m) (hk : (k + 1).Prime)
    (h : #m.divisors = k + 1) : ∃ p, Nat.Prime p ∧ m = p ^ k := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have nz : m ≠ 0 := by omega
  have ge := (hp.dvd_iff_one_le_factorization nz).mp hd
  have div : m.factorization p + 1 ∣ k + 1 := by
    rw [← h, factor nz hp]
    exact dvd_mul_right _ _
  have eq := ((Nat.dvd_prime hk).mp div).resolve_left (by omega)
  exact ⟨p, hp, by rw [← Nat.succ.inj eq]; exact exact_power nz hp (h.trans eq.symm)⟩

private lemma composite {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p + 4 = q ^ 4 ∨ p = q ^ 4 + 4) : False := by
  have b := hq.two_le
  have not_factor (x y : ℕ) (hx : 1 < x) (hy : 1 < y) (eq : p = x * y) : False := by
    have div : x ∣ p := by rw [eq]; exact dvd_mul_right _ _
    have := ((Nat.dvd_prime hp).mp div).resolve_left hx.ne'
    nlinarith
  rcases h with h | h
  · have lo : 4 ≤ q ^ 2 := by nlinarith
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le lo
    have e : p = (t + 2) * (t + 6) := by
      rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ht] at h
      linarith
    exact not_factor _ _ (by omega) (by omega) e
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le b
    apply not_factor ((2 + t) ^ 2 + 2 * (2 + t) + 2) (t ^ 2 + 2 * t + 2)
    · omega
    · omega
    · rw [h]; ring

private lemma odd_case (a : ℕ) (ha : 1 < a) (odd : Odd a)
    (h : #(a * (a + 4)).divisors = 10) : False := by
  have cop : a.Coprime (a + 4) :=
    Nat.coprime_self_add_right.mpr ((Nat.coprime_two_right.mpr odd).pow_right 2)
  rw [cop.card_divisors_mul] at h
  have ne : #a.divisors ≠ 1 := fun e ↦ ha.ne' ((Nat.divisors_card_eq_one_iff _).mp e)
  have ne' : #(a + 4).divisors ≠ 1 := by rw [Ne, Nat.divisors_card_eq_one_iff]; omega
  have lo : #a.divisors ≤ 10 := Nat.le_of_dvd (by decide) ⟨_, h.symm⟩
  have lo' : #(a + 4).divisors ≤ 10 :=
    Nat.le_of_dvd (by decide) ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩
  have check : ∀ i j : Fin 11, i.val * j.val = 10 → i.val ≠ 1 → j.val ≠ 1 →
      (i.val = 2 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 2) := by decide +kernel
  rcases check ⟨_, Nat.lt_succ_of_le lo⟩ ⟨_, Nat.lt_succ_of_le lo'⟩ h ne ne' with ⟨l, r⟩ | ⟨l, r⟩
  · obtain ⟨p, hp, e⟩ := few (k := 1) ha (by decide) l
    obtain ⟨q, hq, f⟩ := few (k := 4) (by omega : 1 < a + 4) (by decide) r
    rw [pow_one] at e
    exact composite hp hq (.inl (by rw [← e, f]))
  · obtain ⟨q, hq, f⟩ := few (k := 4) ha (by decide) l
    obtain ⟨p, hp, e⟩ := few (k := 1) (by omega : 1 < a + 4) (by decide) r
    rw [pow_one] at e
    exact composite hp hq (.inr (by rw [← e, f]))


private lemma even_case (a : ℕ) (ha : 1 < a) (even : Even a)
    (h : #(a * (a + 4)).divisors = 10) : False := by
  let m := a * (a + 4)
  have nz : m ≠ 0 := by unfold m; positivity
  change #m.divisors = 10 at h
  have hd : m.factorization 2 + 1 ∣ 10 := by
    rw [← h, factor nz Nat.prime_two]
    exact dvd_mul_right _ _
  obtain ⟨b, hb⟩ := even
  have he : m = 4 * (b * (b + 2)) := by unfold m; rw [hb]; ring
  have le : 2 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
      (by rw [he]; exact dvd_mul_right 4 _)
  have lt := Nat.le_of_dvd (by decide) hd
  have check : ∀ i : Fin 10, 2 ≤ i.val → i.val + 1 ∣ 10 → i.val = 4 ∨ i.val = 9 := by
    decide
  have alternatives : m.factorization 2 = 4 ∨ m.factorization 2 = 9 := check ⟨_, lt⟩ le hd
  rcases alternatives with e | e
  · have h₈ := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr
      (by omega : 3 ≤ m.factorization 2)
    rw [he] at h₈
    have d : 2 ∣ b * (b + 2) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h₈
    have db : 2 ∣ b := by rcases Nat.prime_two.dvd_mul.mp d with h' | h' <;> omega
    obtain ⟨c, hc⟩ := db
    have dc : 2 ∣ c * (c + 1) := Nat.prime_two.dvd_mul.mpr (by omega)
    obtain ⟨k, hk⟩ := dc
    have d₅ : 2 ^ 5 ∣ m := by
      refine ⟨k, ?_⟩
      rw [he, hc]
      linarith only [hk]
    have := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp d₅
    omega
  · have eq := exact_power nz Nat.prime_two (by omega)
    rw [e] at eq
    change a * (a + 4) = 512 at eq
    by_cases small : a ≤ 20 <;> nlinarith

private lemma four (n : ℤ) : ¬ Ten (n ^ 2 - 4) := by
  rintro ⟨_, h⟩
  let k := n.natAbs
  have e : (n ^ 2 - 4).natAbs = ((k : ℤ) ^ 2 - 4).natAbs := by
    unfold k
    rw [Int.natCast_natAbs, sq_abs]
  rw [e] at h
  by_cases small : k ≤ 3
  · interval_cases k <;> revert h <;> decide +kernel
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
  have eq : (k : ℤ) ^ 2 - 4 = ↑(a * (a + 4)) := by rw [ha]; push_cast; ring
  rw [eq, Int.natAbs_natCast] at h
  rcases Nat.even_or_odd a with ev | od
  · exact even_case a (by omega) ev h
  · exact odd_case a (by omega) od h

public theorem solution :
    (∀ k : ℤ, 1 ≤ k → k ≤ 3 → ∃ n : ℤ, Ten (n ^ 2 - k)) ∧
    ∀ n : ℤ, ¬ Ten (n ^ 2 - 4) := by
  refine ⟨?_, four⟩
  intro k lo hi
  interval_cases k
  · exact ⟨7, by decide, example_of (p := 3) (q := 2) (by decide) (by decide)
      (by decide) (by decide)⟩
  · exact ⟨235, by decide, example_of (p := 23) (q := 7) (by decide) (by decide)
      (by decide) (by decide)⟩
  · exact ⟨4936, by decide, example_of (p := 13) (q := 37) (by decide) (by decide)
      (by decide) (by decide)⟩

end Bariz.Turkey.MO2004.P3
