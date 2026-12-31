module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Turkey EGMO Team Selection Test 2025, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3496649p33954192)

## Restatement

Find all positive integers $n$ for which
$$
\frac{3+\sqrt{4n+9}}{2}
$$
is the sixth smallest positive divisor of $n$.

## Solution

**Answer.** $208$ and $304$.

Call the sixth divisor $d$. Then $d\ge 6$, and squaring $2d-3=\sqrt{4n+9}$
gives $n=d(d-3)$. For $d=6,7,\ldots,11$ the numbers of divisors of $d(d-3)$
below $d$ are $3,3,4,4,4,4$, respectively. So $d\ge 12$.

Write the even one of $d,d-3$ as $2m$ and the odd one as $b$. Then $m\ge 5$.
We already know four distinct divisors below $d$,
$$
1,\quad 2,\quad m,\quad d-3.
$$
There must be exactly one more. If $m$ is even, both $4$ and $m/2$ must be
that extra divisor. Hence $m=8$.

Suppose $m$ is odd. If $q\mid mb$ and $1<q<m$, then $q$ and $2q$ give two
extra divisors. Indeed, $q$ is odd, and $2q<2m$ rules out the only even
factor among $d,d-3$. So every divisor of $mb$ greater than one is at least $m$.
It follows that $m$ and $b$ are both prime, since both are less than $3m\le m^2$
and any composite divisor would be at least $m^2$.

But the only positive multiple of $b$ that could be below $d$ is $b$ itself.
Thus the extra divisor must divide $2m$, whose only divisors are $1,2,m,2m$.
None can be the extra divisor, a contradiction.

Consequently $2m=16$, so $d=16$ or $19$. Both work. The first six divisors
of $208$ are $1,2,4,8,13,16$, and those of $304$ are $1,2,4,8,16,19$. $\square$
-/

namespace Bariz.Turkey.GTST2025.P4

open Finset

/-- The positive divisors of n strictly below d. -/
@[expose] public def smaller (n d : ℕ) : Finset ℕ :=
  {x ∈ Ico 1 d | x ∣ n}

/-- The given real number is a divisor with exactly five positive divisors below it. -/
@[expose] public def IsSolution (n : ℕ) : Prop :=
  0 < n ∧ ∃ d : ℕ, (d : ℝ) = (3 + Real.sqrt (4 * n + 9)) / 2 ∧ d ∣ n ∧ #(smaller n d) = 5

variable {n d m b x : ℕ}

/-- Squaring the proposed value of the divisor gives the two factors of n. -/
lemma formula_iff (hd : 3 ≤ d) :
    (d : ℝ) = (3 + Real.sqrt (4 * n + 9)) / 2 ↔ n = d * (d - 3) := by
  have ge : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have root : (d : ℝ) = (3 + Real.sqrt (4 * n + 9)) / 2 ↔
      Real.sqrt (4 * n + 9) = 2 * d - 3 := by
    constructor <;> intro h <;> linarith
  rw [root, Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)]
  have cast : n = d * (d - 3) ↔ (n : ℝ) = d * ((d : ℝ) - 3) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← Nat.cast_sub hd, ← Nat.cast_mul, Nat.cast_inj]
  rw [cast]
  constructor <;> intro h <;> linarith

/-- Five smaller positive integers require d ≥ 6. Check d = 6 through 11 directly. -/
lemma large_divisor (count : #(smaller n d) = 5)
    (value : (d : ℝ) = (3 + Real.sqrt (4 * n + 9)) / 2) :
    12 ≤ d ∧ n = d * (d - 3) := by
  have bound : #(smaller n d) ≤ #(Ico 1 d) := card_le_card (filter_subset _ _)
  rw [Nat.card_Ico, count] at bound
  have prod := (formula_iff (by omega)).mp value
  refine ⟨?_, prod⟩
  by_contra! small
  have lo : 6 ≤ d := by omega
  rw [prod] at count
  interval_cases d <;> exact absurd count (by decide)

/-- The one remaining divisor after accounting for 1, 2, m and d−3. -/
def Extra (n d m x : ℕ) : Prop :=
  2 < x ∧ x < d ∧ x ∣ n ∧ x ≠ m ∧ x ≠ d - 3

lemma one_extra (large : 12 ≤ d) (count : #(smaller n d) = 5)
    (even : 2 * m = d ∨ 2 * m = d - 3) (he : 2 * m ∣ n) (ha : d - 3 ∣ n) :
    ∃! x, Extra n d m x := by
  have hm : m ∣ n := (Nat.dvd_mul_left m 2).trans he
  let known : Finset ℕ := {1, 2, m, d - 3}
  have sub : known ⊆ smaller n d := by
    intro y hy
    simp only [known, mem_insert, mem_singleton] at hy
    rw [smaller, mem_filter, mem_Ico]
    refine ⟨by omega, ?_⟩
    rcases hy with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact (Nat.dvd_mul_right 2 m).trans he
    · exact hm
    · exact ha
  have four : #known = 4 := by
    simp (disch := simp only [mem_insert, mem_singleton]; omega) [known, card_insert_of_notMem]
  obtain ⟨x, hx⟩ := card_eq_one.mp (show #(smaller n d \ known) = 1 by
    rw [card_sdiff_of_subset sub, count, four])
  have only_extra (y : ℕ) : Extra n d m y ↔ y = x := by
    rw [← mem_singleton, ← hx]
    simp only [Extra, mem_sdiff, smaller, mem_filter, mem_Ico, known, mem_insert, mem_singleton]
    omega
  exact ⟨x, (only_extra x).mpr rfl, fun y => (only_extra y).mp⟩

/-- If m is even, both 4 and m/2 must be the unique extra divisor. -/
lemma even_half (large : 12 ≤ d) (even : 2 * m = d ∨ 2 * m = d - 3)
    (div : 2 * m ∣ n) (unique : ∃! x, Extra n d m x) (hm : 2 ∣ m) : m = 8 := by
  obtain ⟨k, hk⟩ := hm
  have four : 4 ∣ n := (show 4 ∣ 2 * m from ⟨k, by omega⟩).trans div
  have half : k ∣ n := (show k ∣ 2 * m from ⟨4, by omega⟩).trans div
  have eq : 4 = k := unique.unique
    ⟨by omega, by omega, four, by omega, by omega⟩
    ⟨by omega, by omega, half, by omega, by omega⟩
  omega

/-- If m is odd, any divisor q of mb with 1 < q < m would give two extras, q and 2q. -/
lemma no_small_factor (large : 12 ≤ d) (even : 2 * m = d ∨ 2 * m = d - 3)
    (prod : n = 2 * m * b) (unique : ∃! x, Extra n d m x)
    (hm : m % 2 = 1) (hb : b % 2 = 1) :
    ∀ q, q ∣ m * b → q < m → q = 1 := by
  intro q hq lt
  have odd : (m * b) % 2 = 1 := by rw [Nat.mul_mod, hm, hb]
  have oddq : ¬2 ∣ q := fun h => (show ¬2 ∣ m * b by omega) (h.trans hq)
  by_contra ne
  have twice : 2 * q ∣ n := by
    rw [prod, Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left 2 hq
  have div := (Nat.dvd_mul_left q 2).trans twice
  have eq : q = 2 * q := unique.unique
    ⟨by omega, by omega, div, by omega, by omega⟩
    ⟨by omega, by omega, twice, by omega, by omega⟩
  omega

/-- A composite divisor would be at least m², since both factors are at least m. -/
lemma prime_of_no_small_factor {a : ℕ} (hm : 3 ≤ m)
    (no_small : ∀ q, q ∣ m * b → q < m → q = 1)
    (div : a ∣ m * b) (lo : 2 ≤ a) (hi : a < 3 * m) : a.Prime := by
  by_contra composite
  obtain ⟨u, v, hu, hv, eq⟩ := (Nat.not_prime_iff_exists_mul_eq lo).mp composite
  have lower {r s : ℕ} (mul : r * s = a) (lt : s < a) : m ≤ r := by
    by_contra! small
    have := no_small r ((show r ∣ a from ⟨s, mul.symm⟩).trans div) small
    rw [this, one_mul] at mul
    omega
  have hu' := lower eq hv
  have hv' := lower ((Nat.mul_comm v u).trans eq) hu
  exact hi.not_ge (eq ▸ Nat.mul_le_mul (hm.trans hu') hv')

/-- With m and b both prime there is no room for an extra divisor at all. -/
lemma no_extra_of_primes (large : 12 ≤ d) (even : 2 * m = d ∨ 2 * m = d - 3)
    (odd : b = d ∨ b = d - 3) (prod : n = 2 * m * b)
    (pm : m.Prime) (pb : b.Prime) (extra : Extra n d m x) : False := by
  obtain ⟨lo, hi, div, ne, ne'⟩ := extra
  have nb : ¬b ∣ x := by
    intro h
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
    omega
  rw [prod] at div
  have sub : x ∣ 2 * m := (pb.coprime_iff_not_dvd.mpr nb).symm.dvd_of_dvd_mul_right div
  have lt : x < m := by
    by_contra! ge
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) sub (by omega)
    omega
  have nm : ¬m ∣ x := fun h => lt.not_ge (Nat.le_of_dvd (by omega) h)
  have small : x ∣ 2 := (pm.coprime_iff_not_dvd.mpr nm).symm.dvd_of_dvd_mul_right sub
  exact lo.not_ge (Nat.le_of_dvd (by decide) small)

/-- Of the two factors d and d−3, the even one must be 16. -/
lemma even_factor (large : 12 ≤ d) (prod : n = d * (d - 3))
    (count : #(smaller n d) = 5) : d = 16 ∨ d = 19 := by
  obtain ⟨m, b, cases⟩ : ∃ m b : ℕ, (2 * m = d ∧ b = d - 3) ∨ (2 * m = d - 3 ∧ b = d) := by
    rcases show 2 ∣ d ∨ 2 ∣ d - 3 by omega with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, d - 3, Or.inl ⟨hm.symm, rfl⟩⟩
    · exact ⟨m, d, Or.inr ⟨hm.symm, rfl⟩⟩
  have even : 2 * m = d ∨ 2 * m = d - 3 := by omega
  have fact : n = 2 * m * b := by
    rcases cases with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [e, prod]
    · rw [e, prod, Nat.mul_comm]
  have he : 2 * m ∣ n := fact ▸ Nat.dvd_mul_right _ _
  have ha : d - 3 ∣ n := prod ▸ Nat.dvd_mul_left _ _
  have unique := one_extra large count even he ha
  by_cases hm : 2 ∣ m
  · have := even_half large even he unique hm
    omega
  · have no_small := no_small_factor large even fact unique (by omega) (by omega)
    have pm := prime_of_no_small_factor (by omega) no_small (Nat.dvd_mul_right m b)
      (by omega) (by omega)
    have pb := prime_of_no_small_factor (by omega) no_small (Nat.dvd_mul_left b m)
      (by omega) (by omega)
    obtain ⟨x, extra⟩ := unique.exists
    exact (no_extra_of_primes large even (by omega) fact pm pb extra).elim

public theorem solution (n : ℕ) : IsSolution n ↔ n = 208 ∨ n = 304 := by
  constructor
  · rintro ⟨_, d, value, _, count⟩
    obtain ⟨large, prod⟩ := large_divisor count value
    rcases even_factor large prod count with rfl | rfl <;> rw [prod] <;> decide
  · rintro (rfl | rfl)
    · exact ⟨by decide, 16, (formula_iff (by decide)).mpr (by decide), by decide, by decide⟩
    · exact ⟨by decide, 19, (formula_iff (by decide)).mpr (by decide), by decide, by decide⟩

end Bariz.Turkey.GTST2025.P4
