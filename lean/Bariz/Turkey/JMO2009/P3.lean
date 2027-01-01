module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey Junior Mathematical Olympiad 2009, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517365p2910528)

## Restatement

The six positive divisors of $n$ in increasing order are
$1<a<b<c<d<n$. If the $(a-1)$-st divisor on this list is $(1+a+b)b$,
find the greatest possible value of $n$.

## Solution

**Answer.** $2009$.

Since $1+a+b$ is also a divisor and
$1<a<b<1+a+b<(1+a+b)b$, the index $a-1$ is $5$ or $6$. But the
smallest divisor greater than $1$ is prime, so $a=7$ and $n=b(b+8)$.

One of $b,b+8$ is divisible by $7$. Dividing it by $7$ gives a divisor of
$n$ strictly between $1$ and $b$, necessarily $7$. Thus either $b=49$
or $b+8=49$. The first case gives $3\mid57\mid n$, impossible. The
second gives $b=41$ and $n=2009$, whose divisors
$1,7,41,49,287,2009$ satisfy the conditions. $\square$
-/

namespace Bariz.Turkey.JMO2009.P3

@[expose] public def Works (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 1 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < n ∧
    (∀ t, t ∣ n ↔ t = 1 ∨ t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = n) ∧
    [1, a, b, c, d, n][a - 2]? = some ((1 + a + b) * b)

private lemma divisors (t : ℕ) (h : t ∣ 2009) :
    t = 1 ∨ t = 7 ∨ t = 41 ∨ t = 49 ∨ t = 287 ∨ t = 2009 := by
  have small (u : ℕ) (hu : u ∣ 7 ^ 2) : u = 1 ∨ u = 7 ∨ u = 49 := by
    obtain ⟨k, le, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hu
    interval_cases k <;> decide
  change t ∣ 41 * 7 ^ 2 at h
  by_cases hd : 41 ∣ t
  · obtain ⟨q, rfl⟩ := hd
    have := small q ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 41)).mp h)
    omega
  · have co := (show Nat.Prime 41 by norm_num).coprime_iff_not_dvd.mpr hd
    have := small t (co.symm.dvd_mul_left.mp h)
    omega

private lemma unique {n : ℕ} (h : Works n) : n = 2009 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hn, dv, eq⟩ := h
  have le : a ≤ 7 := by
    by_contra! large
    rw [List.getElem?_eq_none (by simp; omega)] at eq
    contradiction
  have pos : ∀ t, [1, a, b, c, d, n][a - 2]? = some t →
      (a = 2 ∧ t = 1) ∨ (a = 3 ∧ t = a) ∨ (a = 4 ∧ t = b) ∨
      (a = 5 ∧ t = c) ∨ (a = 6 ∧ t = d) ∨ (a = 7 ∧ t = n) := by
    intro t ht
    interval_cases a <;> simp at ht <;> omega
  have cases := pos _ eq
  have prod : (1 + a + b) * b ∣ n := (dv _).mpr (by omega)
  have mid := (dv (1 + a + b)).mp ((dvd_mul_right _ b).trans prod)
  have big : 1 + a + b < (1 + a + b) * b := by nlinarith
  have ea : a = 7 := by
    have adv : a ∣ n := (dv a).mpr (by omega)
    have no : a ≠ 6 := by
      intro he
      have := (dv 2).mp ((show 2 ∣ a by omega).trans adv)
      omega
    omega
  subst a
  change some n = some ( (8 + b) * b) at eq
  have en := Option.some.inj eq
  have small (t : ℕ) (ht : t ∣ n) (lo : 1 < t) (lt : t < b) : t = 7 := by
    have := (dv t).mp ht
    omega
  have sev : 7 ∣ n := (dv 7).mpr (by omega)
  rw [en] at sev
  rcases (show Nat.Prime 7 by norm_num).dvd_mul.mp sev with e | e
  · obtain ⟨t, ht⟩ := e
    have dvd : t ∣ n := by rw [en, ht]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have := small t dvd (by omega) (by omega)
    rw [en, show b = 41 by omega]
  · obtain ⟨t, ht⟩ := e
    have dvd : t ∣ n := by rw [en, ht]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have := small t dvd (by omega) (by omega)
    have bad : 3 ∣ n := by rw [en, show b = 49 by omega]; decide
    have := small 3 bad (by decide) (by omega)
    omega

public theorem solution : IsGreatest {n | Works n} 2009 := by
  refine ⟨⟨7, 41, 49, 287, by decide, by decide, by decide, by decide, by decide, ?_, rfl⟩,
    fun _ h => (unique h).le⟩
  intro t
  refine ⟨divisors t, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end Bariz.Turkey.JMO2009.P3
