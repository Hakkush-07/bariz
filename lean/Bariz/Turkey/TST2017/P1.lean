module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2017, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455825p8375520)

## Restatement

Find all triples $(m,n,p)$ such that $m,n$ are positive integers, $p$ is prime and
$$
(m^3+n)(n^3+m)=p^3.
$$

## Solution

**Answer.** $(1,2,3)$ and $(2,1,3)$.

Both factors are greater than one. By symmetry we may assume that
$$
m^3+n=p,\qquad n^3+m=p^2.
$$
Multiplying $m^3\equiv-n$ and $n^3\equiv-m$ modulo $p$ gives
$$
p\mid mn(mn-1)(mn+1).
$$
Since $p>n$ and $p>m$, if $m\ge2$ we must have $p\le mn+1$.
Consequently $(m-1)n\ge m^3-1$, so $n\ge m^2+m+1$.

On the other hand,
$$
n^3-m^6=(n-m^2)(n^2+m^2n+m^4)>m(n^2+m^2n+m^4).
$$
Since $m\ge2$ and $n^2+m^4\ge2m^2n$, the right side is at least
$n^2+2m^3n$. This contradicts $n^3+m=(m^3+n)^2$.

Thus $m=1$. Now $n^3+1=(n+1)^2$, so $n(n-2)(n+1)=0$.
Hence $n=2$ and $p=3$. Both orders indeed work. $\square$
-/

namespace Bariz.Turkey.TST2017.P1

private lemma factors {x y p : ℕ} (hx : 1 < x) (hy : 1 < y) (hp : p.Prime)
    (eq : x * y = p ^ 3) :
    (x = p ∧ y = p ^ 2) ∨ (y = p ∧ x = p ^ 2) := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (show x ∣ p ^ 3 by
    rw [← eq]
    exact dvd_mul_right _ _)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (show y ∣ p ^ 3 by
    rw [← eq]
    exact dvd_mul_left _ _)
  have s : i + j = 3 := Nat.pow_right_injective hp.two_le ((pow_add ..).trans eq)
  have hi : i ≠ 0 := fun h => by simp [h] at hx
  have hj : j ≠ 0 := fun h => by simp [h] at hy
  rcases (show i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma large {m n p : ℤ} (hm : 2 ≤ m) (hn : 0 < n) (hp : Prime p)
    (u : m ^ 3 + n = p) (v : n ^ 3 + m = p ^ 2) : m ^ 2 + m < n := by
  have div : p ∣ m * n * (m * n - 1) * (m * n + 1) := by
    refine ⟨n ^ 3 - n * p, ?_⟩
    linear_combination n ^ 3 * u - n * v
  have m3 : 2 * m ^ 2 ≤ m ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg m)]
  have hmn : 1 < m * n := by nlinarith
  have bound : p ≤ m * n + 1 := by
    rcases hp.dvd_or_dvd div with d | d
    · rcases hp.dvd_or_dvd d with d | d
      · rcases hp.dvd_or_dvd d with d | d
        · have := Int.le_of_dvd (show 0 < m by omega) d
          nlinarith
        · have := Int.le_of_dvd hn d
          nlinarith
      · have := Int.le_of_dvd (by omega : 0 < m * n - 1) d
        omega
    · exact Int.le_of_dvd (by omega) d
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ m - 1 by omega)]

private lemma ordered {m n p : ℤ} (hm : 0 < m) (hn : 0 < n) (hp : Prime p)
    (u : m ^ 3 + n = p) (v : n ^ 3 + m = p ^ 2) : m = 1 ∧ n = 2 ∧ p = 3 := by
  have id : n ^ 3 + m = (m ^ 3 + n) ^ 2 := u.symm ▸ v
  by_cases h : m = 1
  · subst m
    have zero : n * (n - 2) * (n + 1) = 0 := by linarith
    rcases mul_eq_zero.mp zero with h | h
    · rcases mul_eq_zero.mp h with h | h <;> norm_num at u <;> omega
    · omega
  have two : 2 ≤ m := by omega
  have bound := large two hn hp u v
  have diff : m * (n ^ 2 + m ^ 2 * n + m ^ 4) < n ^ 3 - m ^ 6 := by
    have mul := mul_pos (show 0 < n - m ^ 2 - m by omega)
      (show 0 < n ^ 2 + m ^ 2 * n + m ^ 4 by positivity)
    linarith
  have a := mul_nonneg (show 0 ≤ m - 2 by omega) (sq_nonneg n)
  have b := mul_nonneg hm.le (sq_nonneg (n - m ^ 2))
  have c := pow_pos hm 5
  linarith

public theorem solution (m n p : ℕ) (hm : 0 < m) (hn : 0 < n) (hp : p.Prime) :
    (m ^ 3 + n) * (n ^ 3 + m) = p ^ 3 ↔
      (m = 1 ∧ n = 2 ∧ p = 3) ∨ (m = 2 ∧ n = 1 ∧ p = 3) := by
  constructor
  · intro eq
    have x : 1 < m ^ 3 + n := by have := pow_pos hm 3; omega
    have y : 1 < n ^ 3 + m := by have := pow_pos hn 3; omega
    have pp := Nat.prime_iff_prime_int.mp hp
    have mp : 0 < (m : ℤ) := by omega
    have np : 0 < (n : ℤ) := by omega
    rcases factors x y hp eq with ⟨h, k⟩ | ⟨h, k⟩
    · have := ordered mp np pp (by exact_mod_cast h) (by exact_mod_cast k)
      omega
    · have := ordered np mp pp (by exact_mod_cast h) (by exact_mod_cast k)
      omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end Bariz.Turkey.TST2017.P1
