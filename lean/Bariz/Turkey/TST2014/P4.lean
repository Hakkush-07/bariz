module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2014, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580310p3426131)

## Restatement

Find all pairs $(m,n)$ of positive odd integers such that
$$
n\mid3m+1,\qquad m\mid n^2+3.
$$

## Solution

**Answer.** $(1,1)$, $(43,13)$ and $(49,37)$.

Write $3m+1=nk$. Then $k$ is even and $3\nmid n$. If $n\le9$, we need
only consider $n=1,5,7$. The odd divisors of $n^2+3$ in these cases are,
respectively, $1$, $1,7$ and $1,13$, giving just $(1,1)$.

Suppose $n>9$. Since $k(n^2+3)=3mn+n+3k$, we have $m\mid n+3k$.
If $k=2$, then $m\mid2(n+6)=3m+13$, so $m=1$ or $13$. These give
$n=2$ or $20$, both even. Hence $k\ge4$, so $m>n$. Now
$$
n(n+3k)=n^2+9m+3<mn+mn,
$$
which forces $m=n+3k$. Rearranging gives
$$
(n-9)(m-n-9)=84.
$$
The second factor is odd, hence divides $21$, and is divisible by $3$
since $3\nmid n$. Its two possible values $3,21$ give $(49,37)$ and
$(43,13)$, respectively. All three pairs work. $\square$
-/

namespace Bariz.Turkey.TST2014.P4

private lemma small {m n : ℕ} (hm : Odd m) (hn : Odd n) (h : n ≤ 9) (h3 : ¬3 ∣ n)
    (dn : n ∣ 3 * m + 1) (dm : m ∣ n ^ 2 + 3) : m = 1 ∧ n = 1 := by
  have c := (Nat.coprime_two_right.mpr hm).pow_right 2
  rw [Nat.odd_iff] at hn
  rcases show n = 1 ∨ n = 5 ∨ n = 7 by omega with rfl | rfl | rfl
  · have d := c.dvd_of_dvd_mul_left (show m ∣ 2 ^ 2 * 1 from dm)
    exact ⟨Nat.eq_one_of_dvd_one d, rfl⟩
  · have d := c.dvd_of_dvd_mul_left (show m ∣ 2 ^ 2 * 7 from dm)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with h | h <;> omega
  · have d := c.dvd_of_dvd_mul_left (show m ∣ 2 ^ 2 * 13 from dm)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp d with h | h <;> omega

private lemma factors {m n : ℕ} (hm : Odd m) (hn : Odd n) (h3 : ¬3 ∣ n) (big : 9 < n)
    (he : n * m = n ^ 2 + 9 * m + 3) :
    (m = 43 ∧ n = 13) ∨ (m = 49 ∧ n = 37) := by
  have ht : n + 9 ≤ m := by
    by_contra! lt
    nlinarith [Nat.mul_le_mul_left n lt.le, Nat.mul_le_mul_left m big]
  obtain ⟨t, et⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨s, es⟩ := Nat.exists_eq_add_of_le big.le
  have prod : s * t = 84 := by rw [et, es] at he; nlinarith
  have odd : Odd t := by rw [Nat.odd_iff] at *; omega
  have dt : t ∣ 21 := ((Nat.coprime_two_right.mpr odd).pow_right 2).dvd_of_dvd_mul_left
    (show t ∣ 84 by rw [← prod]; exact dvd_mul_left _ _)
  have d3 : 3 ∣ t := by
    have d : 3 ∣ s * t := prod ▸ (by decide : 3 ∣ 84)
    exact (Nat.prime_three.dvd_mul.mp d).resolve_left (by omega)
  obtain ⟨u, rfl⟩ := d3
  have du : u ∣ 7 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) dt
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp du with rfl | rfl <;> omega

public theorem solution (m n : ℕ) (_mp : 0 < m) (np : 0 < n) (hm : Odd m) (hn : Odd n) :
    (n ∣ 3 * m + 1 ∧ m ∣ n ^ 2 + 3) ↔
    (m = 1 ∧ n = 1) ∨ (m = 43 ∧ n = 13) ∨ (m = 49 ∧ n = 37) := by
  constructor
  · rintro ⟨dn, dm⟩
    have h3 : ¬3 ∣ n := fun h => by have := h.trans dn; omega
    rcases le_or_gt n 9 with le | big
    · exact .inl (small hm hn le h3 dn dm)
    obtain ⟨k, hk⟩ := dn
    have d : m ∣ n + 3 * k := by
      apply (Nat.dvd_add_iff_right (show m ∣ m * (3 * n) from dvd_mul_right _ _)).mpr
      rw [show m * (3 * n) + (n + 3 * k) = k * (n ^ 2 + 3) by
        nlinarith [congrArg (fun x => x * n) hk]]
      exact dvd_mul_of_dvd_right dm _
    have he : k % 2 = 0 := by
      have h := congrArg (fun a => a % 2) hk
      rw [Nat.mul_mod n k 2, Nat.odd_iff.mp hn, one_mul, Nat.mod_mod] at h
      have := Nat.odd_iff.mp hm
      omega
    have ge : 4 ≤ k := by
      by_contra! lt
      have k2 : k = 2 := by
        have : k ≠ 0 := by rintro rfl; simp at hk
        omega
      subst k
      have d13 : m ∣ 13 := by
        apply (Nat.dvd_add_iff_right (dvd_mul_left m 3)).mpr
        rw [show 3 * m + 13 = 2 * (n + 3 * 2) by omega]
        exact dvd_mul_of_dvd_right d _
      have := Nat.odd_iff.mp hn
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp d13 with h | h <;> omega
    have mn : n < m := by nlinarith [Nat.mul_le_mul_left n ge]
    have eq : n * (n + 3 * k) = n ^ 2 + 9 * m + 3 := by nlinarith
    have lt : n * (n + 3 * k) < n * (m * 2) := by
      nlinarith [Nat.mul_le_mul_left n mn, Nat.mul_le_mul_left m big]
    obtain ⟨j, hj⟩ := d
    have j2 : j < 2 := by
      rw [hj] at lt
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left lt)
    have j1 : j = 1 := by
      have : j ≠ 0 := by rintro rfl; simp at hj; omega
      omega
    rw [hj, j1, mul_one] at eq
    exact .inr (factors hm hn h3 big eq)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.TST2014.P4
