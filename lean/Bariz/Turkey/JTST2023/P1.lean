module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Turkey JBMO Team Selection Test 2023, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063100p27627643)

## Restatement

Find all triples $(n,k,p)$ with $n,k$ integers and $p$ prime such that
$$
|6n^2-17n-39|=p^k.
$$

## Solution

**Answer.** $(-4,3,5),(-2,1,19),(-1,4,2),(2,2,7),(4,1,11)$.

Clearly $k\ge0$, since otherwise $0<p^k<1$. We have
$$
|2n+3|\cdot |3n-13|=p^k.
$$
Both factors are powers of $p$, allowing the exponent $0$.
Thus the smaller divides both, and hence divides
$$
3(2n+3)-2(3n-13)=35.
$$
It can only be $1,5$ or $7$ since $35$ is not a prime power.
Solving $2n+3=\pm1,\pm5,\pm7$ or $3n-13=\pm1,\pm5,\pm7$ gives
$$
n\in\{-5,-4,-2,-1,1,2,4,6\}.
$$
The corresponding products are $196,125,19,16,50,49,11,75$.
Keeping the prime powers gives precisely the five triples above. $\square$
-/

namespace Bariz.Turkey.JTST2023.P1

private lemma alternatives {d p k : ℕ} (hp : p.Prime) (h : d ∣ p ^ k) (dv : d ∣ 35) :
    d = 1 ∨ d = 5 ∨ d = 7 := by
  have choices : ∀ a : Fin 36, a.val ∣ 35 →
      a.val = 1 ∨ a.val = 5 ∨ a.val = 7 ∨ a.val = 35 := by decide +kernel
  have le := Nat.le_of_dvd (by decide) dv
  have c : d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 35 := choices ⟨d, by omega⟩ dv
  have ne : d ≠ 35 := by
    rintro rfl
    have five : Nat.Prime 5 := by decide
    have seven : Nat.Prime 7 := by decide
    have h5 := five.dvd_of_dvd_pow ((show 5 ∣ 35 by decide).trans h)
    have h7 := seven.dvd_of_dvd_pow ((show 7 ∣ 35 by decide).trans h)
    have := (Nat.prime_dvd_prime_iff_eq five hp).mp h5
    have := (Nat.prime_dvd_prime_iff_eq seven hp).mp h7
    omega
  omega

private lemma candidates {n : ℤ} {p k : ℕ} (hp : p.Prime)
    (h : (2 * n + 3).natAbs * (3 * n - 13).natAbs = p ^ k) :
    n = -5 ∨ n = -4 ∨ n = -2 ∨ n = -1 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 6 := by
  have l : (2 * n + 3).natAbs ∣ p ^ k := h ▸ dvd_mul_right _ _
  have r : (3 * n - 13).natAbs ∣ p ^ k := h ▸ dvd_mul_left _ _
  obtain ⟨x, _, ex⟩ := (Nat.dvd_prime_pow hp).mp l
  obtain ⟨y, _, ey⟩ := (Nat.dvd_prime_pow hp).mp r
  have lin : (35 : ℤ) = 3 * (2 * n + 3) - 2 * (3 * n - 13) := by ring
  rcases le_total x y with xy | yx
  · have div : 2 * n + 3 ∣ 3 * n - 13 := by
      rw [← Int.natAbs_dvd_natAbs, ex, ey]
      exact pow_dvd_pow p xy
    have dv : 2 * n + 3 ∣ (35 : ℤ) := by
      rw [lin]
      exact Int.dvd_sub (dvd_mul_left _ _) (div.mul_left _)
    have := alternatives hp l (Int.natAbs_dvd_natAbs.mpr dv)
    omega
  · have div : 3 * n - 13 ∣ 2 * n + 3 := by
      rw [← Int.natAbs_dvd_natAbs, ex, ey]
      exact pow_dvd_pow p yx
    have dv : 3 * n - 13 ∣ (35 : ℤ) := by
      rw [lin]
      exact Int.dvd_sub (div.mul_left _) (dvd_mul_left _ _)
    have := alternatives hp r (Int.natAbs_dvd_natAbs.mpr dv)
    omega

public theorem solution {n k : ℤ} {p : ℕ} (hp : p.Prime) :
    ((6 * n ^ 2 - 17 * n - 39).natAbs : ℚ) = (p : ℚ) ^ k ↔
      (n = -4 ∧ k = 3 ∧ p = 5) ∨ (n = -2 ∧ k = 1 ∧ p = 19) ∨
      (n = -1 ∧ k = 4 ∧ p = 2) ∨ (n = 2 ∧ k = 2 ∧ p = 7) ∨
      (n = 4 ∧ k = 1 ∧ p = 11) := by
  constructor
  · intro h
    have hk : 0 ≤ k := by
      by_contra! lt
      have gt : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      have h1 := zpow_lt_one_of_neg₀ gt lt
      have h0 := zpow_pos (zero_lt_one.trans gt) k
      rw [← h] at h1 h0
      norm_cast at h1 h0
      omega
    lift k to ℕ using hk
    rw [zpow_natCast, show 6 * n ^ 2 - 17 * n - 39 = (2 * n + 3) * (3 * n - 13) by ring,
      Int.natAbs_mul] at h
    norm_cast at h
    have cases := candidates hp h
    have nz : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h
      have := Nat.dvd_one.mp (show (2 * n + 3).natAbs ∣ 1 from h ▸ dvd_mul_right _ _)
      have := Nat.dvd_one.mp (show (3 * n - 13).natAbs ∣ 1 from h ▸ dvd_mul_left _ _)
      omega
    have pe := hp.pow_minFac nz
    have ke := Nat.log_pow hp.one_lt k
    rw [← h] at pe ke
    subst p k
    revert h
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

end Bariz.Turkey.JTST2023.P1
