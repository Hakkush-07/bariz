module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Ring.Parity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2018, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1763701p11538919)

## Restatement

Let $s(n)$ be the number of positive divisors of $n$. Find all positive
integers $k$ for which there exist positive integers $a,b$ satisfying
$$
s(a)=s(b)=s(2a+3b)=k.
$$

## Solution

**Answer.** All positive even integers.

Suppose $k$ is odd. Since the divisors of $n$ come in pairs $d,n/d$
unless $d^2=n$, all three numbers must be squares. Thus
$$
2x^2+3y^2=z^2
$$
for some positive integers $x,y,z$. Reducing modulo $3$ gives
$3\mid x$ and $3\mid z$. It follows that $9\mid 3y^2$, so $3\mid y$ too.
Dividing all three numbers by $3$ gives a smaller solution, which is
impossible by infinite descent.

Conversely, let $k=2(r+1)$, where $r\ge0$. Take $a=2\cdot5^r$ and
$b=3\cdot5^r$. Then $2a+3b=13\cdot5^r$, so all three numbers have
exactly $2(r+1)$ divisors. $\square$
-/

namespace Bariz.Turkey.JMO2018.P1

private lemma square {n : ℕ} (hn : 0 < n) (odd : ¬ Even n.divisors.card) :
    IsSquare n := by
  rw [Nat.card_divisors hn.ne'] at odd
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  by_cases d : p ∣ n
  · by_contra ne
    have h := Nat.even_add_one.mpr ne
    exact odd (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans
      (Finset.dvd_prod_of_mem (fun q => n.factorization q + 1)
        (Nat.mem_primeFactors.mpr ⟨hp, d, hn.ne'⟩))))
  · rw [Nat.factorization_eq_zero_of_not_dvd d]
    exact ⟨0, rfl⟩

private lemma residues (x : ℕ) : x * x % 3 = 0 ∨ x * x % 3 = 1 := by
  rw [Nat.mul_mod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

private lemma descent (x y z : ℕ) (pos : 0 < x)
    (eq : 2 * (x * x) + 3 * (y * y) = z * z) : False := by
  have hx := residues x
  have hz := residues z
  have xd : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [sq]; omega)
  have zd : 3 ∣ z := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [sq]; omega)
  obtain ⟨a, rfl⟩ := xd
  obtain ⟨c, rfl⟩ := zd
  have reduced : 6 * (a * a) + y * y = 3 * (c * c) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    convert eq using 1 <;> ring
  have yd : 3 ∣ y := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [sq]; omega)
  obtain ⟨b, rfl⟩ := yd
  apply descent a b c (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  convert reduced using 1
  ring
termination_by x

private lemma count (r : ℕ) {p : ℕ} (hp : p.Prime) (ne : p ≠ 5) :
    (p * 5 ^ r).divisors.card = 2 * (r + 1) := by
  have co := ((Nat.coprime_primes hp Nat.prime_five).mpr ne).pow_right r
  rw [co.card_divisors_mul, hp.divisors, Nat.divisors_prime_pow Nat.prime_five,
    Finset.card_map, Finset.card_range]
  simp [hp.ne_one.symm]

public theorem solution (k : ℕ) (hk : 0 < k) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.divisors.card = k ∧ b.divisors.card = k ∧
      (2 * a + 3 * b).divisors.card = k) ↔ Even k := by
  constructor
  · rintro ⟨a, b, ha, hb, ca, cb, cc⟩
    by_contra ne
    obtain ⟨x, hx⟩ := square ha (ca.symm ▸ ne)
    obtain ⟨y, hy⟩ := square hb (cb.symm ▸ ne)
    obtain ⟨z, hz⟩ := square (show 0 < 2 * a + 3 * b by omega) (cc.symm ▸ ne)
    apply descent x y z (by by_contra! h; simp [hx, Nat.eq_zero_of_le_zero h] at ha)
    rw [← hx, ← hy, hz]
  · intro h
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = 2 * (r + 1) :=
      ⟨k / 2 - 1, by rw [even_iff_two_dvd] at h; omega⟩
    refine ⟨2 * 5 ^ r, 3 * 5 ^ r, by positivity, by positivity,
      count r Nat.prime_two (by decide), count r Nat.prime_three (by decide), ?_⟩
    rw [show 2 * (2 * 5 ^ r) + 3 * (3 * 5 ^ r) = 13 * 5 ^ r by ring]
    exact count r (by decide) (by decide)

end Bariz.Turkey.JMO2018.P1
