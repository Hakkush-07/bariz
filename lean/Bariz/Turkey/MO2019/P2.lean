module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# Turkey Mathematical Olympiad 2019, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974193p13694178)

## Restatement

Let $d(n)$ denote the number of positive divisors of $n$. Given a positive odd integer $k$,
prove that there is an increasing arithmetic progression $a_1,\ldots,a_{2019}$ of positive
integers for which $\gcd(k,d(a_1)\cdots d(a_{2019}))=1$.

## Solution

We can take any length $N$. Start with $b_i=1+iN!$ for $0\le i<N$. These numbers are pairwise
coprime. Indeed, if a prime $p$ divides $b_i,b_j$ with $i<j$, then $p\mid(j-i)N!$, hence
$p\mid N!$, which is impossible.

Let $P=\prod b_i$. For each prime $p\mid P$, write $e=v_p(P)$. By the Chinese remainder
theorem we can choose a nonnegative integer $s_p$ such that for each prime $q\mid k$,
$$
s_p\equiv
\begin{cases}
1&\text{if } q\mid e+1,\\
0&\text{otherwise}
\end{cases}
\pmod q.
$$
Then neither $s_p+1$ nor $s_p+e+1$ is divisible by $q$, as $q$ is odd.

Now multiply the whole progression by $D=\prod_{p\mid P}p^{s_p}$. For each $i$, $v_p(Db_i)$
is either $s_p$ or $s_p+e$, since $p$ divides exactly one $b_i$. Thus every factor in
$d(Db_i)=\prod_{p\mid P}(v_p(Db_i)+1)$ is coprime to $k$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2019.P2

open Finset

/-- A single exponent shift works for both possible valuations. -/
private lemma shift {k : ℕ} (hk : Odd k) (e : ℕ) :
    ∃ s : ℕ, k.Coprime (s + 1) ∧ k.Coprime (s + e + 1) := by
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset
    (fun q => if q ∣ e + 1 then 1 else 0) (fun q => q) k.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ h _ h' ne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h)
        (Nat.prime_of_mem_primeFactors h')).mpr ne)
  have hk' : k ≠ 0 := by have := Nat.odd_iff.mp hk; omega
  refine ⟨s, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro q hq h
    have eq := hs q (Nat.mem_primeFactors.mpr ⟨hq, h, hk'⟩)
    rw [(eq.add_right 1).dvd_iff dvd_rfl]
    split
    · intro hd
      have : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hq.ne_one
      exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr (this ▸ h))
    · exact hq.not_dvd_one
  · intro q hq h
    have eq := hs q (Nat.mem_primeFactors.mpr ⟨hq, h, hk'⟩)
    rw [add_assoc, (eq.add_right (e + 1)).dvd_iff dvd_rfl]
    split
    · next h => exact fun d => hq.not_dvd_one ((Nat.dvd_add_iff_left h).mpr d)
    · next h => simpa using h

private def term (N i : ℕ) := 1 + i * N.factorial

private lemma term_pos (N i : ℕ) : 0 < term N i := by unfold term; omega

private lemma no_common_prime {N i j p : ℕ} (hij : i < j) (hj : j < N)
    (hp : Nat.Prime p) (hi : p ∣ term N i) (hj' : p ∣ term N j) : False := by
  unfold term at hi hj'
  have hd := Nat.dvd_sub hj' hi
  rw [Nat.add_sub_add_left, ← Nat.sub_mul] at hd
  have hf : p ∣ N.factorial := by
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hd.trans (Nat.dvd_factorial (by omega) (by omega))
    · exact hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hf i)).mpr hi)

private lemma one_term {N i p : ℕ} (hi : i ∈ range N)
    (hp : Nat.Prime p) (hd : p ∣ term N i) :
    (∏ j ∈ range N, term N j).factorization p = (term N i).factorization p := by
  rw [Nat.factorization_prod_apply (fun j _ => (term_pos N j).ne'), sum_eq_single_of_mem i hi]
  intro j hj hji
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd'
  rcases lt_or_gt_of_ne hji with h | h
  · exact no_common_prime h (mem_range.mp hi) hp hd' hd
  · exact no_common_prime h (mem_range.mp hj) hp hd hd'

private def scale (P : ℕ) (s : ℕ → ℕ) := ∏ p ∈ P.primeFactors, p ^ s (P.factorization p)

private lemma scale_pos (P : ℕ) (s : ℕ → ℕ) : 0 < scale P s :=
  prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _

private lemma scale_val (P : ℕ) (s : ℕ → ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (scale P s).factorization p = if p ∈ P.primeFactors then s (P.factorization p) else 0 := by
  have other (q : ℕ) (hq : q ∈ P.primeFactors) (hne : q ≠ p) :
      (q ^ s (P.factorization q)).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp
      (hp.dvd_of_dvd_pow hd)).symm
  unfold scale
  rw [Nat.factorization_prod_apply (fun _ h =>
    (pow_pos (Nat.prime_of_mem_primeFactors h).pos _).ne')]
  split
  · next h => rw [sum_eq_single_of_mem p h other, Nat.factorization_pow_self hp]
  · next h => exact sum_eq_zero fun q hq => other q hq (by rintro rfl; contradiction)

/-- The same construction gives progressions of any length. -/
public theorem progression (k N : ℕ) (hk : Odd k) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ k.Coprime (∏ i ∈ range N, (a + i * d).divisors.card) := by
  choose s hs hs' using shift hk
  let P := ∏ i ∈ range N, term N i
  let D := scale P s
  have hP : 0 < P := prod_pos fun _ _ => term_pos _ _
  have hD := scale_pos P s
  refine ⟨D, D * N.factorial, hD, mul_pos hD (Nat.factorial_pos _), Nat.Coprime.prod_right ?_⟩
  intro i hi
  have he : D + i * (D * N.factorial) = scale P s * term N i := by unfold D term; ring
  rw [he, Nat.card_divisors (mul_pos hD (term_pos N i)).ne']
  apply Nat.Coprime.prod_right
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  rw [Nat.factorization_mul hD.ne' (term_pos N i).ne', Finsupp.add_apply, scale_val P s hp]
  by_cases hd : p ∣ term N i
  · have hm : p ∈ P.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd.trans (dvd_prod_of_mem (term N) hi), hP.ne'⟩
    rw [ite_eq_left hm, ← one_term hi hp hd]
    exact hs' _
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
    split
    · exact hs _
    · exact Nat.coprime_one_right _

public theorem solution (k : ℕ) (hk : Odd k) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ k.Coprime (∏ i ∈ range 2019, (a + i * d).divisors.card) :=
  progression k 2019 hk

end Bariz.Turkey.MO2019.P2
