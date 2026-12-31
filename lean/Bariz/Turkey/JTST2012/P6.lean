module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2012, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481630p2697904)

## Restatement

Find all positive integers $m,n$ and primes $p$ for which
$$
\frac{5^m+2^np}{5^m-2^np}
$$
is the square of an integer.

## Solution

**Answer.** $(m,n,p)=(1,1,2),(2,3,3),(2,2,5)$.

Write the fraction as $k^2$ and put $d=5^m-2^np$. Then $d$ is positive
and odd and divides $2^{n+1}p$, so $d=1$ or $d=p$. In the latter case
$p\mid5^m$ and hence $p=5$. Dividing the numerator and denominator by $d$
now gives
$$
5^a=2^nq+1,\qquad k^2=2^{n+1}q+1,
$$
where $(a,q)=(m,p)$ or $(m-1,1)$, respectively.

If $a$ is odd then $5^a\equiv5\pmod8$, so $n\le2$. Also $q\le k+1$,
since $q$ is either $1$ or a prime dividing $(k-1)(k+1)$. Thus
$k^2\le8(k+1)+1$, giving $k\le9$. It follows that $5^a=(k^2+1)/2\le41$,
so $a=1$ and $(n,q)=(1,2)$ or $(2,1)$.

If $a=2t$, then $3\mid 5^{2t}-1$, forcing $q=3$. Write $5^t=4u+1$.
Then $8u(2u+1)=3\cdot2^n$, so the odd divisor $2u+1>1$ must equal $3$.
Hence $t=1$ and $n=3$. This gives the three triples above, whose fractions
are $9,49,9$, respectively. $\square$
-/

namespace Bariz.Turkey.JTST2012.P6

variable {a n q k : ℕ}

private lemma oddCase (hn : 0 < n) (hq : q = 1 ∨ q.Prime) (ha : Odd a)
    (h : 5 ^ a = 2 ^ n * q + 1) (hk : k ^ 2 = 2 * (2 ^ n * q) + 1) :
    a = 1 ∧ ((n = 1 ∧ q = 2) ∨ (n = 2 ∧ q = 1)) := by
  have mod8 : 5 ^ a ≡ 5 [MOD 8] := by
    obtain ⟨t, rfl⟩ := ha
    rw [pow_succ, pow_mul]
    simpa using (((show 5 ^ 2 ≡ 1 [MOD 8] by decide).pow t).mul_right 5)
  have hn2 : n ≤ 2 := by
    by_contra! gt
    have d : 8 ∣ 2 ^ n * q := dvd_mul_of_dvd_left (pow_dvd_pow 2 gt) q
    unfold Nat.ModEq at mod8
    omega
  have hq0 : 0 < q := hq.elim (by omega) Nat.Prime.pos
  have hk1 : 1 < k := by nlinarith [show 0 < 2 ^ n * q by positivity]
  have hqk : q ≤ k + 1 := by
    rcases hq with rfl | prime
    · omega
    obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_le hk1
    have prod : q ∣ (j + 1) * (k + 1) := by
      refine ⟨2 * 2 ^ n, ?_⟩
      rw [eq] at hk ⊢
      nlinarith
    rcases prime.dvd_mul.mp prod with d | d
    · have := Nat.le_of_dvd (Nat.succ_pos j) d
      omega
    · exact Nat.le_of_dvd (Nat.succ_pos k) d
  have hq4 : 2 ^ n * q ≤ 4 * (k + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn2) hqk
  have hk9 : k ≤ 9 := by by_contra! gt; nlinarith
  have a1 : a = 1 := by
    rw [Nat.odd_iff] at ha
    by_contra ne
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 5) (show 3 ≤ a by omega)
    nlinarith
  rw [a1] at h
  refine ⟨a1, ?_⟩
  rcases show n = 1 ∨ n = 2 by omega with rfl | rfl <;> norm_num at h ⊢ <;> omega

private lemma evenCase (hq : q = 1 ∨ q.Prime) (ha : Even a) (h : 5 ^ a = 2 ^ n * q + 1) :
    a = 2 ∧ n = 3 ∧ q = 3 := by
  obtain ⟨t, ht⟩ := ha
  rw [← two_mul] at ht
  rw [ht, pow_mul] at h
  have hq3 : q = 3 := by
    have he : (5 ^ 2) ^ t ≡ 1 [MOD 3] := by
      simpa using (show 5 ^ 2 ≡ 1 [MOD 3] by decide).pow t
    unfold Nat.ModEq at he
    have d : 3 ∣ 2 ^ n * q := by omega
    have d' := ((show Nat.Coprime 3 2 by decide).pow_right n).dvd_of_dvd_mul_left d
    rcases hq with hq | hq
    · omega
    · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d').symm
  rw [hq3, ← pow_mul, mul_comm 2 t, pow_mul] at h
  have h4 : 5 ^ t ≡ 1 [MOD 4] := by
    simpa using (show 5 ≡ 1 [MOD 4] by decide).pow t
  unfold Nat.ModEq at h4
  obtain ⟨u, hu⟩ : ∃ u, 5 ^ t = 4 * u + 1 := ⟨5 ^ t / 4, by omega⟩
  have d : 2 * u + 1 ∣ 2 ^ n * 3 := by
    refine ⟨8 * u, ?_⟩
    rw [hu] at h
    nlinarith
  have odd : Odd (2 * u + 1) := ⟨u, rfl⟩
  have d' : 2 * u + 1 ∣ 3 := ((Nat.coprime_two_right.mpr odd).pow_right n).dvd_of_dvd_mul_left d
  have u1 : u = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp d' with he | he
    · have : u = 0 := by omega
      rw [this] at hu
      rw [hu] at h
      nlinarith [show 0 < 2 ^ n by positivity]
    · omega
  rw [u1] at hu
  have t1 := Nat.pow_right_injective (by decide : 2 ≤ 5) (show 5 ^ t = 5 ^ 1 from hu)
  rw [hu] at h
  have n3 := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ n = 2 ^ 3 by omega)
  exact ⟨by omega, n3, hq3⟩

private lemma reduced (hn : 0 < n) (hq : q = 1 ∨ q.Prime) (h : 5 ^ a = 2 ^ n * q + 1)
    (hk : k ^ 2 = 2 * (2 ^ n * q) + 1) :
    (a = 1 ∧ ((n = 1 ∧ q = 2) ∨ (n = 2 ∧ q = 1))) ∨ (a = 2 ∧ n = 3 ∧ q = 3) :=
  (Nat.even_or_odd a).symm.imp (fun ha => oddCase hn hq ha h hk) (fun ha => evenCase hq ha h)

public theorem solution {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p.Prime) :
    (∃ k : ℕ, ((5 : ℚ) ^ m + 2 ^ n * p) / (5 ^ m - 2 ^ n * p) = (k : ℚ) ^ 2) ↔
      (m = 1 ∧ n = 1 ∧ p = 2) ∨ (m = 2 ∧ n = 3 ∧ p = 3) ∨ (m = 2 ∧ n = 2 ∧ p = 5) := by
  constructor
  · rintro ⟨k, he⟩
    have odd5 : 5 ^ m % 2 = 1 := Nat.odd_iff.mp (show Odd (5 : ℕ) by decide).pow
    have even2 : 2 ∣ 2 ^ n * p := dvd_mul_of_dvd_left (dvd_pow_self _ hn.ne') _
    have ne : 5 ^ m ≠ 2 ^ n * p := by omega
    have ne' : (5 : ℚ) ^ m ≠ 2 ^ n * p := by exact_mod_cast ne
    rw [div_eq_iff (sub_ne_zero.mpr ne'), mul_sub, eq_sub_iff_add_eq] at he
    have e : 5 ^ m + 2 ^ n * p + k ^ 2 * (2 ^ n * p) = k ^ 2 * 5 ^ m := by exact_mod_cast he
    have lt : 2 ^ n * p < 5 ^ m := by
      by_contra! h
      have := Nat.mul_le_mul_left (k ^ 2) h
      have : 0 < 5 ^ m := by positivity
      omega
    let d := 5 ^ m - 2 ^ n * p
    have hd : 5 ^ m = 2 ^ n * p + d := by unfold d; omega
    have eq : 2 * (2 ^ n * p) + d = k ^ 2 * d := by
      rw [hd, mul_add (k ^ 2)] at e
      omega
    have dodd : Odd d := Nat.odd_iff.mpr (by omega)
    have dp : d ∣ p := by
      apply ((Nat.coprime_two_right.mpr dodd).pow_right (n + 1)).dvd_of_dvd_mul_left
      rw [pow_succ', mul_assoc]
      apply (Nat.dvd_add_iff_left (dvd_refl d)).mpr
      rw [eq]
      exact dvd_mul_left _ _
    have hp2 := hp.two_le
    rcases (Nat.dvd_prime hp).mp dp with hd1 | hdp
    · rw [hd1, mul_one] at eq
      have := reduced hn (.inr hp) (by simpa only [hd1] using hd : 5 ^ m = 2 ^ n * p + 1) eq.symm
      omega
    · rw [hdp] at hd eq
      have p5 : p = 5 := by
        have div : p ∣ 5 ^ m := by rw [hd]; exact dvd_add (dvd_mul_left _ _) (dvd_refl _)
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow div)
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [ha, p5, pow_succ] at hd
      rw [p5] at eq
      have h : 5 ^ a = 2 ^ n * 1 + 1 := by omega
      have hk : k ^ 2 = 2 * (2 ^ n * 1) + 1 := by omega
      have := reduced hn (.inl rfl) h hk
      omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨3, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨3, by norm_num⟩

end Bariz.Turkey.JTST2012.P6
