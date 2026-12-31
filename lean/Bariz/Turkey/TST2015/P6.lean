module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2015, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072725p4670809)

## Restatement

Prove that there are infinitely many positive integers $n$ such that
$$
(n!)^{n+2015}\mid(n^2)!.
$$

## Solution

We prove the result with any positive integer $k$ in place of $2015$.
Write $s_p(n)$ for the sum of the digits of $n$ in base $p$.

It is enough to find arbitrarily large $n$ with $s_p(n)\ge k$ for every
prime $p$. Indeed, $s_p(n^2)\le s_p(n)^2$, since multiplying out the two
base-$p$ expansions gives a sum of $s_p(n)^2$ powers of $p$, and carrying
only decreases the number of summands. Thus by Legendre's formula,
$$
\begin{aligned}
(p-1)v_p((n^2)!)&=n^2-s_p(n^2)\\
&\ge(n+s_p(n))(n-s_p(n))\\
&\ge(n+k)(p-1)v_p(n!).
\end{aligned}
$$

Choose a large positive integer $m$, put $B=2^m$, and consider the $B^3$
numbers
$$
n=(2k)!\,i+2k,\qquad 0\le i<B^3.
$$
We may take $B>(2k)!+2k$, so all these numbers are less than $B^4$.

First suppose $p\ge B^2$. Then $n=ap+b$ with $0\le a,b<p$. Suppose
$a+b<k$. Since $n\ge2k$, we have $a>0$. Also $k<2k-b\le2k$, so
$2k-b$ divides $(2k)!$ and hence $n-b=ap$. But $2k-b<p$ and $p$ is
prime. Thus $2k-b$ divides $a$, impossible since $0<a<k$.

For each prime $p<B^2$, every $n$ with $s_p(n)<k$ is a sum of at most
$k$ powers of $p$, each with exponent less than $4m$ since $n<2^{4m}$.
Allowing zero summands, this gives at most $(4m+1)^k$ possibilities.
Thus fewer than $B^3$ numbers are excluded in total, since
$$
B^2(4m+1)^k<B^3
$$
for sufficiently large $m$. So at least one of our numbers works.
For any fixed $k$, apply this construction with a larger threshold $K$.
Then $n\ge2K$ and $s_p(n)\ge K\ge k$ for every prime $p$. Taking $K$
arbitrarily large proves the assertion. $\square$
-/

namespace Bariz.Turkey.TST2015.P6

open Finset

private def s (p n : ℕ) : ℕ := (p.digits n).sum

private lemma splitDigit {p r : ℕ} (hp : 1 < p) (hr : r < p) (q : ℕ) :
    s p (r + p * q) = r + s p q := by
  by_cases h : r ≠ 0 ∨ q ≠ 0
  · unfold s
    rw [Nat.digits_add p hp r q hr h, List.sum_cons]
  push Not at h
  simp [h.1, h.2]

private lemma shift {p : ℕ} (hp : 1 < p) (q : ℕ) : s p (p * q) = s p q := by
  simpa using splitDigit hp (by omega : 0 < p) q

private lemma removePower {p n : ℕ} (hp : 1 < p) (hn : 0 < n) :
    ∃ e r : ℕ, n = p ^ e + r ∧ s p n = 1 + s p r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have rem := Nat.mod_lt n (by omega : 0 < p)
    have eq := Nat.mod_add_div n p
    rcases Nat.eq_zero_or_pos (n % p) with zero | pos
    · rw [zero, zero_add] at eq
      have hq : 0 < n / p := Nat.pos_of_ne_zero (fun e => by rw [e, mul_zero] at eq; omega)
      obtain ⟨e, r, split, sum⟩ := ih (n / p) (Nat.div_lt_self hn hp) hq
      refine ⟨e + 1, p * r, ?_, ?_⟩
      · calc
          n = p * (n / p) := eq.symm
          _ = _ := by rw [split, mul_add, pow_succ']
      · calc
          s p n = s p (p * (n / p)) := congrArg (s p) eq.symm
          _ = _ := by rw [shift hp, sum, shift hp]
    · refine ⟨0, n % p - 1 + p * (n / p), by rw [pow_zero]; omega, ?_⟩
      calc
        s p n = s p (n % p + p * (n / p)) := congrArg (s p) eq.symm
        _ = _ := by rw [splitDigit hp rem, splitDigit hp (show n % p - 1 < p by omega)]; omega

private lemma sum_le {p : ℕ} (hp : 1 < p) (n : ℕ) : s p n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [s]
    obtain ⟨e, r, eq, sum⟩ := removePower hp hn
    have := Nat.one_le_pow e p (by omega)
    have := ih r (by omega)
    omega

private lemma legendre {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * n.factorial.factorization p + s p n = n := by
  rw [Nat.sub_one_mul_factorization_factorial hp]
  exact Nat.sub_add_cancel (sum_le hp.one_lt n)

private lemma sum_add {p : ℕ} (hp : p.Prime) (a b : ℕ) : s p (a + b) ≤ s p a + s p b := by
  have le := (Nat.factorization_le_iff_dvd
    (mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero) (a+b).factorial_ne_zero).mpr
    (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  rw [Nat.factorization_mul a.factorial_ne_zero b.factorial_ne_zero, Finsupp.add_apply] at le
  have h := Nat.mul_le_mul_left (p - 1) le
  rw [mul_add] at h
  linarith only [h, legendre hp a, legendre hp b, legendre hp (a + b)]

private lemma sum_mul {p : ℕ} (hp : p.Prime) (a b : ℕ) : s p (a * b) ≤ s p a * s p b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [s]
    obtain ⟨e, r, eq, sum⟩ := removePower hp.one_lt ha
    have := Nat.one_le_pow e p hp.pos
    have bound := ih r (by omega)
    have move : s p (p ^ e * b) = s p b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      simp [s, Nat.digits_base_pow_mul hp.one_lt hb]
    rw [sum, eq, add_mul, add_mul, one_mul]
    exact (sum_add hp _ _).trans (add_le_add move.le bound)

private lemma criterion {n k : ℕ} (h : ∀ p : ℕ, p.Prime → k ≤ s p n) :
    n.factorial ^ (n + k) ∣ (n ^ 2).factorial := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ n.factorial_ne_zero)
    (n ^ 2).factorial_ne_zero).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p - 1 by have := hp.one_lt; omega)
    rw [mul_left_comm]
    have key := Nat.mul_le_mul_right ((p - 1) * n.factorial.factorization p)
      (Nat.add_le_add_left (h p hp) n)
    have square := sum_mul hp n n
    rw [← pow_two] at square
    nlinarith only [key, square, legendre hp (n ^ 2),
      congrArg (fun t => (n + s p n) * t) (legendre hp n)]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

-- Sums of at most k powers, padding the representation with zeros.
private def sparse (p l : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 =>
    ((insert 0 ((range l).image fun e => p ^ e)) ×ˢ sparse p l k).image fun z => z.1 + z.2

private lemma sparse_size (p l k : ℕ) : (sparse p l k).card ≤ (l + 1) ^ k := by
  induction k with
  | zero => simp [sparse]
  | succ k ih =>
    rw [sparse, pow_succ']
    refine card_image_le.trans ?_
    rw [card_product]
    refine Nat.mul_le_mul ((card_insert_le _ _).trans ?_) ih
    exact Nat.add_le_add_right (card_image_le.trans (card_range _).le) _

private lemma sparse_mem {p n l k : ℕ} (hp : 1 < p) (hn : n < 2 ^ l)
    (small : s p n ≤ k) : n ∈ sparse p l k := by
  induction k generalizing n with
  | zero =>
    by_cases zero : n = 0
    · simp [sparse, zero]
    obtain ⟨_, _, _, h⟩ := removePower hp (Nat.pos_of_ne_zero zero)
    omega
  | succ k ih =>
    rw [sparse]
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact mem_image.mpr ⟨(0, 0), mem_product.mpr
        ⟨mem_insert_self _ _, ih hn (by simp [s])⟩, rfl⟩
    obtain ⟨e, r, eq, sum⟩ := removePower hp pos
    have he : e < l := by
      by_contra! bad
      have le := (Nat.pow_le_pow_right (by decide : 0 < 2) bad).trans (Nat.pow_le_pow_left hp e)
      omega
    exact mem_image.mpr ⟨(p ^ e, r), mem_product.mpr
      ⟨mem_insert_of_mem (mem_image.mpr ⟨e, mem_range.mpr he, rfl⟩),
        ih (n := r) (by omega) (by omega)⟩, eq.symm⟩

-- In a large base there are at most two digits. The progression forces the
-- leading digit to be large whenever the units digit is small.
private lemma largeBase {k i n p : ℕ} (hp : p.Prime) (big : 2 * k < p) (hn : n < p * p)
    (eq : n = (2 * k).factorial * i + 2 * k) : k ≤ s p n := by
  have a := Nat.div_lt_of_lt_mul hn
  have digit : s p (n / p) = n / p := by
    rcases eq_or_ne (n / p) 0 with zero | ne
    · simp [zero, s]
    simp [s, Nat.digits_of_lt p _ ne a]
  have split := splitDigit hp.one_lt (Nat.mod_lt n hp.pos) (n / p)
  rw [Nat.mod_add_div, digit] at split
  by_contra! small
  let d := 2 * k - n % p
  have dl : k < d := by unfold d; omega
  have du : d ≤ 2 * k := Nat.sub_le _ _
  have co : d.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by omega) h).not_gt
      (du.trans_lt big))).symm
  have dvd : d ∣ p * (n / p) := by
    have h : p * (n / p) = (2 * k).factorial * i + d := by
      unfold d
      have := Nat.mod_add_div n p
      omega
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) du) i) (dvd_refl d)
  have pos : 0 < n / p := by
    by_contra! bad
    have h := Nat.mod_add_div n p
    rw [show n / p = 0 by omega, mul_zero] at h
    omega
  have := Nat.le_of_dvd pos (co.dvd_of_dvd_mul_left dvd)
  omega

private lemma chooseScale (k d : ℕ) :
    ∃ m : ℕ, d < 2 ^ m ∧ (4 * m + 1) ^ k < 2 ^ m := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have event := lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 5 ^ k))
  obtain ⟨m, small, big⟩ := (event.and (Filter.eventually_ge_atTop (d + 1))).exists
  refine ⟨m, lt_of_le_of_lt (Nat.le_of_succ_le big) Nat.lt_two_pow_self, ?_⟩
  change (m : ℝ) ^ k / 2 ^ m < 1 / 5 ^ k at small
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow] at small
  have h : (m * 5) ^ k < 2 ^ m := by exact_mod_cast small
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) k) h

private lemma manyDigits (k : ℕ) :
    ∃ n : ℕ, 2 * k ≤ n ∧ ∀ p : ℕ, p.Prime → k ≤ s p n := by
  let D := (2*k).factorial
  obtain ⟨m, big, few⟩ := chooseScale k (D + 2*k)
  let B := 2 ^ m
  have pos : 0 < B := by unfold B; positivity
  let f := fun i => D * i + 2*k
  let good := (range (B ^ 3)).image f
  have size : good.card = B ^ 3 := by
    have inj : Function.Injective f := by
      intro i j eq
      exact Nat.mul_left_cancel (Nat.factorial_pos (2*k)) (Nat.add_right_cancel eq)
    exact (card_image_of_injective _ inj).trans (card_range _)
  let bad := (range (B ^ 2)).biUnion fun p => sparse p (4*m) k
  have lt : bad.card < good.card := by
    have bound : bad.card ≤ (range (B ^ 2)).card * (4 * m + 1) ^ k :=
      card_biUnion_le_card_mul _ _ _ fun p _ => sparse_size p (4*m) k
    rw [card_range] at bound
    rw [size, show B ^ 3 = B ^ 2 * B by ring]
    exact lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_left few (by positivity))
  obtain ⟨n, hn, safe⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨i, hi, eq⟩ := mem_image.mp hn
  rw [mem_range] at hi
  change D * i + 2*k = n at eq
  have bound : n < B ^ 4 := calc
    n = D * i + 2*k := eq.symm
    _ ≤ D * B ^ 3 + 2*k * B ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left D hi.le)
      (Nat.le_mul_of_pos_right _ (by positivity))
    _ = (D + 2*k) * B ^ 3 := (add_mul _ _ _).symm
    _ < B * B ^ 3 := Nat.mul_lt_mul_of_pos_right big (by positivity)
    _ = _ := by ring
  refine ⟨n, by omega, fun p hp => ?_⟩
  rcases lt_or_ge p (B ^ 2) with small | large
  · by_contra! low
    apply safe
    refine mem_biUnion.mpr ⟨p, mem_range.mpr small, sparse_mem hp.one_lt ?_ low.le⟩
    rwa [mul_comm 4 m, pow_mul]
  · have bl : B ≤ B ^ 2 := Nat.le_self_pow (by decide) _
    refine largeBase (i := i) hp (lt_of_lt_of_le (show 2*k < B by omega) (bl.trans large))
      (bound.trans_le ?_) eq.symm
    rw [show B ^ 4 = B ^ 2 * B ^ 2 by ring]
    exact Nat.mul_le_mul large large

public theorem general (k : ℕ) :
    Set.Infinite {n : ℕ | 0 < n ∧ n.factorial ^ (n + k) ∣ (n ^ 2).factorial} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, bound⟩
  obtain ⟨n, big, digits⟩ := manyDigits (M + k + 1)
  have div := criterion (n := n) (k := k)
    (fun p hp => le_trans (by omega) (digits p hp))
  exact (show M < n by omega).not_ge (bound (show 0 < n ∧
    n.factorial ^ (n + k) ∣ (n ^ 2).factorial from ⟨by omega, div⟩))

public theorem solution :
    Set.Infinite {n : ℕ | 0 < n ∧ n.factorial ^ (n + 2015) ∣ (n ^ 2).factorial} :=
  general 2015

end Bariz.Turkey.TST2015.P6
