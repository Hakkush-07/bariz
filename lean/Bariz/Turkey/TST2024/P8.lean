module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2024, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279881p30201389)

## Restatement

Let $\sigma(n)$ be the sum of the positive divisors of $n$. Set $a_0=1$.
For $n\ge 1$, let $a_n$ be the least integer greater than $1$ such that
$$
\sigma(a_0a_1\cdots a_{n-1})\mid\sigma(a_0a_1\cdots a_n).
$$
How many divisors of $2024^{2024}$ occur in this sequence?

## Solution

**Answer.** $36$.

We apply the rule starting at $n=1$, so $a_1=2$. The wording $n>1$ in the
archived statement would leave $a_1$ unspecified.

**Claim.** After $1$, the sequence consists of all numbers $p^{2^j}$ with $p$
prime and $j\ge 0$, in increasing order.

*Proof.* Write $N$ for the running product and $d_p=\nu_p(N)+1$. Initially
every $d_p$ equals $1$. Suppose they are all powers of two. Put
$$
S_p(d)=1+p+\cdots+p^{d-1}.
$$
Then $\sigma(N)=\prod_p S_p(d_p)$. Multiplying $N$ by $p^{d_p}$ doubles
$d_p$, so the divisor sum is multiplied by $1+p^{d_p}$. In particular each
$p^{d_p}$ is a candidate for the next term.

Suppose a smaller multiplier $b>1$ works. Then $t_p=\nu_p(b)<d_p$ for every
prime $p$. We show that for each odd prime $p\mid b$,
$$
\nu_2(S_p(d_p+t_p))<\nu_2(S_p(d_p)).
$$
Indeed, if $t_p$ is odd, the left sum is odd and the right sum even.
If $t_p$ is even, use $S_p(2m)=(1+p)S_{p^2}(m)$ on both sides and cancel
the common factor. Repeat with the odd base $p^2$ and half the lengths until
the increment is odd. At this point the original length is still even, since
it is a power of two strictly larger than the positive increment.

The sums for $p=2$ are always odd. Thus if $b$ has an odd prime factor then
$\nu_2(\sigma(Nb))<\nu_2(\sigma(N))$, a contradiction. Otherwise $b=2^t$
with $0<t<d_2$. But
$$
S_2(d_2+t)=2^t S_2(d_2)+S_2(t)
$$
has a nonzero remainder modulo $S_2(d_2)$. This is impossible as well.

Hence the next term is the least of the candidates $p^{d_p}$. It doubles the
corresponding $d_p$, leaving the others unchanged. This proves the induction.
The terms increase strictly and are therefore unbounded. No candidate can be
skipped, since it stays available until chosen. $\square$

Finally $2024^{2024}=2^{6072}11^{2024}23^{2024}$. The admissible exponents
$2^j$ have $0\le j\le12$ for the prime $2$ and $0\le j\le10$ for $11$ and
$23$. Including $1$, the required count is $1+13+11+11=36$. $\square$
-/

namespace Bariz.Turkey.TST2024.P8

open Finset ArithmeticFunction

variable {n p q t k : ℕ}

@[expose] public def sigmaSum (n : ℕ) := ∑ d ∈ n.divisors, d

@[expose] public def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i, let N := ∏ j ∈ range (i + 1), a j
                 IsLeast {b | 1 < b ∧ sigmaSum N ∣ sigmaSum (N * b)} (a (i + 1))

/-! ### Geometric sums and their powers of two -/

def S (p n : ℕ) := ∑ j ∈ range n, p ^ j

lemma append (p n k : ℕ) : S p (n + k) = S p n + p ^ n * S p k := by
  simp only [S, sum_range_add, pow_add, mul_sum]

lemma positive (p : ℕ) (hn : 0 < n) : 0 < S p n := by
  cases n with
  | zero => omega
  | succ n => simp [S, sum_range_succ']

lemma pair_terms (p n : ℕ) : S p (2 * n) = (1 + p) * S (p ^ 2) n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Nat.mul_succ, append, ih]
    simp only [S, sum_range_succ, sum_range_zero, pow_zero, pow_one, ← pow_mul]
    ring

lemma parity (odd : p % 2 = 1) (n : ℕ) : S p n % 2 = n % 2 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [append, Nat.add_mod, ih, Nat.mul_mod, Nat.pow_mod, odd, one_pow]
    rw [show S p 1 = 1 by simp [S]]
    omega

lemma power_two_odd (n : ℕ) : (S 2 (n + 1)).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [Nat.add_comm, append, show S 2 1 = 1 by simp [S], pow_one]
  omega

/-- For an odd base, a sum of length strictly between 2^k and 2^(k+1)
contains fewer factors of two than one of length 2^k. -/
lemma drop (odd : p % 2 = 1) (ht : 0 < t) (small : t < 2 ^ k) :
    (S p (2 ^ k + t)).factorization 2 < (S p (2 ^ k)).factorization 2 := by
  induction k generalizing p t with
  | zero => simp at small; omega
  | succ k ih =>
    rw [pow_succ'] at small ⊢
    by_cases even : 2 ∣ t
    · obtain ⟨j, rfl⟩ := even
      rw [← mul_add, pair_terms, pair_terms, Nat.factorization_mul (by omega)
        (positive _ (by omega : 0 < 2 ^ k + j)).ne',
        Nat.factorization_mul (by omega) (positive _ (by positivity : 0 < 2 ^ k)).ne',
        Finsupp.add_apply, Finsupp.add_apply]
      exact Nat.add_lt_add_left (ih (by rw [Nat.pow_mod, odd]) (by omega) (by omega)) _
    · have lo : (S p (2 * 2 ^ k + t)).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero, parity odd]; omega)
      rw [lo]
      exact Nat.prime_two.factorization_pos_of_dvd (positive _ (by positivity)).ne'
        (by rw [Nat.dvd_iff_mod_eq_zero, parity odd]; omega)

/-! ### The smallest admissible multiplier -/

def width (n p : ℕ) := n.factorization p + 1

lemma local_rule (hn : n ≠ 0) (hp : p.Prime) (k : ℕ) :
    sigmaSum n ∣ sigmaSum (n * p ^ k) ↔ S p (width n p) ∣ S p (width n p + k) := by
  let e := n.factorization p
  let m := n / p ^ e
  have decomp : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hn (by rw [← decomp, h, mul_zero])
  have cop : p.Coprime m := Nat.coprime_ordCompl hp hn
  have split (i : ℕ) : sigmaSum (p ^ i * m) = S p (i + 1) * sigmaSum m := by
    rw [sigmaSum, (cop.pow_left i).sum_divisors_mul, Nat.sum_divisors_prime_pow hp]
    rfl
  have nz : 0 < sigmaSum m := sum_pos (fun _ hd => Nat.pos_of_mem_divisors hd)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩⟩
  have left : sigmaSum n = S p (e + 1) * sigmaSum m := by rw [← split, decomp]
  have right : sigmaSum (n * p ^ k) = S p (e + k + 1) * sigmaSum m := by
    rw [← split, pow_add, mul_right_comm, decomp]
  rw [left, right, Nat.mul_dvd_mul_iff_right nz, Nat.add_right_comm e k 1]
  rfl

lemma candidate (hn : n ≠ 0) (hp : p.Prime) :
    1 < p ^ width n p ∧ sigmaSum n ∣ sigmaSum (n * p ^ width n p) := by
  refine ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt, (local_rule hn hp _).mpr ?_⟩
  rw [append]
  exact dvd_add dvd_rfl (dvd_mul_left _ _)

lemma too_short (hp : p.Prime) (ht : 0 < t) (small : t < k) :
    ¬S p k ∣ S p (k + t) := by
  rw [add_comm, append, Nat.dvd_add_left (dvd_mul_left _ _)]
  intro h
  have le := Nat.le_of_dvd (positive p ht) h
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le small.le
  have pos : 0 < j := by omega
  rw [e, append] at le
  exact (not_lt_of_ge le) (Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.pow_pos hp.pos) (positive _ pos)))

lemma v2_sigma (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    (sigmaSum n).factorization 2 =
      ∑ p ∈ s, (S p (width n p)).factorization 2 := by
  rw [sigmaSum, ← sigma_one_apply, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one]
  change (∏ p ∈ n.primeFactors, S p (width n p)).factorization 2 = _
  rw [Nat.factorization_prod_apply
    (fun p _ => (positive p (show 0 < width n p from Nat.succ_pos _)).ne')]
  apply sum_subset hs
  intro p _ h
  have zero : n.factorization p = 0 := by
    simpa only [Nat.factorization_eq_zero_iff, Nat.mem_primeFactors, not_and_or, not_not] using h
  simp [width, zero, S]

def Ready (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ∃ i : ℕ, width n p = 2 ^ i

lemma sigma_pos (hn : n ≠ 0) : 0 < sigmaSum n :=
  sum_pos (fun _ hd => Nat.pos_of_mem_divisors hd)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩

lemma updated (hn : n ≠ 0) (hk : k ≠ 0) (p : ℕ) :
    width (n * k) p = width n p + k.factorization p := by
  simp only [width, Nat.factorization_mul hn hk, Finsupp.add_apply]
  omega

/-- A multiplier smaller than all candidates cannot have an odd prime factor. -/
lemma no_odd_factor (hn : n ≠ 0) (ready : Ready n) (hk : k ≠ 0)
    (adm : sigmaSum n ∣ sigmaSum (n * k)) (small : ∀ p : ℕ, p.Prime → k < p ^ width n p)
    (hq : q ∈ k.primeFactors) : q = 2 := by
  by_contra ne
  have nz := mul_ne_zero hn hk
  have strict (p) (hp : p ∈ k.primeFactors) (odd : p ≠ 2) :
      (S p (width (n * k) p)).factorization 2 < (S p (width n p)).factorization 2 := by
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have lt := (Nat.pow_lt_pow_iff_right pr.one_lt).mp
      (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.ordProj_dvd k p)) (small p pr))
    obtain ⟨j, hj⟩ := ready p pr
    rw [updated hn hk, hj]
    rw [hj] at lt
    exact drop (pr.eq_two_or_odd.resolve_left odd) (pr.factorization_pos_of_dvd hk dvd) lt
  have le := (Nat.factorization_le_iff_dvd (sigma_pos hn).ne' (sigma_pos nz).ne').mpr adm 2
  rw [v2_sigma hn (Nat.primeFactors_mono (dvd_mul_right n k) nz),
    v2_sigma nz (Finset.Subset.refl _)] at le
  apply (not_lt_of_ge le)
  apply sum_lt_sum
  · intro p hp
    by_cases two : p = 2
    · subst p
      simp only [width, power_two_odd, le_rfl]
    by_cases dv : p ∣ k
    · exact (strict p (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, dv, hk⟩) two).le
    rw [updated hn hk, Nat.factorization_eq_zero_of_not_dvd dv, add_zero]
  · exact ⟨q, Nat.primeFactors_mono (dvd_mul_left k n) nz hq, strict q hq ne⟩

lemma smallest (hn : n ≠ 0) (ready : Ready n)
    (h : IsLeast {b | 1 < b ∧ sigmaSum n ∣ sigmaSum (n * b)} k) :
    ∃ p : ℕ, p.Prime ∧ k = p ^ width n p := by
  by_contra! no
  have small (p) (hp : Nat.Prime p) := lt_of_le_of_ne (h.2 (candidate hn hp)) (no p hp)
  obtain ⟨big, adm⟩ := h.1
  have hk : k ≠ 0 := by omega
  have only {q} (hq : q ∈ k.primeFactors) := no_odd_factor hn ready hk adm small hq
  have pure : k = 2 ^ k.factorization 2 := by
    refine (Nat.prod_primeFactors_pow_factorization hk).trans ?_
    apply prod_eq_single 2
    · exact fun p hp ne => (ne (only hp)).elim
    · intro absent
      have empty : k.primeFactors = ∅ := eq_empty_of_forall_notMem
        (fun p hp => absent (only hp ▸ hp))
      have := Nat.primeFactors_eq_empty.mp empty
      omega
  have lt := small 2 Nat.prime_two
  have pos : 0 < k.factorization 2 := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, pow_zero] at pure
    omega
  rw [pure] at lt adm
  exact too_short Nat.prime_two pos ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt)
    ((local_rule hn Nat.prime_two _).mp adm)

/-! ### The order of the terms -/

def product (a : ℕ → ℕ) (i : ℕ) := ∏ j ∈ range (i + 1), a j

def Special (k : ℕ) : Prop := k = 1 ∨ ∃ p j : ℕ, p.Prime ∧ k = p ^ (2 ^ j)

lemma different_primes (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (ht : 0 < t) :
    p ^ t ≠ q ^ k := by
  intro h
  have dv := dvd_pow_self p ht.ne'
  rw [h] at dv
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dv))

variable {a : ℕ → ℕ}

lemma record (h : Greedy a) (i : ℕ) :
    product a i ≠ 0 ∧
    ∀ p : ℕ, p.Prime → ∃ j : ℕ, width (product a i) p = 2 ^ j ∧
      a i < p ^ width (product a i) p ∧ ∀ t < j, p ^ (2 ^ t) ∈ Set.range a := by
  induction i with
  | zero =>
    rw [show product a 0 = 1 by simp [product, h.1], h.1]
    exact ⟨by decide, fun p hp => ⟨0, by simp [width], by simpa [width] using hp.one_lt,
      by simp⟩⟩
  | succ i ih =>
    obtain ⟨nz, prev⟩ := ih
    have next := h.2 i
    change IsLeast {b | 1 < b ∧ sigmaSum (product a i) ∣ sigmaSum (product a i * b)}
      (a (i + 1)) at next
    have ready : Ready (product a i) := by
      intro p hp
      obtain ⟨j, hj, _⟩ := prev p hp
      exact ⟨j, hj⟩
    obtain ⟨p, hp, chosen⟩ := smallest nz ready next
    have ne : a (i + 1) ≠ 0 := (zero_lt_one.trans next.1.1).ne'
    rw [show product a (i + 1) = product a i * a (i + 1) by rw [product, prod_range_succ]; rfl]
    refine ⟨mul_ne_zero nz ne, ?_⟩
    intro q hq
    obtain ⟨j, hj, _, earlier⟩ := prev q hq
    rw [updated nz ne, chosen, hp.factorization_pow, Finsupp.single_apply]
    by_cases eq : p = q
    · subst q
      rw [ite_eq_left rfl, hj]
      refine ⟨j + 1, by rw [pow_succ, mul_two], Nat.pow_lt_pow_right hp.one_lt
        (Nat.lt_add_of_pos_right (by positivity)), ?_⟩
      intro t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with small | rfl
      · exact earlier t small
      · exact ⟨i + 1, by rw [chosen, hj]⟩
    · rw [ite_eq_right eq, add_zero]
      refine ⟨j, hj, ?_, earlier⟩
      have small := next.2 (candidate nz hq)
      rw [chosen] at small
      exact lt_of_le_of_ne small (different_primes hp hq eq (Nat.succ_pos _))

lemma next_special (h : Greedy a) (i : ℕ) :
    a i < a (i + 1) ∧ Special (a (i + 1)) := by
  obtain ⟨nz, prev⟩ := record h i
  have ready : Ready (product a i) := by
    intro p hp
    obtain ⟨j, hj, _⟩ := prev p hp
    exact ⟨j, hj⟩
  obtain ⟨p, hp, chosen⟩ := smallest nz ready (h.2 i)
  obtain ⟨j, hj, small, _⟩ := prev p hp
  exact ⟨chosen ▸ small, Or.inr ⟨p, j, hp, chosen.trans (by rw [hj])⟩⟩

lemma occurs (h : Greedy a) (k : ℕ) : k ∈ Set.range a ↔ Special k := by
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inl h.1
    | succ i => exact (next_special h i).2
  · rintro (rfl | ⟨p, j, hp, rfl⟩)
    · exact ⟨0, h.1⟩
    have mono := strictMono_nat_of_lt_succ (fun i => (next_special h i).1)
    obtain ⟨t, eq, lt, earlier⟩ := (record h (p ^ (2 ^ j))).2 p hp
    rw [eq] at lt
    have step := (Nat.pow_lt_pow_iff_right hp.one_lt).mp ((mono.id_le _).trans_lt lt)
    exact earlier j ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp step)


/-- Every positive running product admits a next term. -/
lemma has_choice (n : ℕ) : ∃ b : ℕ, 1 < b ∧ sigmaSum n ∣ sigmaSum (n * b) := by
  by_cases z : n = 0
  · exact ⟨2, by decide, by rw [z, zero_mul]⟩
  exact ⟨_, candidate z Nat.prime_two⟩

noncomputable def chooseNext (n : ℕ) := Nat.find (has_choice n)

noncomputable def running : ℕ → ℕ
  | 0 => 1
  | i + 1 => running i * chooseNext (running i)

public theorem exists_greedy : ∃ a, Greedy a := by
  let a : ℕ → ℕ := fun i => Nat.casesOn i 1 (fun j => chooseNext (running j))
  have eq (i : ℕ) : product a i = running i := by
    induction i with
    | zero => simp [product, a, running]
    | succ i ih =>
      rw [show product a (i + 1) = product a i * a (i + 1) by rw [product, prod_range_succ]; rfl]
      rw [ih]
      rfl
  refine ⟨a, rfl, fun i => ?_⟩
  change IsLeast {b | 1 < b ∧ sigmaSum (product a i) ∣ sigmaSum (product a i * b)}
    (chooseNext (running i))
  rw [eq]
  exact ⟨Nat.find_spec (has_choice _), fun _ hb => Nat.find_min' (has_choice _) hb⟩

/-! ### Counting the terms dividing 2024^2024 -/

def indices : Finset (ℕ × ℕ) :=
  ({2} ×ˢ range 13) ∪ ({11, 23} ×ˢ range 11)

def value (z : ℕ × ℕ) : ℕ := z.1 ^ (2 ^ z.2)

lemma index_iff (p i : ℕ) :
    (p, i) ∈ indices ↔ p.Prime ∧ p ^ (2 ^ i) ∣ 2024 ^ 2024 := by
  have factor (p : ℕ) :
      (2024 ^ 2024 : ℕ).factorization p =
      2024 * ((if 2 = p then 3 else 0) + (if 11 = p then 1 else 0) +
        (if 23 = p then 1 else 0)) := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have base : Nat.factorization 2024 = Finsupp.single 2 3 + Finsupp.single 11 1 +
        Finsupp.single 23 1 := by
      rw [show 2024 = 2 ^ 3 * 11 * 23 by decide,
        Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),
        Nat.prime_two.factorization_pow, (show Nat.Prime 11 by decide).factorization,
        (show Nat.Prime 23 by decide).factorization]
    rw [base, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply]
  have lim (a b : ℕ) (lo : 2 ^ a ≤ b) (hi : b < 2 ^ (a + 1)) :
      2 ^ i ≤ b ↔ i < a + 1 := by
    constructor
    · exact fun h => (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_lt hi)
    · exact fun h => (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ h)).trans lo
  have big := lim 12 6072 (by decide) (by decide)
  have small := lim 10 2024 (by decide) (by decide)
  by_cases hp : p.Prime
  · rw [hp.pow_dvd_iff_le_factorization (by positivity), factor]
    simp only [indices, mem_union, mem_product, mem_singleton, mem_range, mem_insert]
    by_cases two : p = 2
    · subst p
      simpa [hp] using big.symm
    by_cases el : p = 11
    · subst p
      simpa [hp] using small.symm
    by_cases tw : p = 23
    · subst p
      simpa [hp] using small.symm
    simp [two, el, tw, Ne.symm two, Ne.symm el, Ne.symm tw, hp]
  · have a : p ≠ 2 := by rintro rfl; exact hp (by decide)
    have b : p ≠ 11 := by rintro rfl; exact hp (by decide)
    have c : p ≠ 23 := by rintro rfl; exact hp (by decide)
    simp only [indices, mem_union, mem_product, mem_singleton, mem_insert, hp, false_and, a, b, c,
      or_self]

lemma value_injective : Set.InjOn value indices := by
  rintro ⟨p, i⟩ hi ⟨q, j⟩ hj eq
  have hp := ((index_iff p i).mp hi).1
  have hq := ((index_iff q j).mp hj).1
  change p ^ (2 ^ i) = q ^ (2 ^ j) at eq
  obtain rfl : p = q := by
    by_contra ne
    exact different_primes hp hq ne (by positivity) eq
  have same := Nat.pow_right_injective hp.two_le eq
  exact Prod.ext rfl (Nat.pow_right_injective (le_refl 2) same)

open Classical in
@[expose] public noncomputable def common (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  N.divisors.filter (· ∈ Set.range a)

public theorem solution (a : ℕ → ℕ) (h : Greedy a) :
    (common a (2024 ^ 2024)).card = 36 := by
  classical
  have eq : common a (2024 ^ 2024) = insert 1 (indices.image value) := by
    ext k
    rw [common, mem_filter, Nat.mem_divisors, occurs h, mem_insert, mem_image]
    constructor
    · rintro ⟨⟨dv, _⟩, rfl | ⟨p, j, hp, rfl⟩⟩
      · exact Or.inl rfl
      exact Or.inr ⟨(p, j), (index_iff _ _).mpr ⟨hp, dv⟩, rfl⟩
    · rintro (rfl | ⟨⟨p, i⟩, hi, rfl⟩)
      · exact ⟨⟨one_dvd _, by positivity⟩, Or.inl rfl⟩
      obtain ⟨hp, dv⟩ := (index_iff p i).mp hi
      exact ⟨⟨dv, by positivity⟩, Or.inr ⟨p, i, hp, rfl⟩⟩
  have ne : 1 ∉ indices.image value := by
    intro he
    obtain ⟨⟨p, i⟩, hi, eq⟩ := mem_image.mp he
    exact (Nat.one_lt_pow (by positivity : 2 ^ i ≠ 0) ((index_iff p i).mp hi).1.one_lt).ne' eq
  rw [eq, card_insert_of_notMem ne, card_image_of_injOn value_injective]
  decide +kernel

end Bariz.Turkey.TST2024.P8
