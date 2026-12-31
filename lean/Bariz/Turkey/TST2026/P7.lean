module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2026, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804644p37636444) ·
[Author's solution](https://hakan-karakus.com/problems#2026-turkiye-tst-p7)

## Restatement

Let $a,d,r$ be positive integers. For each $n\ge1$, let $x_n$ be the smallest
prime divisor of $a^{dn+r}+1$.

(a) Prove that some value occurs infinitely often in the sequence $(x_n)$.

(b) Determine all triples $(a,d,r)$ for which $(x_n)$ is unbounded.

## Solution

For a positive integer $m$, let $v_2(m)$ denote the exponent of $2$ in its prime
factorization.

**Part (a).** We first show that such a value exists for every triple $(a,d,r)$. Let
$k=\gcd(r,d)$, and write $r=kr'$ and $d=kd'$. Then
$$
dn+r=k(d'n+r').
$$
The integer $d'n+r'$ is odd for infinitely many $n$. If $d'$ is odd, its parity
alternates, while if $d'$ is even, then $r'$ must be odd. For every such $n$,
$$
a^k+1\mid a^{k(d'n+r')}+1=a^{dn+r}+1.
$$
Therefore $x_n$ is at most the smallest prime divisor of the fixed integer $a^k+1$ for
infinitely many $n$. Only finitely many positive integers satisfy this bound, so one
value must occur infinitely often in $(x_n)$.

**Part (b).** The answer is precisely the triples satisfying
$$
a\text{ is even}\qquad\text{and}\qquad v_2(r)\geq v_2(d).
$$

If $a$ is odd, then $x_n=2$ for every $n$, so the sequence is bounded. We may
therefore assume that $a$ is even.

We claim first that if the sequence $v_2(dn+r)$ is unbounded, then $(x_n)$ is also
unbounded. For any positive integer $t$, choose $n=n_t$ such that $2^t\mid b$, where
$b=dn+r$, and put $p=x_n$ and $m=\operatorname{ord}_p(a)$. Since
$$
a^b\equiv-1\pmod p,
$$
we have $m\mid 2b$ but $m\nmid b$. Consequently $v_2(m)>t$. Since $m\mid p-1$, it
follows that
$$
2^{t+1}\mid p-1,
$$
and hence $p\geq 2^{t+1}+1$. Such values exist for every $t$, so $(x_n)$ is unbounded.

Suppose now that $v_2(r)\geq v_2(d)$. Write
$$
d=2^u d',\qquad r=2^{u+v}r',
$$
where $d'$ and $r'$ are odd and $v\geq0$. Then
$$
dn+r=2^u(d'n+2^v r').
$$
Because $d'$ is odd, it is invertible modulo every power of $2$. Thus, for every
positive integer $T$, we can choose a positive integer $n$ satisfying
$$
d'n+2^v r'\equiv0\pmod{2^T}.
$$
Hence $v_2(dn+r)$ is unbounded, and the preceding claim shows that $(x_n)$ is
unbounded.

Finally, suppose that $v_2(r)<v_2(d)$. Write
$$
r=2^u r',\qquad d=2^{u+v}d',
$$
where $r'$ and $d'$ are odd and $v\geq1$. We then have
$$
dn+r=2^u(2^v d'n+r'),
$$
whose second factor is always odd. Thus $v_2(dn+r)=u$ for every $n$, and $(dn+r)/2^u$
is odd. It follows that
$$
a^{2^u}+1\mid a^{dn+r}+1
$$
for every $n$. Therefore $x_n$ is bounded above by the smallest prime divisor of the
fixed integer $a^{2^u}+1$.

This proves the stated classification. $\square$

## Formalization

In fact, the minimum occurs infinitely often. If it occurs at $n$, set
$b=dn+r$. Replacing $n$ by $n+2bk$ replaces $b$ by the odd multiple
$b(1+2dk)$. The original number divides the new one, so the smallest
prime factor cannot increase, and by minimality it stays the same.

For odd $a$ all terms are two. If $v_2(r)<v_2(d)$, every exponent is an
odd multiple of $2^{v_2(r)}$, again giving a fixed bound.

Otherwise suppose $a$ is even and $v_2(r)\ge v_2(d)$. Remove the common
factor $2^{v_2(d)}$ from $d,r$. The new leading coefficient is odd, so
one can make the exponent divisible by any $2^k$. Indeed, given a solution
modulo $2^j$, either keep it or add $2^j$ to solve modulo $2^{j+1}$.

Take such an exponent $b$ and put $p=x_n$. This is an odd prime. Write
$p-1=2^u w$ with $w$ odd. If $u\le k$, then $p-1$ divides $bw$. Fermat's
theorem gives $a^{bw}\equiv1\pmod p$, whereas $a^b\equiv-1\pmod p$ gives
$a^{bw}\equiv-1\pmod p$. Hence $u>k$ and $p>k$.
-/

open Nat

namespace Bariz.Turkey.TST2026.P7

@[expose] public def term (a d r n : ℕ) := (a ^ (d * n + r) + 1).minFac

variable {a d r n k b : ℕ}

/-- Multiplying an exponent by an odd number can only decrease the
smallest prime factor. -/
lemma odd_multiple (ha : 0 < a) (b : ℕ) (odd : Odd k) :
    (a ^ (b * k) + 1).minFac ≤ (a ^ b + 1).minFac := by
  have pos := Nat.pow_pos ha (n := b)
  have dvd : a ^ b + 1 ∣ a ^ (b * k) + 1 := by
    have e := odd.add_dvd_pow_add_pow ((a : ℤ) ^ b) 1
    rw [one_pow, ← pow_mul] at e
    exact_mod_cast e
  exact minFac_le_of_dvd (minFac_prime (by omega : a ^ b + 1 ≠ 1)).two_le
    ((minFac_dvd _).trans dvd)

/-- In fact the minimum value occurs infinitely often. -/
lemma recurrence (ha : 0 < a) (hr : 0 < r) (d : ℕ) :
    ∃ v : ℕ, Set.Infinite {n | 0 < n ∧ term a d r n = v} := by
  classical
  have occ : ∃ v, ∃ n : ℕ, 0 < n ∧ term a d r n = v := ⟨_, 1, by decide, rfl⟩
  let v := Nat.find occ
  obtain ⟨n, hn, eq⟩ := Nat.find_spec occ
  let f (k : ℕ) := n + 2 * (d * n + r) * k
  have inj : Function.Injective f := fun _ _ e =>
    mul_left_cancel₀ (by positivity : 2 * (d * n + r) ≠ 0) (Nat.add_left_cancel e)
  refine ⟨v, (Set.infinite_range_of_injective inj).mono ?_⟩
  rintro _ ⟨k, rfl⟩
  have pos : 0 < f k := by unfold f; omega
  refine ⟨pos, le_antisymm ?_ (Nat.find_min' occ ⟨f k, pos, rfl⟩)⟩
  change term a d r (f k) ≤ Nat.find occ
  rw [← eq]
  unfold term
  rw [show d * f k + r = (d * n + r) * (2 * (d * k) + 1) by unfold f; ring]
  exact odd_multiple ha _ ⟨_, rfl⟩

/-- With odd leading coefficient we can make a linear expression
divisible by any power of two, lifting the solution one bit at a time. -/
lemma lift (odd : Odd d) (r k : ℕ) : ∃ n : ℕ, 0 < n ∧ 2 ^ k ∣ d * n + r := by
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, w, hw⟩ := ih
    rw [pow_succ]
    rcases Nat.even_or_odd w with even | ow
    · obtain ⟨j, hj⟩ := even_iff_two_dvd.mp even
      exact ⟨n, hn, j, by rw [hw, hj, mul_assoc]⟩
    · obtain ⟨j, hj⟩ := even_iff_two_dvd.mp (ow.add_odd odd)
      refine ⟨n + 2 ^ k, Nat.add_pos_left hn _, j, ?_⟩
      rw [mul_assoc, ← hj, mul_add, mul_add, add_right_comm, hw, mul_comm d]

lemma high_exponents (hd : 0 < d) (hr : 0 < r)
    (le : d.factorization 2 ≤ r.factorization 2) (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 2 ^ k ∣ d * n + r := by
  obtain ⟨u, w, hw, e⟩ := exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  have val : d.factorization 2 = u := by
    rw [e, factorization_mul_apply_of_coprime
      ((prime_two.coprime_iff_not_dvd.mpr hw).pow_left _),
      factorization_pow_self prime_two, factorization_eq_zero_of_not_dvd hw, add_zero]
  rw [val, ← prime_two.pow_dvd_iff_le_factorization hr.ne'] at le
  obtain ⟨s, rfl⟩ := le
  obtain ⟨n, hn, h⟩ := lift (not_even_iff_odd.mp (mt even_iff_two_dvd.mp hw)) s k
  refine ⟨n, hn, ?_⟩
  rw [e, mul_assoc, ← mul_add]
  exact dvd_mul_of_dvd_right h _

/-- If 2^k divides the exponent, it cannot contain the entire power
of two dividing p-1. Otherwise raising -1 to the odd part of p-1
would give 1 by Fermat's theorem. -/
lemma large_factor (ha : 0 < a) (even : Even a) (hb : 0 < b) (dvd : 2 ^ k ∣ b) :
    k < (a ^ b + 1).minFac := by
  let p := (a ^ b + 1).minFac
  have prime : p.Prime := minFac_prime (by have := Nat.pow_pos ha (n := b); omega)
  have pd : p ∣ a ^ b + 1 := minFac_dvd _
  have gt : 2 < p := by
    have two : 2 ∣ a ^ b := dvd_pow (even_iff_two_dvd.mp even) hb.ne'
    by_contra! h
    rw [le_antisymm h prime.two_le] at pd
    omega
  let : Fact p.Prime := ⟨prime⟩
  let : Fact (2 < p) := ⟨gt⟩
  have neg : (a : ZMod p) ^ b = -1 := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr pd
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at e
    exact eq_neg_of_add_eq_zero_left e
  have nonzero : (a : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hb.ne'] at neg
    exact neg_ne_zero.mpr one_ne_zero neg.symm
  obtain ⟨u, w, odd, eq⟩ := exists_eq_two_pow_mul_odd (by omega : p - 1 ≠ 0)
  have high : k < u := by
    by_contra! lo
    obtain ⟨v, hv⟩ := (pow_dvd_pow 2 lo).trans dvd
    apply ZMod.neg_one_ne_one (n := p)
    calc
      -1 = ((a : ZMod p) ^ b) ^ w := by rw [neg, odd.neg_one_pow]
      _ = ((a : ZMod p) ^ (p - 1)) ^ v := by
        rw [← pow_mul, ← pow_mul, eq, hv, mul_right_comm]
      _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one nonzero, one_pow]
  have le : 2 ^ u ≤ p - 1 := Nat.le_of_dvd (by omega) ⟨w, eq⟩
  exact high.trans ((Nat.lt_two_pow_self (n := u)).trans_le (le.trans (Nat.sub_le _ _)))

lemma low_exponents (ha : 0 < a) (hd : 0 < d) (hr : 0 < r)
    (low : r.factorization 2 < d.factorization 2) :
    ∃ B, ∀ n : ℕ, term a d r n ≤ B := by
  obtain ⟨u, w, hw, eq⟩ := exists_eq_pow_mul_and_not_dvd hr.ne' 2 (by decide)
  rw [eq, factorization_mul_apply_of_coprime
    ((prime_two.coprime_iff_not_dvd.mpr hw).pow_left _), factorization_pow_self prime_two,
    factorization_eq_zero_of_not_dvd hw, add_zero] at low
  obtain ⟨v, e⟩ := (prime_two.pow_dvd_iff_le_factorization hd.ne').mpr
    (show u + 1 ≤ d.factorization 2 from low)
  refine ⟨(a ^ (2 ^ u) + 1).minFac, fun n => ?_⟩
  have odd : Odd w := not_even_iff_odd.mp (mt even_iff_two_dvd.mp hw)
  have exp : d * n + r = 2 ^ u * (2 * (v * n) + w) := by rw [e, eq, pow_succ]; ring
  rw [term, exp]
  exact odd_multiple ha _ ((even_two.mul_right _).add_odd odd)

public theorem solution (a d r : ℕ) (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) :
    (∃ v : ℕ, Set.Infinite {n | 0 < n ∧ term a d r n = v}) ∧
    ((∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < term a d r n) ↔
      Even a ∧ d.factorization 2 ≤ r.factorization 2) := by
  refine ⟨recurrence ha hr d, ?_⟩
  constructor
  · intro unbounded
    constructor
    · by_contra ne
      obtain ⟨n, _, gt⟩ := unbounded 2
      have odd : Odd (a ^ (d * n + r)) := (not_even_iff_odd.mp ne).pow
      have e : term a d r n = 2 := (minFac_eq_two_iff _).mpr
        (even_iff_two_dvd.mp (odd.add_odd odd_one))
      omega
    · by_contra! low
      obtain ⟨B, h⟩ := low_exponents ha hd hr low
      obtain ⟨n, _, gt⟩ := unbounded B
      exact gt.not_ge (h n)
  · rintro ⟨even, le⟩ B
    obtain ⟨n, hn, hdvd⟩ := high_exponents hd hr le B
    exact ⟨n, hn, large_factor ha even (Nat.add_pos_right _ hr) hdvd⟩

end Bariz.Turkey.TST2026.P7
