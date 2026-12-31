module

public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2026, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804650p37636484)

## Restatement

For a positive integer $n$, let $\varphi(n)$ be the number of positive
integers at most $n$ that are coprime to $n$. Find all infinite sequences
$a_1,a_2,\ldots$ of positive integers satisfying
$$
\varphi(a_i)\varphi(a_{i+1})=a_i^2
$$
for every $i\ge1$.

## Solution

Write $x=a_i$, $y=a_{i+1}$. Euler's product formula gives
$$\varphi(y)\prod_{p\mid x}(p-1)=x\prod_{p\mid x}p$$
with both products over primes. If $x>1$, its largest prime divisor cannot
divide any $p-1$, so it divides $\varphi(y)$. As $\varphi(y)\mid y^2$ by the next
equation, this prime divides $y$ too.

Suppose a prime $p>3$ divides $x=2^k w$ with $w$ odd. Then $4\mid\varphi(w)$.
Indeed, if $4\nmid p-1$, the odd number $(p-1)/2>1$ has a prime divisor $q$.
Since $q\mid\varphi(x)\mid x^2$, we have $pq\mid w$ and can use
$4\mid\varphi(pq)$. Thus $v_2(\varphi(x))>k$, forcing
$v_2(\varphi(y))<v_2(\varphi(x))$. Persistence of a prime above 3 would
make this descent infinite.

Every term greater than one must be even, since otherwise its totient is
even and its square odd. Thus $a_1=2^u3^v$ with $u,v\ge0$, where $v=0$ if $u=0$. The
following rules describe all possible continuations.

* A one may be followed by one or two.
* A positive power of two may be multiplied by four or six.
* A number $2^u3^v$ with $u,v>0$ must be multiplied by nine.

These follow by substituting the respective totients $1,x/2,x/3$.
Conversely every listed transition satisfies the equation. $\square$
-/

open Nat Finset

namespace Bariz.Turkey.TST2026.P5

/-- Number the terms from zero. -/
@[expose] public def Valid (a : ℕ → ℕ) :=
  (∀ i, 0 < a i) ∧ ∀ i, φ (a i) * φ (a (i + 1)) = a i ^ 2

/-- A one can stay at one or become two. A positive power of two can be
multiplied by four or six. Once a factor of three appears, multiply by nine. -/
@[expose] public def Step (x y : ℕ) : Prop :=
  (x = 1 ∧ (y = 1 ∨ y = 2)) ∨
  (∃ u : ℕ, x = 2 ^ (u + 1) ∧ (y = 4 * x ∨ y = 6 * x)) ∨
  (∃ u v : ℕ, x = 2 ^ (u + 1) * 3 ^ (v + 1) ∧ y = 9 * x)

variable {a : ℕ → ℕ} {x y p q : ℕ}

def Large (x : ℕ) := ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ x

lemma smaller (hp : p.Prime) (s : Finset ℕ) (bound : ∀ q ∈ s, 2 ≤ q ∧ q ≤ p) :
    ¬p ∣ ∏ q ∈ s, (q - 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert q s h ih =>
    rw [prod_insert h, hp.dvd_mul]
    obtain ⟨lo, hi⟩ := bound q (mem_insert_self _ _)
    exact not_or.mpr ⟨fun d => by have := Nat.le_of_dvd (by omega : 0 < q - 1) d; omega,
      ih fun r hr => bound r (mem_insert_of_mem hr)⟩

/-- The largest prime divisor of x must divide the next totient. -/
lemma persists (hx : 0 < x) (step : φ x * φ y = x ^ 2) (next : φ y ∣ y ^ 2)
    (big : Large x) : Large y := by
  obtain ⟨q, hq, h, d⟩ := big
  have mem := mem_primeFactors.mpr ⟨hq, d, hx.ne'⟩
  let p := x.primeFactors.max' ⟨q, mem⟩
  have hp := prime_of_mem_primeFactors (show p ∈ x.primeFactors from max'_mem _ _)
  have le (r) (hr : r ∈ x.primeFactors) : r ≤ p := le_max' _ _ hr
  have eq : φ y * (∏ r ∈ x.primeFactors, (r - 1)) = x * ∏ r ∈ x.primeFactors, r := by
    apply mul_left_cancel₀ hx.ne'
    rw [← mul_assoc, mul_comm x (φ y), mul_assoc, ← totient_mul_prod_primeFactors,
      ← mul_assoc, mul_comm (φ y), step, sq, mul_assoc]
  have dv : p ∣ φ y * (∏ r ∈ x.primeFactors, (r - 1)) := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_of_mem_primeFactors (max'_mem _ _)) _
  have pd := (hp.dvd_mul.mp dv).resolve_right (smaller hp _ fun r hr =>
    ⟨(prime_of_mem_primeFactors hr).two_le, le r hr⟩)
  exact ⟨p, hp, h.trans_le (le _ mem), hp.dvd_of_dvd_pow (pd.trans next)⟩

/-- Either 4 divides p-1, or p-1 has an odd prime factor q. In the
second case both p and q divide the odd part w, so φ(pq) contributes two twos. -/
lemma four (hp : p.Prime) (big : 3 < p) (d : p ∣ x)
    (closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p - 1 → q ∣ x) : 4 ∣ φ x := by
  by_cases h : 4 ∣ p - 1
  · exact h.trans (by rw [← totient_prime hp]; exact totient_dvd_of_dvd d)
  have even := even_iff_two_dvd.mp (totient_even (show 2 < p by omega))
  rw [totient_prime hp] at even
  obtain ⟨k, hk⟩ := even
  obtain ⟨q, hq, dk⟩ := exists_prime_and_dvd (by omega : k ≠ 1)
  have dv : q ∣ p - 1 := hk.symm ▸ dvd_mul_of_dvd_right dk 2
  have q2 : q ≠ 2 := by rintro rfl; omega
  have dq := closed q hq q2 dv
  have q3 : 2 < q := by have := hq.two_le; omega
  have cp : p.Coprime q := (coprime_primes hp hq).mpr (by
    have := Nat.le_of_dvd (by omega : 0 < p - 1) dv
    omega)
  apply dvd_trans _ (totient_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd d dq))
  rw [totient_mul cp]
  exact Nat.mul_dvd_mul (even_iff_two_dvd.mp (totient_even (by omega : 2 < p)))
    (even_iff_two_dvd.mp (totient_even q3))

lemma excess (hx : 0 < x) (closed : φ x ∣ x ^ 2) (large : Large x) :
    x.factorization 2 < (φ x).factorization 2 := by
  obtain ⟨p, hp, big, d⟩ := large
  obtain ⟨k, w, odd, eq⟩ := exists_eq_pow_mul_and_not_dvd hx.ne' 2 (by decide)
  have into (q : ℕ) (hq : q.Prime) (ne : q ≠ 2) (dv : q ∣ x) : q ∣ w := by
    rw [eq] at dv
    exact ((coprime_primes hq prime_two).mpr ne |>.pow_right k).dvd_of_dvd_mul_left dv
  have fw : 4 ∣ φ w := by
    apply four hp big (into p hp (by omega) d)
    intro q hq e dq
    apply into q hq e
    rw [← totient_prime hp] at dq
    exact hq.dvd_of_dvd_pow (dq.trans ((totient_dvd_of_dvd d).trans closed))
  have cp := (prime_two.coprime_iff_not_dvd.mpr odd).pow_left k
  have val : x.factorization 2 = k := by
    rw [eq, factorization_mul_apply_of_coprime cp, factorization_pow_self prime_two,
      factorization_eq_zero_of_not_dvd odd, add_zero]
  rw [val, ← Nat.succ_le_iff, ← prime_two.pow_dvd_iff_le_factorization (totient_pos.mpr hx).ne',
    eq, totient_mul cp]
  cases k with
  | zero => simpa using dvd_trans (by decide : 2 ∣ 4) fw
  | succ k =>
    rw [totient_prime_pow_succ prime_two, show 2 - 1 = 1 by decide, mul_one, pow_succ, pow_succ,
      mul_assoc]
    exact Nat.mul_dvd_mul_left _ fw

lemma no_large (h : Valid a) (i : ℕ) : ¬ Large (a i) := by
  intro large
  have drop (j : ℕ) (big : Large (a j)) :
      (φ (a (j + 1))).factorization 2 < (φ (a j)).factorization 2 := by
    have eq := congrArg (fun x : ℕ => x.factorization 2) (h.2 j)
    rw [factorization_mul (totient_pos.mpr (h.1 _)).ne' (totient_pos.mpr (h.1 _)).ne',
      Finsupp.add_apply, sq, factorization_mul (h.1 j).ne' (h.1 j).ne', Finsupp.add_apply] at eq
    have := excess (h.1 j) (dvd_of_mul_right_eq _ (h.2 j)) big
    omega
  generalize he : (φ (a i)).factorization 2 = k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    exact ih _ ((drop i large).trans_eq he) (i + 1)
      (persists (h.1 i) (h.2 i) (dvd_of_mul_right_eq _ (h.2 _)) large) rfl

def Two (x : ℕ) := ∃ u : ℕ, x = 2 ^ (u + 1)
def Mixed (x : ℕ) := ∃ u v : ℕ, x = 2 ^ (u + 1) * 3 ^ (v + 1)

lemma shape (h : Valid a) (i : ℕ) : a i = 1 ∨ Two (a i) ∨ Mixed (a i) := by
  have hx := h.1 i
  by_cases one : a i = 1
  · exact .inl one
  have even : 2 ∣ a i := by
    by_cases le : a i ≤ 2
    · rw [show a i = 2 by omega]
    apply prime_two.dvd_of_dvd_pow (n := 2)
    rw [← h.2 i]
    exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (totient_even (by omega))) _
  obtain ⟨u, y, hy, e⟩ := exists_eq_pow_mul_and_not_dvd hx.ne' 2 (by decide)
  obtain _ | u := u
  · simp only [pow_zero, one_mul] at e
    exact (hy (e ▸ even)).elim
  have yn : y ≠ 0 := by intro z; rw [z, mul_zero] at e; omega
  obtain ⟨v, w, hw, d⟩ := exists_eq_pow_mul_and_not_dvd yn 3 (by decide)
  have last : w = 1 := by
    by_contra bad
    obtain ⟨p, hp, dvd⟩ := exists_prime_and_dvd bad
    have py : p ∣ y := d.symm ▸ dvd_mul_of_dvd_right dvd _
    have ne : p ≠ 2 := by rintro rfl; contradiction
    have ne' : p ≠ 3 := by rintro rfl; contradiction
    exact no_large h i ⟨p, hp, by have := hp.two_le; omega,
      by rw [e]; exact dvd_mul_of_dvd_right py _⟩
  rw [last, mul_one] at d
  rw [d] at e
  cases v with
  | zero => rw [pow_zero, mul_one] at e; exact .inr (.inl ⟨u, e⟩)
  | succ v => exact .inr (.inr ⟨u, v, e⟩)

lemma two_value (t : Two x) : 2 * φ x = x := by
  obtain ⟨u, rfl⟩ := t
  rw [totient_prime_pow_succ prime_two, pow_succ, show 2 - 1 = 1 by decide, mul_one, mul_comm]

lemma mixed_value (t : Mixed x) : 3 * φ x = x := by
  obtain ⟨u, v, rfl⟩ := t
  have cp : Nat.Coprime 2 3 := by decide
  rw [totient_mul ((cp.pow_left _).pow_right _), totient_prime_pow_succ prime_two,
    totient_prime_pow_succ prime_three, pow_succ, pow_succ, show 2 - 1 = 1 by decide,
    show 3 - 1 = 2 by decide]
  ring

lemma next_value (hx : 0 < x) (step : φ x * φ y = x ^ 2) (r : ℕ) (e : r * φ x = x) :
    φ y = r * x := by
  apply mul_left_cancel₀ (totient_pos.mpr hx).ne'
  rw [step, ← mul_assoc, mul_comm (φ x), e, sq]

lemma transition (h : Valid a) (i : ℕ) : Step (a i) (a (i + 1)) := by
  have step := h.2 i
  rcases shape h i with one | two | mixed
  · rw [one, totient_one, one_mul, one_pow] at step
    exact .inl ⟨one, totient_eq_one_iff.mp step⟩
  · have next := next_value (h.1 i) step 2 (two_value two)
    obtain ⟨u, e⟩ := two
    refine .inr (.inl ⟨u, e, ?_⟩)
    rcases shape h (i + 1) with one | t | t
    · rw [one, totient_one] at next; omega
    · left; linarith [two_value t]
    · right; linarith [mixed_value t]
  · have next := next_value (h.1 i) step 3 (mixed_value mixed)
    obtain ⟨u, v, e⟩ := mixed
    refine .inr (.inr ⟨u, v, e, ?_⟩)
    rcases shape h (i + 1) with one | ⟨j, t⟩ | t
    · rw [one, totient_one] at next; omega
    · rw [t, totient_prime_pow_succ prime_two, show 2 - 1 = 1 by decide, mul_one] at next
      have d : 3 ∣ 2 ^ j := next.symm ▸ dvd_mul_right 3 _
      exact absurd (prime_three.dvd_of_dvd_pow d) (by decide)
    · linarith [mixed_value t]

lemma check_step (s : Step x y) : 0 < x ∧ φ x * φ y = x ^ 2 := by
  rcases s with ⟨rfl, rfl | rfl⟩ | ⟨u, e, rfl | rfl⟩ | ⟨u, v, e, rfl⟩
  · simp
  · simp
  · have t := two_value (x := x) ⟨u, e⟩
    have y := two_value (x := 4 * x) ⟨u + 2, by
      rw [e, show u + 2 + 1 = u + 1 + 2 by omega, pow_add 2 (u + 1) 2]; ring⟩
    refine ⟨by rw [e]; exact Nat.two_pow_pos _, ?_⟩
    have g : φ (4 * x) = 2 * x := by omega
    rw [g, ← mul_assoc, mul_comm (φ x), t, sq]
  · have t := two_value (x := x) ⟨u, e⟩
    have y := mixed_value (x := 6 * x) ⟨u + 1, 0, by rw [e, pow_succ 2 (u + 1)]; ring⟩
    refine ⟨by rw [e]; exact Nat.two_pow_pos _, ?_⟩
    have g : φ (6 * x) = 2 * x := by omega
    rw [g, ← mul_assoc, mul_comm (φ x), t, sq]
  · have t := mixed_value (x := x) ⟨u, v, e⟩
    have y := mixed_value (x := 9 * x) ⟨u, v + 2, by
      rw [e, show v + 2 + 1 = v + 1 + 2 by omega, pow_add 3]; ring⟩
    refine ⟨by rw [e]; exact Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by decide) _), ?_⟩
    have g : φ (9 * x) = 3 * x := by omega
    rw [g, ← mul_assoc, mul_comm (φ x), t, sq]

public theorem solution (a : ℕ → ℕ) : Valid a ↔ ∀ i, Step (a i) (a (i + 1)) :=
  ⟨transition, fun h => ⟨fun i => (check_step (h i)).1, fun i => (check_step (h i)).2⟩⟩

end Bariz.Turkey.TST2026.P5
