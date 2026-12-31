module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2021, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570901p22068846)

## Restatement

Find all pairs of positive integers $(k,n)$ for which exactly one sixth
of the integers $a$ with $1\le a\le(nk)!$ satisfy
$\gcd\left(\binom ak,n\right)=1$.

## Solution

**Answer.** $k\in\{2,3,9\}$ and $n=2^u3^v$ with $u,v\ge1$.

For each prime $p\mid n$, write $k$ in base $p$ using $k$ digits,
allowing leading zeros. This is possible since $p^k>k$. By Lucas's
theorem, $p\nmid\binom ak$ if and only if each of the last $k$ digits
of $a$ is at least the corresponding digit of $k$. Thus a nonzero
digit $d$ of $k$ contributes a factor $(p-d)/p$ to the proportion
of suitable residues modulo $p^k$. A zero digit gives no restriction.

The product of these prime powers divides $(nk)!$. Indeed, the $k$
numbers $p,2p,\ldots,kp$ occur in the factorial. Hence by the Chinese
remainder theorem the desired proportion is the product of all the
factors $(p-d)/p$ over all primes dividing $n$.

Since the product is $1/6$, both $2$ and $3$ divide $n$. Also the
largest prime dividing $n$ occurs in the denominator but cannot divide
any numerator. Hence the only prime divisors are $2,3$.

Exactly one ternary digit is nonzero since each such digit contributes
a factor of $3$ to the denominator and none to the numerator. If that
digit is $2$, the ternary factor is $1/3$, so we need just one nonzero
binary digit. Thus $k=2\cdot3^j$ is a power of two, giving $k=2$.

Otherwise the ternary factor is $2/3$, so $k=3^j$ has exactly two
nonzero binary digits. Since it is odd, $3^j=1+2^i$ with $i\ge1$.
For $i=1$ this gives $k=3$. For $i\ge2$, reducing modulo $4$ gives
$j=2t$. Thus $(3^t-1)(3^t+1)=2^i$. The factors are powers of two
differing by $2$, so they are $2,4$ and $k=9$.

Conversely, the binary and ternary digits of $2,3,9$ give exactly
the products $1/2\cdot1/3$ or $1/4\cdot2/3$, as required. $\square$
-/

namespace Bariz.Turkey.TST2021.P9

open Finset

variable {p k m a b : ℕ}

private lemma quot_lt (hp : 0 < p) : a / p < m ↔ a < p * m := by
  rw [Nat.div_lt_iff_lt_mul hp, mul_comm]

private lemma digit (hp : p.Prime) :
    (¬p ∣ a.choose k) ↔ k % p ≤ a % p ∧ ¬p ∣ (a / p).choose (k / p) := by
  have : Fact p.Prime := ⟨hp⟩
  have eq := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := k)
  rw [eq.dvd_iff (dvd_refl p), hp.dvd_mul, not_or]
  suffices (¬p ∣ (a % p).choose (k % p)) ↔ k % p ≤ a % p by rw [this]
  constructor
  · intro h
    by_contra! bad
    exact h (by rw [Nat.choose_eq_zero_of_lt bad]; exact dvd_zero _)
  · intro le dvd
    have f : p ∣ (a % p).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial le]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _
    exact (Nat.mod_lt a hp.pos).not_ge (hp.dvd_factorial.mp f)

private lemma periodic (hp : p.Prime) (small : k < p ^ m)
    (eq : a ≡ b [MOD p ^ m]) : (¬p ∣ a.choose k) ↔ ¬p ∣ b.choose k := by
  induction m generalizing k a b with
  | zero =>
    have : k = 0 := by simpa using small
    simp [this]
  | succ m ih =>
    rw [pow_succ'] at small eq
    have lo : a % p = b % p := Nat.ModEq.of_dvd (dvd_mul_right _ _) eq
    have hi : a / p ≡ b / p [MOD p ^ m] := by
      unfold Nat.ModEq at *
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, eq]
    rw [digit hp, digit hp (a := b), lo,
      ih ((quot_lt hp.pos).mpr small) hi]

/-- A zero digit contributes the fraction 1/1. For a nonzero digit d
the fraction is (p-d)/p. -/
private def top (p k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (if k % p = 0 then 1 else p - k % p) * top p (k / p) m

private def bot (p k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (if k % p = 0 then 1 else p) * bot p (k / p) m

private def residues (p k m : ℕ) :=
  (range (p ^ m)).filter fun a => ¬p ∣ a.choose k

private lemma peel (hp : p.Prime) :
    (residues p k (m + 1)).card = (p - k % p) * (residues p (k / p) m).card := by
  rw [← Nat.card_Ico, ← card_product]
  apply card_bij (fun a _ => (a % p, a / p))
  · intro a ha
    simp only [residues, mem_filter, mem_range, pow_succ'] at ha
    rw [digit hp] at ha
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨ha.2.1, Nat.mod_lt _ hp.pos⟩,
      mem_filter.mpr ⟨mem_range.mpr ((quot_lt hp.pos).mpr ha.1), ha.2.2⟩⟩
  · intro a _ b _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    calc
      a = a % p + p * (a / p) := (Nat.mod_add_div ..).symm
      _ = b := by rw [h₁, h₂, Nat.mod_add_div]
  · rintro ⟨r, q⟩ h
    simp only [mem_product, mem_Ico, residues, mem_filter, mem_range] at h
    have mod : (r + p * q) % p = r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1.2]
    have div : (r + p * q) / p = q := by
      rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h.1.2, zero_add]
    refine ⟨r + p * q, ?_, by rw [mod, div]⟩
    rw [residues, mem_filter, mem_range, pow_succ', digit hp, ← quot_lt hp.pos,
      mod, div]
    exact ⟨h.2.1, h.1.1, h.2.2⟩

private lemma proportion (hp : p.Prime) (small : k < p ^ m) :
    (residues p k m).card * bot p k m = p ^ m * top p k m := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by simpa using small
    simp [this, top, bot, residues, hp.not_dvd_one]
  | succ m ih =>
    rw [pow_succ'] at small
    have h := ih ((quot_lt hp.pos).mpr small)
    rw [peel hp, bot, top, pow_succ', mul_mul_mul_comm, h]
    by_cases e : k % p = 0 <;> simp [e] <;> ring

private def period (k : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p ^ k

private def allowed (k : ℕ) (s : Finset ℕ) (a : ℕ) := ∀ p ∈ s, ¬p ∣ a.choose k

private instance (k : ℕ) (s : Finset ℕ) (a : ℕ) : Decidable (allowed k s a) := by
  unfold allowed
  infer_instance

private def block (k : ℕ) (s : Finset ℕ) := (range (period k s)).filter (allowed k s)

variable {s : Finset ℕ}

private lemma cop_prod {f : ℕ → ℕ} (h : ∀ q ∈ s, p.Coprime (f q)) :
    p.Coprime (∏ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [prod_insert hq]
    exact (h q (mem_insert_self ..)).mul_right (ih fun r hr => h r (mem_insert_of_mem hr))

private lemma small (hp : p.Prime) (k : ℕ) : k < p ^ k :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)

private lemma period_pos (h : ∀ q ∈ s, Nat.Prime q) : 0 < period k s :=
  prod_pos fun q hq => Nat.pow_pos (h q hq).pos

private lemma congruent (h : ∀ q ∈ s, Nat.Prime q) (eq : a ≡ b [MOD period k s]) :
    allowed k s a ↔ allowed k s b := by
  unfold allowed
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  exact periodic (h q hq) (small (h q hq) _) (eq.of_dvd (dvd_prod_of_mem (fun r => r ^ k) hq))

/-- Split a block into independent residues by the Chinese remainder theorem. -/
private lemma crt (hp : p.Prime) (hs : ∀ q ∈ s, Nat.Prime q) (fresh : p ∉ s) :
    (block k (insert p s)).card = (residues p k k).card * (block k s).card := by
  have cop : (p ^ k).Coprime (period k s) :=
    cop_prod fun q hq => Nat.coprime_pow_primes _ _ hp (hs _ hq) (fun e => fresh (e ▸ hq))
  have e : period k (insert p s) = p ^ k * period k s := prod_insert fresh
  have accepted (a : ℕ) : a ∈ block k (insert p s) ↔
      a < p ^ k * period k s ∧ (¬p ∣ a.choose k) ∧ allowed k s a := by
    simp only [block, mem_filter, mem_range, allowed, forall_mem_insert, e]
  rw [← card_product]
  apply card_bij (fun a _ => (a % p ^ k, a % period k s))
  · intro a ha
    obtain ⟨_, hit, good⟩ := (accepted a).mp ha
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hp.pos)),
        (periodic hp (small hp k) (Nat.mod_modEq ..)).mpr hit⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (period_pos hs)),
        (congruent hs (Nat.mod_modEq ..)).mpr good⟩⟩
  · intro a ha b hb eq
    have mod := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp (Prod.mk.inj eq)
    exact mod.eq_of_lt_of_lt ((accepted a).mp ha).1 ((accepted b).mp hb).1
  · rintro ⟨x, y⟩ h
    simp only [mem_product, residues, block, mem_filter, mem_range] at h
    let t := Nat.chineseRemainder cop x y
    have hx := t.property.1
    have hy := t.property.2
    refine ⟨t.val, (accepted _).mpr ⟨Nat.chineseRemainder_lt_mul cop _ _
      (Nat.pow_pos hp.pos).ne' (period_pos hs).ne',
      (periodic hp (small hp k) hx).mpr h.1.2, (congruent hs hy).mpr h.2.2⟩, ?_⟩
    exact Prod.ext ((show t.val % p ^ k = x % p ^ k from hx).trans (Nat.mod_eq_of_lt h.1.1))
      ((show t.val % period k s = y % period k s from hy).trans (Nat.mod_eq_of_lt h.2.1))

private lemma block_proportion (hs : ∀ q ∈ s, Nat.Prime q) :
    (block k s).card * (∏ q ∈ s, bot q k k) = period k s * (∏ q ∈ s, top q k k) := by
  induction s using Finset.induction_on with
  | empty => simp [block, period, filter_singleton, allowed]
  | @insert p s fresh ih =>
    have hp := hs p (mem_insert_self ..)
    have h : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    rw [crt hp h fresh, prod_insert fresh, prod_insert fresh, mul_mul_mul_comm,
      proportion hp (small hp k), ih h, show period k (insert p s) = p ^ k * period k s
        from prod_insert fresh]
    ring

private lemma enough_powers (hp : p.Prime) (k : ℕ) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : p * (k + 1) = (p * k + (p - 1)) + 1 := by
      rw [Nat.mul_succ]
      have := hp.pos
      omega
    rw [pow_succ', eq, Nat.factorial_succ]
    exact Nat.mul_dvd_mul (eq ▸ dvd_mul_right _ _)
      (ih.trans (Nat.factorial_dvd_factorial (Nat.le_add_right ..)))

private lemma fits {n : ℕ} (k : ℕ) :
    period k n.primeFactors ∣ (n * k).factorial := by
  apply prod_dvd_of_isRelPrime
  · intro p hp q hq pq
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _
      (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1 pq)
  · intro p hp
    obtain ⟨prime, dvd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact (enough_powers prime k).trans
      (Nat.factorial_dvd_factorial (Nat.mul_le_mul_right k (Nat.le_of_dvd (by omega) dvd)))

private lemma repeat_block (hs : ∀ q ∈ s, Nat.Prime q) (m : ℕ) :
    ((range (period k s * m)).filter (allowed k s)).card = (block k s).card * m := by
  let d := period k s
  have hd : 0 < d := period_pos hs
  conv_rhs => rhs; rw [← card_range m]
  rw [← card_product]
  apply card_bij (fun a _ => (a % d, a / d))
  · intro a ha
    obtain ⟨lt, good⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
      (congruent hs (Nat.mod_modEq ..)).mpr good⟩, mem_range.mpr
      ((quot_lt hd).mpr (mem_range.mp lt))⟩
  · intro a _ b _ eq
    obtain ⟨e, f⟩ := Prod.mk.inj eq
    calc
      a = a % d + d * (a / d) := (Nat.mod_add_div ..).symm
      _ = b := by rw [e, f, Nat.mod_add_div]
  · rintro ⟨r, q⟩ h
    simp only [mem_product, block, mem_filter, mem_range] at h
    have mod : (r + d * q) % d = r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1.1]
    have div : (r + d * q) / d = q := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h.1.1, zero_add]
    have lt : (r + d * q) / d < m := by rw [div]; exact h.2
    refine ⟨r + d * q, mem_filter.mpr ⟨mem_range.mpr ((quot_lt hd).mp lt), ?_⟩,
      by rw [mod, div]⟩
    exact (congruent hs (Nat.mod_modEq ..)).mp (by rw [mod]; exact h.1.2)

/-- The factor of six is cleared so the equality is exact even for small factorials. -/
@[expose] public def Matches (k n : ℕ) : Prop :=
  6 * ((Icc 1 (n * k).factorial).filter fun a => (a.choose k).gcd n = 1).card =
    (n * k).factorial

private lemma move_zero (hs : ∀ q ∈ s, Nat.Prime q) (div : period k s ∣ m) :
    ((Icc 1 m).filter (allowed k s)).card = ((range m).filter (allowed k s)).card := by
  symm
  have eq : allowed k s 0 ↔ allowed k s m :=
    congruent hs (Nat.modEq_zero_iff_dvd.mpr div).symm
  apply card_bij (fun a _ => if a = 0 then m else a)
  · intro a ha
    simp only [mem_filter, mem_Icc, mem_range] at ha ⊢
    split
    · next e => subst a; exact ⟨by omega, eq.mp ha.2⟩
    · exact ⟨by omega, ha.2⟩
  · intro a ha b hb e
    simp only [mem_filter, mem_range] at ha hb
    split_ifs at e <;> omega
  · intro a ha
    simp only [mem_filter, mem_Icc] at ha
    by_cases e : a = m
    · subst a
      exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), eq.mpr ha.2⟩, by simp⟩
    · exact ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), ha.2⟩, ite_eq_right (by omega)⟩

private lemma bot_pos (hp : p.Prime) (k m : ℕ) : 0 < bot p k m := by
  induction m generalizing k with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [bot]
    refine Nat.mul_pos ?_ (ih _)
    split
    · decide
    · exact hp.pos

/-- The problem reduces to multiplying the digit proportions for all primes dividing n. -/
private lemma criterion {n : ℕ} (hn : 0 < n) :
    Matches k n ↔ 6 * (∏ p ∈ n.primeFactors, top p k k) =
      ∏ p ∈ n.primeFactors, bot p k k := by
  let s := n.primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  have ok (a : ℕ) : (a.choose k).gcd n = 1 ↔ allowed k s a := by
    rw [← Nat.coprime_iff_gcd_eq_one, ← not_not (a := Nat.Coprime _ _),
      Nat.Prime.not_coprime_iff_dvd]
    unfold allowed s
    simp only [Nat.mem_primeFactors]
    aesop
  have eq : ((Icc 1 (n * k).factorial).filter fun a => (a.choose k).gcd n = 1) =
      (Icc 1 (n * k).factorial).filter (allowed k s) :=
    filter_congr fun a _ => ok a
  let d := ∏ p ∈ s, bot p k k
  let u := ∏ p ∈ s, top p k k
  have hd : 0 < d := prod_pos fun p h => bot_pos (hs p h) _ _
  have pos := Nat.factorial_pos (n * k)
  rw [Matches, eq, move_zero hs (fits k)]
  obtain ⟨l, hl⟩ := fits (n := n) k
  have cap : ((range (n * k).factorial).filter (allowed k s)).card * d =
      (n * k).factorial * u := by
    rw [hl, repeat_block hs, mul_right_comm, block_proportion hs]
    unfold u s
    ring
  rw [← Nat.mul_right_cancel_iff hd, mul_assoc, cap, mul_left_comm,
    Nat.mul_left_cancel_iff pos]

private lemma bot_base {q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (k m : ℕ) :
    p.Coprime (bot q k m) := by
  induction m generalizing k with
  | zero => exact Nat.coprime_one_right _
  | succ m ih =>
    rw [bot]
    refine Nat.Coprime.mul_right ?_ (ih _)
    split
    · exact Nat.coprime_one_right _
    · exact (Nat.coprime_primes hp hq).mpr ne

private lemma bot_dvd (hp : p.Prime) (hk : 0 < k) (lt : k < p ^ m) : p ∣ bot p k m := by
  induction m generalizing k with
  | zero => simp at lt; omega
  | succ m ih =>
    rw [bot]
    by_cases h : k % p = 0
    · rw [ite_eq_left h, one_mul]
      have pos : 0 < k / p := by
        have eq := Nat.mod_add_div k p
        by_contra! le
        rw [h, Nat.eq_zero_of_le_zero le, mul_zero] at eq
        omega
      exact ih pos ((quot_lt hp.pos).mpr (by rwa [pow_succ'] at lt))
    · rw [ite_eq_right h]
      exact dvd_mul_right ..

private lemma top_small {q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : q ≤ p) (k m : ℕ) :
    p.Coprime (top q k m) := by
  induction m generalizing k with
  | zero => exact Nat.coprime_one_right _
  | succ m ih =>
    rw [top]
    refine Nat.Coprime.mul_right ?_ (ih _)
    split
    · exact Nat.coprime_one_right _
    · apply hp.coprime_iff_not_dvd.mpr
      intro bad
      have := hq.pos
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt k hq.pos)) bad
      omega

/-- The largest prime cannot cancel against any numerator. -/
private lemma bases (hs : ∀ p ∈ s, Nat.Prime p) (hk : 0 < k)
    (eq : 6 * (∏ p ∈ s, top p k k) = ∏ p ∈ s, bot p k k) :
    s = {2, 3} := by
  have mem (p : ℕ) (hp : p.Prime) (d : p ∣ 6) : p ∈ s := by
    by_contra absent
    have co : p.Coprime (∏ q ∈ s, bot q k k) :=
      cop_prod fun q hq => bot_base hp (hs q hq) (fun e => absent (e ▸ hq)) _ _
    exact hp.coprime_iff_not_dvd.mp co (by rw [← eq]; exact dvd_mul_of_dvd_left d _)
  have two := mem 2 Nat.prime_two (by decide)
  have three := mem 3 Nat.prime_three (by decide)
  let x := s.max' ⟨2, two⟩
  have hx : x ∈ s := max'_mem ..
  have px := hs x hx
  have big : ∀ q ∈ s, q ≤ x := fun q hq => le_max' s q hq
  have co : x.Coprime (∏ q ∈ s, top q k k) :=
    cop_prod fun q hq => top_small px (hs q hq) (big q hq) _ _
  have div : x ∣ 6 * (∏ q ∈ s, top q k k) := by
    rw [eq]
    exact (bot_dvd px hk (small px k)).trans (dvd_prod_of_mem (fun q => bot q k k) hx)
  have d := co.dvd_mul_right.mp div
  have le : x ≤ 3 := by
    rcases (px.dvd_mul (m := 2) (n := 3)).mp d with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide : 0 < 3) h
  ext p
  simp only [mem_insert, mem_singleton]
  constructor
  · intro h
    have := big p h
    have := (hs p h).two_le
    omega
  · rintro (rfl | rfl) <;> assumption

private lemma zero_digits (p m : ℕ) : top p 0 m = 1 ∧ bot p 0 m = 1 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih => simp [top, bot, ih]

/-- If the denominator lacks two factors of p, strip the trailing
zeros to identify the only nonzero digit. -/
private lemma single_digit (hp : p.Prime) (hk : 0 < k) (lt : k < p ^ m)
    (few : ¬p ^ 2 ∣ bot p k m) :
    ∃ d j : ℕ, 0 < d ∧ d < p ∧ k = d * p ^ j ∧ top p k m = p - d ∧ bot p k m = p := by
  induction m generalizing k with
  | zero => simp at lt; omega
  | succ m ih =>
    rw [pow_succ', ← quot_lt hp.pos] at lt
    rw [bot] at few
    rw [bot, top]
    by_cases eq : k % p = 0
    · rw [ite_eq_left eq, one_mul] at few
      rw [ite_eq_left eq, one_mul, ite_eq_left eq, one_mul]
      have prod := Nat.div_add_mod k p
      rw [eq, add_zero] at prod
      have pos : 0 < k / p := by
        by_contra! bad
        rw [Nat.eq_zero_of_le_zero bad, mul_zero] at prod
        omega
      obtain ⟨d, j, hd, h, e, up, down⟩ := ih pos lt few
      refine ⟨d, j + 1, hd, h, ?_, up, down⟩
      rw [e] at prod
      rw [← prod, pow_succ]
      ring
    · rw [ite_eq_right eq] at few
      have zero : k / p = 0 := by
        by_contra! h
        exact few (by rw [sq]; exact Nat.mul_dvd_mul_left p (bot_dvd hp (Nat.pos_of_ne_zero h) lt))
      have le : k < p := by simpa using (quot_lt hp.pos (m := 1) (a := k)).mp (by omega)
      refine ⟨k, 0, hk, le, by simp, ?_⟩
      simp [zero, Nat.mod_eq_of_lt le, hk.ne', zero_digits]

private lemma binary_top (k m : ℕ) : top 2 k m = 1 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [top, ih, mul_one]
    split <;> omega

/-- The only powers of three one greater than a positive power of two. -/
private lemma gap {i t : ℕ} (hi : 0 < i) (eq : 3 ^ t = 1 + 2 ^ i) :
    3 ^ t = 3 ∨ 3 ^ t = 9 := by
  by_cases e : i = 1
  · left
    rw [eq, e]
    decide
  have mod : 3 ^ t % 4 = 1 := by
    have d : 4 ∣ 2 ^ i := Nat.pow_dvd_pow 2 (show 2 ≤ i by omega)
    rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd d]
  have even : t = 2 * (t / 2) := by
    by_contra! odd
    have one : t = 2 * (t / 2) + 1 := by omega
    have rem : 3 ^ t ≡ 3 [MOD 4] := by
      rw [one, pow_succ, pow_mul]
      simpa using ((show 3 ^ 2 ≡ 1 [MOD 4] by decide).pow (t / 2)).mul_right 3
    unfold Nat.ModEq at rem
    omega
  let z := 3 ^ (t / 2)
  have hz : 3 ^ t = z ^ 2 := by
    unfold z
    rw [← pow_mul, mul_comm (t / 2), ← even]
  have large : 3 ≤ z := by
    have pos : 0 < t := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, pow_zero] at eq
      have := Nat.pow_pos (n := i) (by decide : 0 < 2)
      omega
    exact Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ t / 2 by omega)
  have factors : (z - 1) * (z + 1) = 2 ^ i := by
    have h : z - 1 + 1 = z := by omega
    rw [hz] at eq
    nlinarith
  obtain ⟨u, _, a⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := i)).mp
    (show z - 1 ∣ 2 ^ i by rw [← factors]; exact dvd_mul_right ..)
  obtain ⟨v, _, b⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := i)).mp
    (show z + 1 ∣ 2 ^ i by rw [← factors]; exact dvd_mul_left ..)
  have le : u ≤ v := by
    by_contra! h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  have d : z - 1 ∣ z + 1 := by rw [a, b]; exact Nat.pow_dvd_pow _ le
  have bound := Nat.le_of_dvd (show 0 < z + 1 - (z - 1) by omega) (Nat.dvd_sub d (dvd_refl _))
  right
  rw [hz, show z = 3 by omega]
  decide

private lemma one_bit (hk : 0 < k) (lt : k < 2 ^ m) (eq : bot 2 k m = 2) :
    ∃ i : ℕ, k = 2 ^ i := by
  obtain ⟨d, i, pos, small, h, _, _⟩ := single_digit Nat.prime_two hk lt
    (by rw [eq]; decide)
  exact ⟨i, by rwa [show d = 1 by omega, one_mul] at h⟩

private lemma two_bits (hk : 0 < k) (eq : bot 2 k k = 4) {j : ℕ} (tern : k = 3 ^ j) :
    k = 3 ∨ k = 9 := by
  have odd : k % 2 = 1 := by rw [tern, Nat.pow_mod]; simp
  have tail : bot 2 (k / 2) (k - 1) = 2 := by
    have e : bot 2 k k = 2 * bot 2 (k / 2) (k - 1) := by
      conv_lhs => rhs; rw [show k = k - 1 + 1 by omega]
      rw [bot, odd]
      rfl
    omega
  have pos : 0 < k / 2 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, (zero_digits ..).2] at tail
    contradiction
  have lt : k / 2 < 2 ^ (k - 1) := by
    rw [quot_lt (by decide : 0 < 2), ← pow_succ', Nat.sub_add_cancel hk]
    exact Nat.lt_two_pow_self
  obtain ⟨i, hi⟩ := one_bit pos lt tail
  rw [tern]
  apply gap (i := i + 1) (by omega)
  rw [pow_succ', ← hi, ← tern]
  omega

private lemma possibilities (hk : 0 < k)
    (eq : 6 * top 3 k k = bot 2 k k * bot 3 k k) : k = 2 ∨ k = 3 ∨ k = 9 := by
  have few : ¬3 ^ 2 ∣ bot 3 k k := by
    intro h
    have bad : 9 ∣ 6 * top 3 k k := by rw [eq]; exact dvd_mul_of_dvd_right h _
    have good := Nat.prime_three.coprime_iff_not_dvd.mp
      (top_small Nat.prime_three Nat.prime_three le_rfl k k)
    omega
  obtain ⟨d, j, pos, lt, tern, up, down⟩ := single_digit Nat.prime_three hk
    (small Nat.prime_three k) few
  rw [up, down] at eq
  rcases (show d = 1 ∨ d = 2 by omega) with h | h <;> subst d
  · rw [one_mul] at tern
    exact Or.inr (two_bits hk (by omega) tern)
  · left
    obtain ⟨i, bin⟩ := one_bit hk (small Nat.prime_two k) (by omega)
    have zero : j = 0 := by
      by_contra! nz
      have dvd : 3 ∣ 2 ^ i := by
        rw [← bin, tern]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ nz) _
      exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)
    rw [tern, zero]
    rfl

public theorem solution {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Matches k n ↔ n.primeFactors = {2, 3} ∧ (k = 2 ∨ k = 3 ∨ k = 9) := by
  rw [criterion hn]
  constructor
  · intro h
    have eq := bases (fun _ hq => (Nat.mem_primeFactors.mp hq).1) hk h
    refine ⟨eq, possibilities hk ?_⟩
    simpa [eq, binary_top] using h
  · rintro ⟨eq, h⟩
    simp only [eq, prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), prod_singleton]
    rcases h with rfl | rfl | rfl <;> decide

end Bariz.Turkey.TST2021.P9
