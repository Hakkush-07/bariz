module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2011, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419817p2370454)

## Restatement

Let $t(n)$ be the sum of the binary digits of $n$, and let $k\ge2$ be an
integer.

(a) Prove that there is a sequence of odd integers $a_i\ge3$ such that
$t(a_1a_2\cdots a_m)=k$ for every $m\ge1$.

(b) Prove that $t(3\cdot5\cdots(2m+1))>k$ for all sufficiently large $m$.

## Solution

(a) Start with $a_1=2^k-1$. Given the current product $b$, choose
$r\ge1$ with $2^r\equiv1\pmod b$ by Euler's theorem. Then
$$
b'=(b-1)2^r+1
$$
is an odd multiple of $b$ greater than $b$, so we can take $b'/b$ as
the next term. Since $b$ is odd, the operation moves all its binary
digits except the last one $r$ places to the left. Thus $t(b')=t(b)$.

(b) Every positive multiple of $2^s-1$ has at least $s$ ones in binary.
Indeed, suppose the least counterexample is $n=a+2^sb$, where
$0\le a<2^s$. Then $b>0$, as $2^s-1$ itself has $s$ ones. Now $a+b$
is a smaller positive multiple, but
$$
t(a+b)\le t(a)+t(b)=t(n)
$$
since each carry decreases the digit sum. This is impossible.

For $m\ge2^k-1$ the product contains $2^{k+1}-1$. Applying the claim
with $s=k+1$ finishes the proof. $\square$
-/

namespace Bariz.Turkey.TST2011.P6

open Finset

@[expose] public def t (n : ℕ) := (Nat.digits 2 n).sum

private lemma zero : t 0 = 0 := by simp [t]

private lemma bit (b n : ℕ) (hb : b < 2) : t (b + 2 * n) = b + t n := by
  by_cases h : b ≠ 0 ∨ n ≠ 0
  · simp [t, Nat.digits_add 2 (by decide) b n hb h]
  · push Not at h
    simp [h]

private lemma twice (n : ℕ) : t (2 * n) = t n := by simpa using bit 0 n (by decide)

private lemma ones (s : ℕ) : t (2 ^ s - 1) = s := by
  induction s with
  | zero => exact zero
  | succ s ih =>
    have pos := Nat.two_pow_pos s
    rw [pow_succ, show 2 ^ s * 2 - 1 = 1 + 2 * (2 ^ s - 1) by omega,
      bit 1 _ (by decide), ih, add_comm]

private lemma increment (n : ℕ) : t (n + 1) ≤ t n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show n = 2 * (n / 2) by omega, add_comm _ 1, bit 1 _ (by decide), twice]
      omega
    · have h₁ := ih (n / 2) (by omega)
      have ht : t n = 1 + t (n / 2) :=
        (congrArg t (show n = 1 + 2 * (n / 2) by omega)).trans (bit 1 _ (by decide))
      rw [show n + 1 = 2 * (n / 2 + 1) by omega, twice, ht]
      omega

private lemma carry (a b : ℕ) : t (a + b) ≤ t a + t b := by
  by_cases h : a + b = 0
  · rw [h, zero]; omega
  have ih := carry (a / 2) (b / 2)
  have step := increment (a / 2 + b / 2)
  have bits (m) : t m = m % 2 + t (m / 2) :=
    (congrArg t (Nat.mod_add_div m 2).symm).trans (bit _ _ (by omega))
  rw [bits a, bits b, bits (a + b)]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  all_goals
    by_cases eq : (a + b) / 2 = a / 2 + b / 2
    · rw [eq]; omega
    · rw [show (a + b) / 2 = a / 2 + b / 2 + 1 by omega]; omega
termination_by a + b
decreasing_by omega

private lemma split_sum {s a : ℕ} (h : a < 2 ^ s) (b : ℕ) :
    t (a + 2 ^ s * b) = t a + t b := by
  induction s generalizing a with
  | zero => rw [show a = 0 by omega, zero, pow_zero, one_mul, zero_add, zero_add]
  | succ s ih =>
    rw [pow_succ] at h ⊢
    have eq : a + 2 ^ s * 2 * b = a % 2 + 2 * (a / 2 + 2 ^ s * b) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div]
      ring
    rw [eq, bit _ _ (by omega), ih (by omega), ← add_assoc,
      ← bit (a % 2) (a / 2) (by omega), Nat.mod_add_div]

private lemma multiples {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (h : 2 ^ s - 1 ∣ n) :
    s ≤ t n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 2 ^ s
    · rw [show n = 2 ^ s - 1 by have := Nat.le_of_dvd hn h; omega, ones]
    let a := n % 2 ^ s
    let b := n / 2 ^ s
    have eq : a + 2 ^ s * b = n := Nat.mod_add_div n _
    have ha : a < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    have hb : 0 < b := Nat.div_pos (by omega) (Nat.two_pow_pos s)
    have e : n = a + b + (2 ^ s - 1) * b := by
      rw [Nat.sub_mul, one_mul]
      have := Nat.le_mul_of_pos_left b (Nat.two_pow_pos s)
      omega
    have hd : 2 ^ s - 1 ∣ a + b := (Nat.dvd_add_iff_left (dvd_mul_right _ b)).mpr (e ▸ h)
    have pos : 0 < (2 ^ s - 1) * b :=
      Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow hs.ne' (by decide))) hb
    have key := ih (a + b) (by omega) (by omega) hd
    exact key.trans ((carry a b).trans_eq ((split_sum ha b).symm.trans (congrArg t eq)))

private def extend (n : ℕ) := 1 + 2 ^ n.totient * (n - 1)

private lemma extend_step {n : ℕ} (odd : Odd n) (large : 1 < n) :
    n ∣ extend n ∧ n < extend n ∧ Odd (extend n) ∧ t (extend n) = t n := by
  have h := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have he := (h.mul_right (n - 1)).add_left 1
  rw [one_mul, Nat.add_sub_of_le large.le] at he
  have pos := Nat.totient_pos.mpr (by omega : 0 < n)
  have big : n - 1 < 2 ^ n.totient * (n - 1) :=
    lt_mul_of_one_lt_left (by omega) (Nat.one_lt_pow pos.ne' (by decide))
  refine ⟨(he.dvd_iff dvd_rfl).mpr dvd_rfl, by unfold extend; omega, ?_, ?_⟩
  · have hd := dvd_mul_of_dvd_left (dvd_pow_self 2 pos.ne') (n - 1)
    rw [Nat.odd_iff]
    unfold extend
    omega
  · obtain ⟨r, hr⟩ := odd
    have z : ∀ l m, t (2 ^ l * m) = t m := by
      intro l m
      simpa [zero] using split_sum (a := 0) (Nat.two_pow_pos l) m
    unfold extend
    rw [show n - 1 = 2 * r by omega, mul_left_comm, bit 1 _ (by decide), z,
      hr, add_comm (2 * r), bit 1 _ (by decide)]

private def chain (k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ k - 1
  | i + 1 => extend (chain k i)

private lemma properties {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    Odd (chain k i) ∧ 1 < chain k i ∧ t (chain k i) = k := by
  induction i with
  | zero =>
    have hd := dvd_pow_self 2 (by omega : k ≠ 0)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    rw [chain, Nat.odd_iff, ones]
    omega
  | succ i ih =>
    have h := extend_step ih.1 ih.2.1
    exact ⟨h.2.2.1, ih.2.1.trans h.2.1, h.2.2.2.trans ih.2.2⟩

private lemma sequence {k : ℕ} (hk : 2 ≤ k) :
    ∃ a : ℕ → ℕ, (∀ i, Odd (a i) ∧ 3 ≤ a i) ∧
      ∀ m : ℕ, 0 < m → t (∏ i ∈ range m, a i) = k := by
  let a : ℕ → ℕ
    | 0 => chain k 0
    | i + 1 => chain k (i + 1) / chain k i
  have step_mul (i) : chain k i * a (i + 1) = chain k (i + 1) := by
    have h := properties hk i
    exact Nat.mul_div_cancel' (extend_step h.1 h.2.1).1
  refine ⟨a, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      have h := properties hk 0
      have o := h.1
      rw [Nat.odd_iff] at o
      change Odd (chain k 0) ∧ 3 ≤ chain k 0
      exact ⟨h.1, by omega⟩
    | succ i =>
      have eq := step_mul i
      have h := properties hk i
      have ho := (properties hk (i + 1)).1
      rw [← eq, Nat.odd_mul] at ho
      refine ⟨ho.2, ?_⟩
      have lt : chain k i < chain k (i + 1) := (extend_step h.1 h.2.1).2.1
      have gt : 1 < a (i + 1) := by
        by_contra! le
        have := Nat.mul_le_mul_left (chain k i) le
        omega
      have := Nat.odd_iff.mp ho.2
      omega
  · have e (m : ℕ) : (∏ i ∈ range (m + 1), a i) = chain k m := by
      induction m with
      | zero => simp [a]
      | succ i ih => rw [prod_range_succ, ih, step_mul]
    rintro (_ | i) h
    · omega
    · rw [e]
      exact (properties hk i).2.2

public theorem solution (k : ℕ) (hk : 2 ≤ k) :
    (∃ a : ℕ → ℕ, (∀ i, Odd (a i) ∧ 3 ≤ a i) ∧
      ∀ m : ℕ, 0 < m → t (∏ i ∈ range m, a i) = k) ∧
    ∃ N : ℕ, ∀ m ≥ N, k < t (∏ i ∈ range m, (2 * i + 3)) := by
  refine ⟨sequence hk, 2 ^ k - 1, fun m hm => ?_⟩
  have pos := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 2) + 3 := by rw [pow_succ]; omega
  apply multiples (s := k + 1) (Nat.succ_pos _) (Finset.prod_pos fun i _ => by omega)
  rw [h]
  exact dvd_prod_of_mem (fun i => 2 * i + 3) (mem_range.mpr (by omega))

end Bariz.Turkey.TST2011.P6
