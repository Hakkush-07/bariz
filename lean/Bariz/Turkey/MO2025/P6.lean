module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2025, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3733858p36709972)

## Restatement

Let $S$ consist of all integers that are sums of two integer squares. Suppose
$P\in\mathbb Z[X]$ satisfies $P(n)\in S\iff n\in S$ for every nonnegative integer
$n$. Prove that the degree of $P$ is odd.

## Solution

By the sum of two squares theorem, a positive integer belongs to $S$ exactly when
every prime $p\equiv 3\pmod 4$
occurs to an even exponent. Fix such a prime. If $p\nmid x$, then $x$ can
be approximated by sums of squares modulo any power of $p$. Indeed, the
sets of squares and of $x$ minus squares each have $(p+1)/2$ residues, so
they intersect. To lift $y=a^2+b^2\equiv x\pmod{p^k}$, choose $2xu\equiv1\pmod p$
and multiply $a,b$ by $1+(x-y)u$. This improves the congruence by one power.

**Claim.** If $P(xt^2)>0$ and $p\nmid x$, the exponent of $p$ in $P(xt^2)$
is even.

*Proof.* If it is $e$, take $y$ as above modulo $p^{e+1}$. Then $yt^2\in S$,
and $P(yt^2)$ has the same exponent as $P(xt^2)$. This works even for $x<0$. $\square$

Suppose the degree is even. The zero polynomial fails at $3$, and large
squares show that the leading coefficient is positive. Thus $P$ is positive
at both ends. Choose a large odd $t$ and put $M=P(7t^2)$. Since $7t^2$ is
$3$ modulo $4$, we have $M\notin S$. The only possible offending prime is $7$,
so $7M\in S$. On the other hand $N=P(-(st)^2)$ belongs to $S$ for every
positive integer $s$, by taking $x=-1$.

We can make $M$ and $N$ congruent modulo any prescribed power of $2$.
Indeed $1^2\equiv-7\pmod 8$, and a root $s$ modulo $2^k$ lifts to either
$s$ or $s+2^{k-1}$ modulo $2^{k+1}$. Choose the modulus so that after dividing
out all factors of $2$ in $M$, the two odd parts still agree modulo $4$.

Halving an even sum of two squares gives another sum of two squares, since
$(a^2+b^2)/2=((a+b)/2)^2+((a-b)/2)^2$. The odd parts of $7M$ and $N$ must
therefore both be $1$ modulo $4$, impossible since $7\equiv-1\pmod 4$. $\square$
-/

open Polynomial

namespace Bariz.Turkey.MO2025.P6

@[expose] public def TwoSquares (n : ℤ) : Prop := ∃ a b : ℤ, n = a ^ 2 + b ^ 2

variable {P : ℤ[X]} {p m n : ℕ} {x y : ℤ}

lemma TwoSquares.nonneg (h : TwoSquares x) : 0 ≤ x := by
  obtain ⟨a, b, rfl⟩ := h
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma TwoSquares.scale (h : TwoSquares x) (t : ℤ) : TwoSquares (x * t ^ 2) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨a * t, b * t, by ring⟩

/-- Fermat's two-square theorem, in terms of prime exponents. -/
lemma criterion (n : ℕ) : TwoSquares n ↔
    ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p) := by
  have bridge : TwoSquares n ↔ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
    constructor
    · rintro ⟨a, b, h⟩
      exact ⟨a.natAbs, b.natAbs, by
        apply Int.natCast_inj.mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, h]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨a, b, by push_cast; rfl⟩
  rw [bridge, Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp h3
    by_cases hd : p ∣ n
    · by_cases hn : n = 0
      · simp [hn]
      rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) h3
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Even.zero
  · intro h p hp h3
    have prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ prime]
    exact h p prime h3

/-- Congruence modulo one more power than divides m preserves the exponent. -/
lemma exponent_eq (hp : p.Prime) (hm : m ≠ 0) (h : m ≡ n [MOD p ^ (m.factorization p + 1)]) :
    n.factorization p = m.factorization p := by
  have top : ¬ p ^ (m.factorization p + 1) ∣ n :=
    mt (h.dvd_iff dvd_rfl).mpr (Nat.pow_succ_factorization_not_dvd hm hp)
  have hn : n ≠ 0 := by rintro rfl; exact top (dvd_zero _)
  have low : p ^ m.factorization p ∣ n :=
    (h.dvd_iff (pow_dvd_pow p (Nat.le_succ _))).mp
      ((hp.pow_dvd_iff_le_factorization hm).mpr le_rfl)
  rw [hp.pow_dvd_iff_le_factorization hn] at low top
  omega

/-- Lift a sum of squares for a unit modulo p to any power of p.
Multiplying both coordinates by 1 + (x-y)u corrects one digit at a time,
where 2xu is 1 modulo p. -/
lemma lift_unit (hp : p.Prime) (h3 : p % 4 = 3) (hx : ¬ (p : ℤ) ∣ x) (k : ℕ) :
    ∃ y : ℤ, TwoSquares y ∧ y ≡ x [ZMOD (p : ℤ) ^ (k + 1)] := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    obtain ⟨a, b, _, _, e⟩ := Nat.sq_add_sq_zmodEq p x
    exact ⟨_, ⟨a, b, rfl⟩, by simpa using e⟩
  | succ k ih =>
    obtain ⟨y, hy, h⟩ := ih
    have two : (2 : ZMod p) ≠ 0 := by
      have nd : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
    have unit : 2 * (x : ZMod p) ≠ 0 :=
      mul_ne_zero two (mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx)
    obtain ⟨u, hu⟩ := ZMod.intCast_surjective ((2 * (x : ZMod p))⁻¹)
    have inv : (p : ℤ) ∣ 1 - 2 * x * u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hu, mul_inv_cancel₀ unit, sub_self]
    have small := (h.of_dvd (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k))).dvd
    refine ⟨_, hy.scale (1 + (x - y) * u), Int.modEq_iff_dvd.mpr ?_⟩
    rw [show x - y * (1 + (x - y) * u) ^ 2 =
        (x - y) * (1 - 2 * x * u + (x - y) * (2 * u - y * u ^ 2)) by ring, pow_succ _ (k + 1)]
    exact mul_dvd_mul h.dvd (dvd_add inv (dvd_mul_of_dvd_left small _))

lemma eval_congr (P : ℤ[X]) {m : ℤ} (h : x ≡ y [ZMOD m]) :
    P.eval x ≡ P.eval y [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (h.dvd.trans (sub_dvd_eval_sub y x P))

variable (preserves : ∀ n : ℤ, 0 ≤ n → (TwoSquares (P.eval n) ↔ TwoSquares n))

include preserves in
/-- Even for negative inputs, approximation by sums of squares controls all
prime exponents except those of primes dividing the multiplier x. -/
lemma local_even (t : ℤ) (hm : 0 < m) (he : P.eval (x * t ^ 2) = m)
    (hp : p.Prime) (h3 : p % 4 = 3) (hx : ¬ (p : ℤ) ∣ x) :
    Even (m.factorization p) := by
  obtain ⟨y, hy, e⟩ := lift_unit hp h3 hx (m.factorization p)
  have hs := (preserves _ (hy.scale t).nonneg).mpr (hy.scale t)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hs.nonneg
  have eq := (eval_congr P (e.mul_right (t ^ 2))).symm
  rw [he, hn, ← Nat.cast_pow] at eq
  rw [hn] at hs
  rw [← exponent_eq hp hm.ne' (Int.natCast_modEq_iff.mp eq)]
  exact (criterion n).mp hs p hp h3

include preserves in
lemma negative_square (t : ℤ) (pos : 0 < P.eval (-(t ^ 2))) :
    TwoSquares (P.eval (-(t ^ 2))) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [hm] at pos ⊢
  apply (criterion m).mpr
  intro p hp h3
  refine local_even preserves (x := -1) t (by omega) (by simpa using hm) hp h3 ?_
  rw [dvd_neg]
  exact_mod_cast mt Nat.eq_one_of_dvd_one hp.ne_one

include preserves in
/-- At 7t² only 7 can occur to an odd exponent among primes congruent to 3
modulo 4. If the value fails the criterion, multiplying by 7 repairs it. -/
lemma seven_times_square (t : ℤ) (pos : 0 < P.eval (7 * t ^ 2)) (bad : ¬ TwoSquares (7 * t ^ 2)) :
    TwoSquares (7 * P.eval (7 * t ^ 2)) := by
  have fail := mt (preserves _ (by positivity : 0 ≤ 7 * t ^ 2)).mp bad
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [hm] at pos fail ⊢
  have hm' : 0 < m := by omega
  have seven : Nat.Prime 7 := by decide
  have other (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (ne : p ≠ 7) :
      Even (m.factorization p) := by
    apply local_even preserves t hm' hm hp h3
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp seven).mp ne
  have odd : ¬ Even (m.factorization 7) := by
    intro even
    apply fail
    apply (criterion m).mpr
    intro p hp h3
    by_cases eq : p = 7
    · rwa [eq]
    exact other p hp h3 eq
  rw [show (7 : ℤ) * m = ((7 * m : ℕ) : ℤ) by push_cast; rfl, criterion]
  intro p hp h3
  rw [Nat.factorization_mul (by decide : 7 ≠ 0) hm'.ne', Finsupp.add_apply]
  by_cases eq : p = 7
  · rw [eq, seven.factorization_self, Nat.even_iff]
    rw [Nat.even_iff] at odd
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp seven).mp eq),
    zero_add]
  exact other p hp h3 eq

/-- A sum of two squares is never 3 modulo 4. -/
lemma mod_four (s : TwoSquares x) : x % 4 ≠ 3 := by
  obtain ⟨a, b, rfl⟩ := s
  have residues (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
    rw [sq, Int.mul_emod]
    have r : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases r with h | h | h | h <;> rw [h] <;> decide
  have := residues a
  have := residues b
  omega

/-- If a² + b² is even, halve it using (a+b)/2 and (a-b)/2. -/
lemma halve (s : TwoSquares (2 * x)) : TwoSquares x := by
  obtain ⟨a, b, eq⟩ := s
  have h := congrArg (fun z => z % 2) eq
  change 2 * x % 2 = (a ^ 2 + b ^ 2) % 2 at h
  rw [Int.add_emod, sq, sq, Int.mul_emod a, Int.mul_emod b] at h
  have parity : a % 2 = b % 2 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] at h <;> omega
  obtain ⟨u, hu⟩ : 2 ∣ a + b := by omega
  obtain ⟨v, hv⟩ : 2 ∣ a - b := by omega
  refine ⟨u, v, ?_⟩
  nlinarith [congrArg (fun z : ℤ => z ^ 2) hu, congrArg (fun z : ℤ => z ^ 2) hv]

/-- If x and y agree to sufficiently many binary digits, 7x and y cannot
both be sums of squares. Divide out factors of 2 until x is odd. -/
lemma incompatible (k : ℕ) (pos : 0 < x) (small : x < 2 ^ k)
    (cong : x ≡ y [ZMOD (2 : ℤ) ^ (k + 2)]) (hx : TwoSquares (7 * x)) (hy : TwoSquares y) :
    False := by
  induction k generalizing x y with
  | zero => norm_num at small; omega
  | succ k ih =>
    have eq : x % 4 = y % 4 := cong.of_dvd (show (4 : ℤ) ∣ 2 ^ (k.succ + 2) from
      pow_dvd_pow (2 : ℤ) (show 2 ≤ k.succ + 2 by omega))
    have mx := mod_four hx
    have my := mod_four hy
    obtain ⟨a, rfl⟩ : 2 ∣ x := by omega
    obtain ⟨b, rfl⟩ : 2 ∣ y := by omega
    rw [pow_succ] at small
    rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ'] at cong
    rw [show 7 * (2 * a) = 2 * (7 * a) by ring] at hx
    exact ih (x := a) (y := b) (by omega) (by omega)
      (Int.ModEq.mul_left_cancel' (by decide : (2 : ℤ) ≠ 0) cong) (halve hx) (halve hy)

/-- Starting from 1² ≡ -7 modulo 8, change at most one binary digit at each step. -/
lemma root_neg_seven (k : ℕ) :
    ∃ s : ℤ, 0 < s ∧ s % 2 = 1 ∧ 2 ^ (k + 3) ∣ s ^ 2 + 7 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨s, pos, odd, d, hd⟩ := ih
    rw [show k.succ + 3 = (k + 3) + 1 by omega, pow_succ]
    by_cases h : 2 ∣ d
    · exact ⟨s, pos, odd, hd.symm ▸ mul_dvd_mul_left _ h⟩
    have step : (s + 2 ^ (k + 2)) ^ 2 + 7 =
        2 ^ (k + 3) * (d + s + 2 ^ (k + 1)) := by
      simp only [pow_add] at hd ⊢
      linear_combination hd
    have even : (2 : ℤ) ∣ d + s + 2 ^ (k + 1) := by rw [pow_succ]; omega
    refine ⟨s + 2 ^ (k + 2), by positivity, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [step]
      exact mul_dvd_mul_left _ even

/-- At large positive integers a nonzero polynomial has the sign of its
leading coefficient. In positive degree the product eventually exceeds any
bound M. This follows by Horner's rule, multiplying by X and adding constants. -/
lemma eventual_sign (P : ℤ[X]) (ne : P ≠ 0) (M : ℤ) :
    ∃ N : ℤ, ∀ z ≥ N, 0 < P.leadingCoeff * P.eval z ∧
      (0 < P.natDegree → M < P.leadingCoeff * P.eval z) := by
  induction P using Polynomial.recOnHornerConst generalizing M with
  | hC a =>
    have ha : a ≠ 0 := fun e => ne (by simp [e])
    refine ⟨0, fun z _ => ?_⟩
    rw [leadingCoeff_C, eval_C, natDegree_C]
    exact ⟨mul_self_pos.mpr ha, by simp⟩
  | ha p a _ deg _ ih =>
    have nz : p ≠ 0 := by rintro rfl; simp at deg
    obtain ⟨N, hN⟩ := ih nz (max M 0 - p.leadingCoeff * a)
    refine ⟨N, fun z hz => ?_⟩
    have h := (hN z hz).2 deg
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree (by simpa using deg)),
      eval_add, eval_C]
    constructor
    · linarith [le_max_right M 0]
    · intro; linarith [le_max_left M 0]
  | hX p hp ih =>
    obtain ⟨N, hN⟩ := ih hp 0
    refine ⟨max N (max M 0 + 1), fun z hz => ?_⟩
    rw [leadingCoeff_mul, leadingCoeff_X, mul_one, eval_mul, eval_X, ← mul_assoc]
    have pos := (hN z (le_trans (le_max_left _ _) hz)).1
    have big := le_trans (le_max_right _ _) hz
    have le := le_mul_of_one_le_left (by omega : 0 ≤ z)
      (show 1 ≤ p.leadingCoeff * p.eval z by omega)
    exact ⟨by omega, fun _ => by omega⟩

include preserves in
/-- A preserving polynomial is positive for large positive arguments. If its
degree is even, the same holds at the negative end. -/
lemma both_ends (even : Even P.natDegree) :
    ∃ N : ℤ, 0 < N ∧ ∀ z ≥ N, 0 < P.eval z ∧ 0 < P.eval (-z) := by
  have ne : P ≠ 0 := by
    intro h
    have hs := (preserves 3 (by decide)).mp (by rw [h, eval_zero]; exact ⟨0, 0, by decide⟩)
    exact mod_four hs rfl
  have lc : (P.comp (-X)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by simp), leadingCoeff_neg, leadingCoeff_X,
      even.neg_one_pow, mul_one]
  have ne' : P.comp (-X) ≠ 0 := by
    rw [Ne, ← leadingCoeff_eq_zero, lc, leadingCoeff_eq_zero]
    exact ne
  obtain ⟨L, hl⟩ := eventual_sign P ne 0
  obtain ⟨R, hr⟩ := eventual_sign (P.comp (-X)) ne' 0
  let N := max 1 (max L R)
  have pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have left : L ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have right : R ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have good : TwoSquares (N ^ 2) := ⟨N, 0, by ring⟩
  have nn := ((preserves _ good.nonneg).mpr good).nonneg
  have lead := pos_of_mul_pos_left (hl (N ^ 2) (by nlinarith)).1 nn
  refine ⟨N, pos, fun z hz => ?_⟩
  have lower := (hr z (right.trans hz)).1
  rw [lc, eval_comp, eval_neg, eval_X] at lower
  exact ⟨pos_of_mul_pos_right (hl z (left.trans hz)).1 lead.le,
    pos_of_mul_pos_right lower lead.le⟩

public theorem solution (P : ℤ[X])
    (h : ∀ n : ℤ, 0 ≤ n → (TwoSquares (P.eval n) ↔ TwoSquares n)) :
    Odd P.natDegree := by
  by_contra no
  obtain ⟨N, pos, big⟩ := both_ends h (Nat.not_odd_iff_even.mp no)
  -- Choose an odd t large enough that both ends of the polynomial are positive.
  let t := 2 * N + 1
  have ht : N ≤ t := by unfold t; omega
  have bad : ¬ TwoSquares (7 * t ^ 2) := by
    intro good
    apply mod_four good
    rw [show 7 * t ^ 2 = 4 * (7 * N ^ 2 + 7 * N + 1) + 3 by unfold t; ring]
    omega
  have px := (big (7 * t ^ 2) (by nlinarith)).1
  have sx := seven_times_square h t px bad
  -- Match this input by a negative square modulo an arbitrarily large power of 2.
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le px.le
  have small : P.eval (7 * t ^ 2) < (2 : ℤ) ^ k := by
    rw [hk]
    exact_mod_cast Nat.lt_two_pow_self
  obtain ⟨s, hs, _, hd⟩ := root_neg_seven k
  have hst : N ≤ s * t := by nlinarith
  have py := (big ((s * t) ^ 2) (by nlinarith)).2
  have sy := negative_square h (s * t) py
  have match_inputs : 7 * t ^ 2 ≡ -((s * t) ^ 2) [ZMOD (2 : ℤ) ^ (k + 2)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -((s * t) ^ 2) - 7 * t ^ 2 = (s ^ 2 + 7) * (-(t ^ 2)) by ring]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow 2 (by omega : k + 2 ≤ k + 3)).trans hd) _
  exact incompatible k px small (eval_congr P match_inputs) sx sy

end Bariz.Turkey.MO2025.P6
