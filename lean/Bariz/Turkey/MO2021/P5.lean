module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2021, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2751585p24027865)

## Restatement

Let $a,b,c,d$ be positive integers. Suppose only finitely many primes
divide at least one of the numbers $ab^n+cd^n$, $n=1,2,\ldots$.
Prove that $b=d$.

## Solution

Divide $b,d$ by their greatest common divisor. This only removes factors
from each term, so we may assume $\gcd(b,d)=1$. Let $S$ be a finite set
containing all primes that occur, and put $M=ac(a+c)$.

For each $p\in S$, put $r_p=v_p(M)+1$. Take $n>M$ large enough that for
every $p\in S$ we have $n\ge r_p$ and $\varphi(p^{r_p})\mid n$.
By Euler's theorem, modulo $p^{r_p}$ each of $b^n,d^n$ is $1$ if its
base is coprime to $p$, and $0$ otherwise. They cannot both be $0$.
Thus $ab^n+cd^n$ is congruent to one of $a,c,a+c$, each of which divides
$M$. None is divisible by $p^{r_p}$, so
$$
v_p(ab^n+cd^n)\le v_p(M).
$$
Since this holds for every $p\in S$, we get $ab^n+cd^n\mid M$.
But if either base were at least $2$, we would have
$ab^n+cd^n\ge 2^n>n>M$. Hence both reduced bases are $1$. $\square$
-/

namespace Bariz.Turkey.MO2021.P5

open Finset

variable {a b c d p r n : ℕ}

/-- One exponent can be chosen to meet all the local requirements. -/
private lemma exponent (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (M : ℕ) :
    ∃ n > M, ∀ p ∈ S, let r := M.factorization p + 1
      r ≤ n ∧ (p ^ r).totient ∣ n := by
  let period (p : ℕ) :=
    (M.factorization p + 1) * (p ^ (M.factorization p + 1)).totient
  have pos : 0 < ∏ p ∈ S, period p :=
    prod_pos fun p hp => Nat.mul_pos (Nat.succ_pos _)
      (Nat.totient_pos.mpr (pow_pos (pr p hp).pos _))
  let n := (M + 1) * ∏ p ∈ S, period p
  have large : M < n := Nat.le_mul_of_pos_right (M + 1) pos
  refine ⟨n, large, ?_⟩
  intro p hp
  have dv : period p ∣ n := (dvd_prod_of_mem period hp).trans (dvd_mul_left _ _)
  exact ⟨Nat.le_of_dvd (Nat.zero_lt_of_lt large) ((dvd_mul_right _ _).trans dv),
    (dvd_mul_left _ _).trans dv⟩

private lemma residue (hp : p.Prime) (hn : r ≤ n) (dv : (p ^ r).totient ∣ n) (x : ℕ) :
    x ^ n ≡ (if p ∣ x then 0 else 1) [MOD p ^ r] := by
  split
  next h =>
    exact Nat.modEq_zero_iff_dvd.mpr
      ((pow_dvd_pow_of_dvd h r).trans (pow_dvd_pow x hn))
  next h =>
    have cop := ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right r)
    obtain ⟨k, rfl⟩ := dv
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow k

private lemma divides_constant (hbd : b.Coprime d) (hp : p.Prime)
    (hn : r ≤ n) (dv : (p ^ r).totient ∣ n)
    (h : p ^ r ∣ a * b ^ n + c * d ^ n) : p ^ r ∣ a * c * (a + c) := by
  have e := ((residue hp hn dv b).mul_left a).add ((residue hp hn dv d).mul_left c)
  have t := (e.dvd_iff (dvd_refl _)).mp h
  by_cases hb : p ∣ b
  · have hd := hp.coprime_iff_not_dvd.mp (hbd.of_dvd_left hb)
    simp only [hb, hd, ite_true, ite_false, mul_one, mul_zero, zero_add] at t
    exact t.trans ((dvd_mul_left c a).trans (dvd_mul_right _ _))
  by_cases hd : p ∣ d
  · simp only [hb, hd, ite_true, ite_false, mul_one, mul_zero, add_zero] at t
    exact t.trans ((dvd_mul_right a c).trans (dvd_mul_right _ _))
  · simp only [hb, hd, ite_false, mul_one] at t
    exact t.trans (dvd_mul_left _ _)

private lemma reduced (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : b.Coprime d) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (cover : ∀ n > 0, ∀ p : ℕ, p.Prime → p ∣ a * b ^ n + c * d ^ n → p ∈ S) : b = d := by
  let M := a * c * (a + c)
  have mpos : 0 < M := by unfold M; positivity
  obtain ⟨n, large, cond⟩ := exponent S pr M
  have np := mpos.trans large
  let X := a * b ^ n + c * d ^ n
  have xp : 0 < X := by unfold X; positivity
  have sub : X ∣ M := by
    apply (Nat.factorization_le_iff_dvd xp.ne' mpos.ne').mp
    intro p
    by_contra! high
    have pp : p.Prime := by
      by_contra no
      rw [Nat.factorization_eq_zero_of_not_prime X no] at high
      omega
    have mem := cover n np p pp (Nat.dvd_of_factorization_pos (by omega : X.factorization p ≠ 0))
    have dv := (pp.pow_dvd_iff_le_factorization xp.ne').mpr high
    have e : p ^ (M.factorization p + 1) ∣ M :=
      divides_constant hbd pp (cond p mem).1 (cond p mem).2 dv
    have := (pp.pow_dvd_iff_le_factorization mpos.ne').mp e
    omega
  have le := Nat.le_of_dvd mpos sub
  have small (x : ℕ) (h : x ^ n ≤ X) : x < 2 := by
    by_contra! bad
    have bound := (Nat.pow_le_pow_left bad n).trans (h.trans le)
    exact (large.trans Nat.lt_two_pow_self).not_ge bound
  have b1 := small b ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _))
  have d1 := small d ((Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_left _ _))
  omega

public theorem solution {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : {p : ℕ | p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p ∣ a * b ^ n + c * d ^ n}.Finite) :
    b = d := by
  let g := b.gcd d
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d hb
  have gb : g ∣ b := Nat.gcd_dvd_left _ _
  have gd : g ∣ d := Nat.gcd_dvd_right _ _
  have eq : b / g = d / g := by
    refine reduced ha (Nat.div_pos (Nat.le_of_dvd hb gb) gp) hc
      (Nat.div_pos (Nat.le_of_dvd hd gd) gp) (Nat.coprime_div_gcd_div_gcd gp) h.toFinset
      (fun _ hp => (h.mem_toFinset.mp hp).1) ?_
    intro n hn p hp dv
    refine h.mem_toFinset.mpr ⟨hp, n, hn, ?_⟩
    have factor : a * b ^ n + c * d ^ n =
        (a * (b / g) ^ n + c * (d / g) ^ n) * g ^ n := by
      rw [add_mul, mul_assoc, mul_assoc c, ← mul_pow, ← mul_pow,
        Nat.div_mul_cancel gb, Nat.div_mul_cancel gd]
    rw [factor]
    exact dvd_mul_of_dvd_left dv _
  exact (Nat.div_mul_cancel gb).symm.trans
    ((congrArg (· * g) eq).trans (Nat.div_mul_cancel gd))

end Bariz.Turkey.MO2021.P5
