module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Turkey Mathematical Olympiad 2006, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h127272p722413)

## Restatement

Find all positive integers $n$ for which every coefficient of
$$P_n(x)=(x^2+x+1)^n-(x^2+1)^n-(x+1)^n-(x^2+x)^n+x^{2n}+x^n+1$$
is divisible by $7$.

## Solution

The answers are $7^k$ and $7^k+7^\ell$ for $k,\ell\ge 0$. We work in
$\mathbb F_7[x]$. Put
$$Q_n=(x^2+x+1)^n-(x^2+1)^n-(x^2+x)^n+x^{2n}.$$
Since $(a+b)^7=a^7+b^7$, we have $P_{7n}=P_n^7$ and $Q_{7n}=Q_n^7$.
For $n>1$ the coefficient of $x$ in $Q_n$ is $n$. Thus $Q_n=0$ forces
$7\mid n$ unless $n=1$, and by repeatedly dividing by $7$ we see that
$Q_n=0$ precisely for powers of $7$.

Similarly we may suppose $7\nmid n$ when studying $P_n$. For $n\ge 3$
the coefficient of $x^3$ in $P_n$ is $n(n-1)$, as only terms using all
three of $1,x,x^2$ survive. Therefore $n=7m+1$. Taking two formal
derivatives, all the seventh powers behave as constants and
$$0=P_{7m+1}''=2Q_{7m}.$$
Hence $7m$ is a power of $7$. This proves necessity, since $1,2$ are
also on our list.

Conversely, in the expansion of $(a+b+c)^n$ for either form of $n$,
each term involves at most two of $a,b,c$. Indeed, the expression is a
sum $a^{7^k}+b^{7^k}+c^{7^k}$ or a product of two such sums. Taking
$a=x^2,b=x,c=1$ gives $P_n=0$ by cancellation. $\square$
-/

namespace Bariz.Turkey.MO2006.P3

open Polynomial

private abbrev R := Polynomial (ZMod 7)

/-- The polynomial reduced coefficient by coefficient modulo seven. -/
public noncomputable def P (n : ℕ) : Polynomial (ZMod 7) :=
  (X ^ 2 + X + 1) ^ n - (X ^ 2 + 1) ^ n - (X + 1) ^ n -
    (X ^ 2 + X) ^ n + (X ^ 2) ^ n + X ^ n + 1

private noncomputable def Q (n : ℕ) : R :=
  (X ^ 2 + X + 1) ^ n - (X ^ 2 + 1) ^ n - (X ^ 2 + X) ^ n + (X ^ 2) ^ n

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma stripP (n : ℕ) : P (n * 7) = P n ^ 7 := by
  simp only [P, pow_mul, add_pow_char, sub_pow_char, one_pow]

private lemma stripQ (n : ℕ) : Q (n * 7) = Q n ^ 7 := by
  simp only [Q, pow_mul, add_pow_char, sub_pow_char]

private lemma first (m : ℕ) :
    eval 0 (derivative (Q (m + 2))) = (↑(m + 2) : ZMod 7) := by
  simp [Q, derivative_pow, eval_pow]

private lemma third (m : ℕ) :
    eval 0 (derivative (derivative (derivative (P (m + 3))))) =
      (6 : ZMod 7) * ↑(m + 3) * ↑(m + 2) := by
  simp [P, derivative_pow, derivative_mul, eval_pow]
  ring

private lemma second_aux (f : R) (m : ℕ) :
    derivative (derivative (f ^ (m * 7 + 1))) = f ^ (m * 7) * derivative (derivative f) := by
  have d : derivative (f ^ (m * 7)) = 0 := by
    rw [pow_mul, derivative_pow, ZMod.natCast_self, C_0, zero_mul, zero_mul]
  rw [pow_succ, derivative_mul, d, zero_mul, zero_add, derivative_mul, d, zero_mul, zero_add]

private lemma second (m : ℕ) :
    derivative (derivative (P (m * 7 + 1))) = 2 * Q (m * 7) := by
  simp only [P, Q, map_add, map_sub, second_aux, derivative_one, map_zero]
  simp [derivative_pow, map_ofNat]
  ring

private lemma q_power (n : ℕ) (h : 0 < n) (hq : Q n = 0) : ∃ k : ℕ, n = 7 ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact ⟨0, rfl⟩
    | m + 2 =>
      have e := first m
      rw [hq, map_zero, eval_zero] at e
      obtain ⟨k, ek⟩ := (ZMod.natCast_eq_zero_iff _ 7).mp e.symm
      rw [mul_comm] at ek
      rw [ek, stripQ] at hq
      obtain ⟨j, rfl⟩ := ih k (by omega) (by omega) (eq_zero_of_pow_eq_zero hq)
      exact ⟨j + 1, by rw [pow_succ, ek]⟩

private lemma p_power (n : ℕ) (h : 0 < n) (hp : P n = 0) :
    (∃ k : ℕ, n = 7 ^ k) ∨ (∃ k l : ℕ, n = 7 ^ k + 7 ^ l) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact .inl ⟨0, rfl⟩
    | 2 => exact .inr ⟨0, 0, rfl⟩
    | m + 3 =>
      have e := third m
      rw [hp, map_zero, map_zero, map_zero, eval_zero] at e
      rcases mul_eq_zero.mp e.symm with hz | hz
      · have h₀ := (mul_eq_zero.mp hz).resolve_left (by decide : (6 : ZMod 7) ≠ 0)
        obtain ⟨k, ek⟩ := (ZMod.natCast_eq_zero_iff _ 7).mp h₀
        rw [mul_comm] at ek
        rw [ek, stripP] at hp
        rcases ih k (by omega) (by omega) (eq_zero_of_pow_eq_zero hp) with
          ⟨j, rfl⟩ | ⟨i, j, rfl⟩
        · exact .inl ⟨j + 1, by rw [pow_succ, ek]⟩
        · exact .inr ⟨i + 1, j + 1, by rw [pow_succ, pow_succ, ek, add_mul]⟩
      · obtain ⟨k, ek⟩ := (ZMod.natCast_eq_zero_iff _ 7).mp hz
        rw [mul_comm] at ek
        have hs := second k
        rw [← ek, hp, map_zero, map_zero] at hs
        have two : (2 : R) ≠ 0 := by
          intro he
          have := congrArg (eval 0) he
          exact (by decide : (2 : ZMod 7) ≠ 0) (by simpa using this)
        have hq := (mul_eq_zero.mp hs.symm).resolve_left two
        obtain ⟨j, hj⟩ := q_power _ (by omega) hq
        exact .inr ⟨j, 0, by rw [← hj]; rfl⟩

public theorem solution (n : ℕ) (h : 0 < n) :
    P n = 0 ↔ (∃ k : ℕ, n = 7 ^ k) ∨ (∃ k l : ℕ, n = 7 ^ k + 7 ^ l) := by
  refine ⟨p_power n h, ?_⟩
  rintro (⟨k, rfl⟩ | ⟨k, l, rfl⟩)
  · simp only [P, add_pow_char_pow, one_pow]
    ring
  · simp only [P, pow_add, add_pow_char_pow, one_pow]
    ring

end Bariz.Turkey.MO2006.P3
