module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2016, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225645p6159636)

## Restatement

A sequence of real numbers $a_0,a_1,\ldots$ satisfies
$$
\sum_{n=0}^m(-1)^n\binom mn a_n=0
$$
for all sufficiently large positive integers $m$. Prove that there is a
polynomial $P$ with real coefficients such that $P(n)=a_n$ for all $n\ge0$.

## Solution

Put $b_m=\sum_{j=0}^m(-1)^{m-j}\binom mj a_j$. By hypothesis $b_m=0$ for
all $m\ge N$ for some positive integer $N$. We claim that
$$
a_n=\sum_{m=0}^n\binom nm b_m.
$$
Indeed, on the right the coefficient of $a_j$ is
$$
\sum_{m=j}^n(-1)^{m-j}\binom nm\binom mj
=\binom nj\sum_{i=0}^{n-j}(-1)^i\binom{n-j}i,
$$
which is $1$ for $j=n$ and $0$ otherwise.

Hence we may take
$$
P(x)=\sum_{m=0}^{N-1} b_m\frac{x(x-1)\cdots(x-m+1)}{m!},
$$
where the empty product is $1$. For $m>n$ the numerator vanishes at $x=n$,
so the same formula also works for $n<N$. $\square$

## Formalization

The coefficients $b_m$ are the forward differences of order $m$ at $0$.
We use the Gregory–Newton formula for the inversion above.
-/

namespace Bariz.Turkey.TST2016.P4

open Finset Polynomial

private noncomputable def coeffAtZero (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  (fwdDiff 1)^[m] a 0

private lemma coeff_formula (a : ℕ → ℝ) (m : ℕ) :
    coeffAtZero a m = (-1 : ℝ) ^ m *
      ∑ n ∈ range (m + 1), (-1 : ℝ) ^ n * m.choose n * a n := by
  rw [coeffAtZero, fwdDiff_iter_eq_sum_shift, mul_sum]
  apply sum_congr rfl
  intro n hn
  have le := Nat.le_of_lt_succ (mem_range.mp hn)
  have factor : (-1 : ℝ) ^ (m - n) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ n := by
    rw [← pow_add, show m + n = m - n + 2 * n by omega, pow_add, pow_mul]
    norm_num
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, smul_eq_mul, mul_one, zero_add, factor]
  ring

private noncomputable def binom (m : ℕ) : ℝ[X] :=
  C ((m.factorial : ℝ)⁻¹) * descPochhammer ℝ m

private lemma binom_eval (m n : ℕ) : (binom m).eval (n : ℝ) = (n.choose m : ℝ) := by
  rw [binom, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos m).ne') _

public theorem solution (a : ℕ → ℝ)
    (h : ∃ N : ℕ, ∀ m ≥ N, ∑ n ∈ range (m + 1), (-1 : ℝ) ^ n * m.choose n * a n = 0) :
    ∃ P : ℝ[X], ∀ n : ℕ, P.eval (n : ℝ) = a n := by
  obtain ⟨N, hN⟩ := h
  refine ⟨∑ m ∈ range N, binom m * C (coeffAtZero a m), ?_⟩
  intro n
  have newton : a n = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * coeffAtZero a m := by
    simpa only [smul_eq_mul, nsmul_eq_mul, mul_one, zero_add, coeffAtZero] using
      shift_eq_sum_fwdDiff_iter 1 a n 0
  rw [eval_finsetSum, newton]
  simp_rw [eval_mul, eval_C, binom_eval]
  apply sum_congr_of_eq_on_inter
  · intro m _ hm
    rw [mem_range, not_lt] at hm
    simp [Nat.choose_eq_zero_of_lt (show n < m by omega)]
  · intro m _ hm
    rw [mem_range, not_lt] at hm
    rw [coeff_formula, hN m hm, mul_zero, mul_zero]
  · exact fun _ _ _ => rfl

end Bariz.Turkey.TST2016.P4
