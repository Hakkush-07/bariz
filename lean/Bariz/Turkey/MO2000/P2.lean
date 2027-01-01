module

public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2000, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434176p2452276)

## Restatement

For each positive integer $n$, put $P_n(X)=1+X+\cdots+X^{n-1}$.
Prove that for every positive integer $a$ there exist a positive integer $n$
and polynomials $R,Q$ with integer coefficients such that
$$
P_n(X)=(1+aX+X^2R(X))Q(X).
$$

## Solution

If $m\mid n$, writing $n=mk$ gives
$$
P_n(X)=P_m(X)P_k(X^m).
$$
Moreover $P_{m+1}-XP_m=1$, so $P_m$ and $P_{m+1}$ are relatively prime.
It follows that $P_mP_{m+1}$ divides $P_{m(m+1)}$.

Start with $P_1=1$, whose linear coefficient is zero. Given a divisor
$1+aX+X^2R$ of $P_m$, multiply it by $P_{m+1}$. The result divides
$P_{m(m+1)}$ and has constant coefficient $1$ and linear coefficient
$a+1$. Induction finishes the proof. $\square$
-/

namespace Bariz.Turkey.MO2000.P2

open Polynomial Finset

private noncomputable def P (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

private lemma multiple (m k : ℕ) : P m ∣ P (m * k) := by
  refine ⟨∑ i ∈ range k, (X ^ m) ^ i, ?_⟩
  have ne : (X : ℤ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  apply mul_right_cancel₀ ne
  unfold P
  rw [geom_sum_mul, mul_right_comm, geom_sum_mul, mul_geom_sum, pow_mul]

private lemma step (m : ℕ) : P m * P (m + 1) ∣ P (m * (m + 1)) := by
  have cop : IsCoprime (P m) (P (m + 1)) := by
    refine ⟨-X, 1, ?_⟩
    unfold P
    rw [geom_sum_succ]
    ring
  exact cop.mul_dvd (multiple _ _) (by rw [mul_comm m]; exact multiple _ _)

private lemma build (a : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ R : ℤ[X], (1 + C (a : ℤ) * X + X ^ 2 * R) ∣ P n := by
  induction a with
  | zero => exact ⟨1, by decide, 0, by simp⟩
  | succ a ih =>
    obtain ⟨m, hm, R, hd⟩ := ih
    let S := P (m - 1)
    have e : P (m + 1) = 1 + X + X ^ 2 * S := by
      have h : P m = X * S + 1 := by
        unfold S P
        rw [← geom_sum_succ, Nat.sub_add_cancel hm]
      unfold P at h ⊢
      rw [geom_sum_succ, h]
      ring
    refine ⟨m * (m + 1), Nat.mul_pos hm (Nat.succ_pos _),
      R * P (m + 1) + C (a : ℤ) * (1 + X * S) + S, ?_⟩
    have h := (mul_dvd_mul hd (dvd_refl (P (m + 1)))).trans (step m)
    rw [e] at h ⊢
    rw [Nat.cast_succ, map_add, map_one]
    convert h using 1
    ring

public theorem solution (a : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ R Q : ℤ[X],
      (∑ i ∈ range n, X ^ i) = (1 + C (a : ℤ) * X + X ^ 2 * R) * Q :=
  build a

end Bariz.Turkey.MO2000.P2
