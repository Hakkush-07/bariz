module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

/-!
# Turkey Mathematical Olympiad 2012, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h508590p2857926)

## Restatement

Find all polynomials $P$ with integer coefficients satisfying
$$
P(n!)=|P(n)|!
$$
for every positive integer $n$.

## Solution

**Answer.** $P(x)=1$, $P(x)=2$ and $P(x)=x$.

Putting $n=2$ gives $P(2)=|P(2)|!$, hence $P(2)=1$ or $2$. Since
$6\equiv2\pmod4$, we also have
$$
|P(3)|!=P(6)\equiv P(2)\pmod4.
$$
In particular $4\nmid |P(3)|!$, so $|P(3)|\le3$. Thus $P(6)$ is one of
$1,2,6$.

All three proposed polynomials satisfy the equation. Choose the one
agreeing with $P$ at $6$. The equation shows that they also agree at
$6!$, $(6!)!$ and so on. This sequence is strictly increasing, so the
two polynomials agree at infinitely many points and must be identical.
$\square$
-/

namespace Bariz.Turkey.MO2012.P1

open Polynomial

@[expose] public def Works (P : ℤ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → P.eval (n.factorial : ℤ) = ((P.eval (n : ℤ)).natAbs.factorial : ℤ)

private lemma at_six {P : ℤ[X]} (h : Works P) :
    P.eval 6 = 1 ∨ P.eval 6 = 2 ∨ P.eval 6 = 6 := by
  have a : P.eval 2 = ((P.eval 2).natAbs.factorial : ℤ) := h 2 (by decide)
  have small : (P.eval 2).natAbs ≤ 2 := by
    by_contra! big
    have := Nat.lt_factorial_self big
    omega
  have b : P.eval 6 = ((P.eval 3).natAbs.factorial : ℤ) := h 3 (by decide)
  have e : 4 ∣ P.eval 6 - P.eval 2 := sub_dvd_eval_sub 6 2 P
  have d : (P.eval 3).natAbs ≤ 3 := by
    by_contra! big
    have := Nat.factorial_pos (P.eval 2).natAbs
    have le := Nat.factorial_le small
    have := Nat.dvd_factorial (by decide : 0 < 4) big
    change (P.eval 2).natAbs.factorial ≤ 2 at le
    omega
  rw [b]
  generalize (P.eval 3).natAbs = m at d ⊢
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private lemma unique {P Q : ℤ[X]} (hp : Works P) (hq : Works Q) (start : P.eval 6 = Q.eval 6) :
    P = Q := by
  have many (m : ℕ) : ∃ n : ℕ, 6 + m ≤ n ∧ P.eval (n : ℤ) = Q.eval (n : ℤ) := by
    induction m with
    | zero => exact ⟨6, le_rfl, start⟩
    | succ m ih =>
      obtain ⟨n, hn, he⟩ := ih
      have big := Nat.lt_factorial_self (show 3 ≤ n by omega)
      refine ⟨n.factorial, by omega, ?_⟩
      rw [hp n (by omega), hq n (by omega), he]
  apply eq_of_infinite_eval_eq
  apply Set.infinite_of_not_bddAbove
  rintro ⟨u, hu⟩
  obtain ⟨n, hn, he⟩ := many u.natAbs
  have le : (n : ℤ) ≤ u := hu (show (n : ℤ) ∈ {x | P.eval x = Q.eval x} from he)
  omega

public theorem solution (P : ℤ[X]) : Works P ↔ P = 1 ∨ P = 2 ∨ P = X := by
  have one : Works 1 := by intro n _; rw [eval_one, eval_one]; rfl
  have two : Works 2 := by intro n _; rw [eval_ofNat, eval_ofNat]; rfl
  have id : Works X := by intro n _; simp
  constructor
  · intro h
    rcases at_six h with a | a | a
    · exact .inl (unique h one (by rw [a, eval_one]))
    · exact .inr (.inl (unique h two (by rw [a, eval_ofNat])))
    · exact .inr (.inr (unique h id (by rw [a, eval_X])))
  · rintro (rfl | rfl | rfl) <;> assumption

end Bariz.Turkey.MO2012.P1
