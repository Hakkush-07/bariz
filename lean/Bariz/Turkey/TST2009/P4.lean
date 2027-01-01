module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Turkey Team Selection Test 2009, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h269249p1459065)

## Restatement

For which primes $p$ is there a polynomial $Q\in\mathbb Z[X]$ such that
$$
1+p+\prod_{i=1}^{2p-2}Q(x^i)=0
$$
has an integer solution $x$?

## Solution

**Answer.** $p=2$.

For odd $p$ the product is even. All its factors have the same parity,
since $x^i\equiv x\pmod2$ for every $i\ge1$. Thus they are all even, so
$2^{2p-2}$ divides $p+1$. This is impossible as
$2^{2p-2}>2p-2\ge p+1$.

For $p=2$, take $Q(X)=2X-5$ and $x=2$. Then $Q(2)Q(4)=-3$, as needed.
$\square$
-/

namespace Bariz.Turkey.TST2009.P4

open Polynomial Finset

private lemma same (x : ℤ) (Q : ℤ[X]) (i : ℕ) :
    (2 : ℤ) ∣ Q.eval (x ^ (i + 1)) - Q.eval x := by
  apply dvd_trans _ (sub_dvd_eval_sub _ _ _)
  induction i with
  | zero => simp
  | succ k ih =>
    have h : (2 : ℤ) ∣ x - 1 ∨ (2 : ℤ) ∣ x := by omega
    rw [pow_succ, show x ^ (k + 1) * x - x =
      (x ^ (k + 1) - x) * x + x * (x - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (h.elim
      (fun hd => dvd_mul_of_dvd_right hd _) (fun hd => dvd_mul_of_dvd_left hd _))

private lemma even_factor (x : ℤ) (Q : ℤ[X]) (m : ℕ)
    (h : (2 : ℤ) ∣ ∏ i ∈ range m, Q.eval (x ^ (i + 1))) : (2 : ℤ) ∣ Q.eval x := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [prod_range_succ] at h
    rcases Int.prime_two.dvd_or_dvd h with hd | hd
    · exact ih hd
    · have := same x Q m
      omega

public theorem solution {p : ℕ} (hp : p.Prime) :
    (∃ (Q : ℤ[X]) (x : ℤ), 1 + p + (∏ i ∈ range (2 * p - 2), Q.eval (x ^ (i + 1))) = 0)
      ↔ p = 2 := by
  constructor
  · rintro ⟨Q, x, eq⟩
    rcases hp.eq_two_or_odd with e | odd
    · exact e
    exfalso
    have h := even_factor x Q (2 * p - 2) (by omega)
    have hd := prod_dvd_prod_of_dvd (s := range (2 * p - 2)) (fun _ => (2 : ℤ))
      (fun i => Q.eval (x ^ (i + 1))) (fun i _ => by have := same x Q i; omega)
    rw [prod_const, card_range, show (∏ i ∈ range (2 * p - 2), Q.eval (x ^ (i + 1))) =
      -(1 + p) by omega, dvd_neg] at hd
    have lim := Int.le_of_dvd (show (0 : ℤ) < 1 + p by omega) hd
    have le : 2 ^ (2 * p - 2) ≤ 1 + p := by exact_mod_cast lim
    have := Nat.lt_two_pow_self (n := 2 * p - 2)
    have := hp.two_le
    omega
  · rintro rfl
    refine ⟨2 * X - 5, 2, ?_⟩
    norm_num [prod_range_succ]

end Bariz.Turkey.TST2009.P4
