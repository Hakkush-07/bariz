module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# Turkey EGMO Team Selection Test 2014, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1284931p6771292)

## Restatement

For an integer $n$ with $|n|>1$, let $d(n)$ be the largest prime divisor
of $|n|$. Find all polynomials $P$ with integer coefficients for which
$$
P(n+d(n))=n+d(P(n))
$$
for every integer $n$ satisfying $|n|>1$ and $|P(n)|>1$.

## Solution

**Answer.** $P(x)=x$ and the three constant polynomials $0,1,-1$.

The three constants work because there is no $n$ to check. Any other
constant fails for sufficiently large $n$.

Write $P(x)=xQ(x)+b$, where $Q$ is nonzero. If $Q$ is eventually negative,
then for every sufficiently large prime $p$ we have $P(p)<-1$ and
$P(2p)<0$, contradicting $P(2p)=p+d(P(p))$.

If $Q$ is eventually positive and is not identically $1$, then
$Q(2p)\ge Q(p)\ge2$ for large primes $p$, since a nonconstant polynomial
with positive leading coefficient eventually increases to infinity.
Hence $P(2p)-P(p)\ge pQ(p)>p$. Yet $P(p)>1$, so
$$
P(2p)=p+d(P(p))\le p+P(p).
$$
Thus $P(x)=x+b$. Substitute $n=-p$ for a prime $p>3|b|+2$ to obtain
$d(b-p)=p+b$. This divides $p-b$ and is greater than half of it, so
$p+b=p-b$. Hence $b=0$, and the identity clearly works. $\square$
-/

namespace Bariz.Turkey.GTST2014.P3

open Polynomial

/-- The largest prime factor of the absolute value, with value zero for the empty set. -/
@[expose] public def d (n : ℤ) : ℕ := n.natAbs.primeFactors.sup id

private lemma divisor {n : ℤ} (hn : 1 < n.natAbs) : d n ∣ n.natAbs := by
  have mem : d n ∈ n.natAbs.primeFactors := by
    simpa [d] using Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn)
  exact (Nat.mem_primeFactors.mp mem).2.1

private lemma on_prime {p : ℕ} (hp : p.Prime) : d p = p ∧ d (-(p : ℤ)) = p := by
  simp [d, hp.primeFactors]

/-- Peeling off the constant term gives the needed growth without limits. -/
private lemma growth (P : ℤ[X]) :
    P = 0 ∨ P = 1 ∨ ∃ N : ℤ, ∀ x y : ℤ, N ≤ x → x < y →
      (2 ≤ P.eval x ∧ P.eval x ≤ P.eval y) ∨
      (P.eval x ≤ -1 ∧ P.eval y ≤ P.eval x) := by
  by_cases deg : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero deg]
    by_cases zero : P.coeff 0 = 0
    · simp [zero]
    by_cases one : P.coeff 0 = 1
    · simp [one]
    refine .inr (.inr ⟨0, fun x y _ _ => ?_⟩)
    rw [eval_C, eval_C]
    omega
  right
  right
  have split (x : ℤ) : P.eval x = P.divX.eval x * x + P.coeff 0 := by
    conv => lhs; rw [← P.divX_mul_X_add]
    rw [eval_add, eval_mul, eval_X, eval_C]
  rcases growth P.divX with zero | one | ⟨N, ih⟩
  · have h := P.divX_mul_X_add
    rw [zero, zero_mul, zero_add] at h
    exact (deg (by rw [← h, natDegree_C])).elim
  · refine ⟨2 - P.coeff 0, fun x y hx hy => .inl ?_⟩
    rw [split x, split y, one, eval_one, eval_one, one_mul, one_mul]
    omega
  · refine ⟨max N (P.coeff 0).natAbs + 2, fun x y hx hy => ?_⟩
    have hl := le_max_right N (P.coeff 0).natAbs
    have hx0 : 0 < x := by omega
    rw [split x, split y]
    rcases ih x y (by have := le_max_left N (P.coeff 0).natAbs; omega) hy with
      ⟨lo, up⟩ | ⟨lo, up⟩
    · left
      constructor
      · nlinarith [show 2 ≤ x + P.coeff 0 by omega]
      · nlinarith
    · right
      constructor
      · nlinarith [show P.coeff 0 ≤ x - 1 by omega]
      · nlinarith
termination_by P.natDegree
decreasing_by rw [natDegree_divX_eq_natDegree_tsub_one]; omega

@[expose] public def Satisfies (P : ℤ[X]) : Prop :=
  ∀ n : ℤ, 1 < n.natAbs → 1 < (P.eval n).natAbs →
    P.eval (n + d n) = n + d (P.eval n)

private lemma linear {P : ℤ[X]} (h : Satisfies P) : P.divX = 0 ∨ P.divX = 1 := by
  rcases growth P.divX with zero | one | ⟨N, ih⟩
  · exact .inl zero
  · exact .inr one
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N.natAbs + (P.coeff 0).natAbs + 2)
  have split (x : ℤ) : P.eval x = P.divX.eval x * x + P.coeff 0 := by
    conv => lhs; rw [← P.divX_mul_X_add]
    rw [eval_add, eval_mul, eval_X, eval_C]
  have step (hn : 1 < (P.eval (p : ℤ)).natAbs) :
      P.eval ((p : ℤ) + p) = (p : ℤ) + d (P.eval (p : ℤ)) := by
    have eq := h p (by omega) hn
    rwa [(on_prime prime).1] at eq
  have hp0 : 0 < (p : ℤ) := by omega
  rcases ih p (p + (p : ℤ)) (by omega) (by omega) with ⟨lo, up⟩ | ⟨lo, up⟩
  · have pos : 1 < P.eval (p : ℤ) := by
      rw [split]
      nlinarith [show 2 ≤ (p : ℤ) + P.coeff 0 by omega]
    have hn : 1 < (P.eval (p : ℤ)).natAbs := by omega
    have bound := Nat.le_of_dvd (by omega : 0 < (P.eval (p : ℤ)).natAbs) (divisor hn)
    have le : P.eval ((p : ℤ) + p) ≤ p + P.eval (p : ℤ) := by rw [step hn]; omega
    rw [split, split (p : ℤ)] at le
    exfalso
    nlinarith
  · have neg (x : ℤ) (hx : (p : ℤ) ≤ x) (hx' : P.divX.eval x ≤ -1) :
        P.eval x ≤ -2 := by
      rw [split]
      nlinarith [show P.coeff 0 + 2 ≤ (p : ℤ) by omega]
    have left := neg p le_rfl lo
    have right := neg (p + (p : ℤ)) (by omega) (up.trans lo)
    rw [step (by omega)] at right
    omega

private lemma shift {b : ℤ} (h : Satisfies (X + C b)) : b = 0 := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (3 * b.natAbs + 3)
  have he := h (-(p : ℤ)) (by omega) (by simp only [eval_add, eval_X, eval_C]; omega)
  rw [(on_prime prime).2] at he
  simp only [eval_add, eval_X, eval_C, neg_add_cancel, zero_add] at he
  obtain ⟨k, hk⟩ := divisor (show 1 < (-(p : ℤ) + b).natAbs by omega)
  rcases le_or_gt k 1 with le | gt
  · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> omega
  · have := Nat.mul_le_mul_left (d (-(p : ℤ) + b)) (show 2 ≤ k from gt)
    omega

public theorem solution (P : ℤ[X]) :
    Satisfies P ↔ P = X ∨ P = 0 ∨ P = 1 ∨ P = -1 := by
  constructor
  · intro h
    have split := P.divX_mul_X_add
    rcases linear h with zero | one
    · rw [zero, zero_mul, zero_add] at split
      have bound : (P.coeff 0).natAbs ≤ 1 := by
        by_contra! big
        have hc : Satisfies (C (P.coeff 0)) := by rwa [split]
        have eq := hc ((P.coeff 0).natAbs + (2 : ℤ)) (by omega) (by rwa [eval_C])
        rw [eval_C] at eq
        omega
      rw [← split]
      rcases show P.coeff 0 = 0 ∨ P.coeff 0 = 1 ∨ P.coeff 0 = -1 by omega with
        e | e | e <;> simp [e]
    · rw [one, one_mul] at split
      have hb := shift (show Satisfies (X + C (P.coeff 0)) by rwa [split])
      rw [hb, C_0, add_zero] at split
      exact .inl split.symm
  · rintro (rfl | rfl | rfl | rfl) n _ hn <;> simp at hn ⊢

end Bariz.Turkey.GTST2014.P3
