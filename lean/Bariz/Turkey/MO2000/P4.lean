module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Turkey Mathematical Olympiad 2000, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434183p2452290)

## Restatement

Let $p$ be a prime. A polynomial $T$ has coefficients in
$\{0,1,\ldots,p-1\}$, degree at most $p-1$, and satisfies
$$
T(n)\equiv T(m)\pmod p\ \Longrightarrow\ n\equiv m\pmod p
$$
for all integers $m,n$. Find its largest possible degree.

## Solution

For $p=2$, the polynomial $T(X)=X$ attains the upper bound $1$.
For odd $p$ the answer is $p-2$. Indeed, $T(X)=X^{p-2}$ fixes zero
and permutes the nonzero residues by inversion.

For the upper bound, sum $T(x)$ over $\mathbb F_p$. As $T$ permutes the
field, the sum is $0+1+\cdots+(p-1)=0$ in the field. On the other hand,
$$
\sum_{x\in\mathbb F_p}x^i=
\begin{cases}
0 & 0\le i<p-1,\\
-1 & i=p-1.
\end{cases}
$$
For $i=0$ this is immediate. For $0<i<p-1$ multiply all residues by a
primitive root $g$ to see that the sum is unchanged by multiplication by
$g^i\ne1$. The last case follows from Fermat's little theorem.
Thus the sum of $T(x)$ equals the negative of its coefficient of $X^{p-1}$.
This coefficient must be zero, proving the bound. $\square$

## Formalization

We identify the permitted coefficients with elements of $\mathbb F_p$.
This preserves degree because only the coefficient $0$ reduces to zero.
-/

namespace Bariz.Turkey.MO2000.P4

open Polynomial Finset

private lemma power_sum {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have e (x : ZMod p) : x ^ (p - 1) = 1 - if x = 0 then 1 else 0 := by
    by_cases h : x = 0
    · simp [h, zero_pow (by omega : p - 1 ≠ 0)]
    · simp [h, ZMod.pow_card_sub_one_eq_one h]
  simp_rw [e]
  simp [sum_sub_distrib, ZMod.card]

private lemma upper {p : ℕ} [Fact p.Prime] (hp : 2 < p) (T : (ZMod p)[X])
    (h : T.natDegree ≤ p - 1) (inj : Function.Injective (fun x ↦ T.eval x)) :
    T.natDegree ≤ p - 2 := by
  have s : ∑ x : ZMod p, T.eval x = 0 := by
    let e := Equiv.ofBijective (fun x ↦ T.eval x) (Finite.injective_iff_bijective.mp inj)
    have z := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 1 (by rw [ZMod.card]; omega)
    exact (e.sum_comp id).trans (by simpa using z)
  simp_rw [eval_eq_sum_range' (show T.natDegree < p - 1 + 1 by omega)] at s
  rw [sum_comm, sum_range_succ] at s
  have low : ∑ i ∈ range (p - 1), ∑ x : ZMod p, T.coeff i * x ^ i = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have lt : i < Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; exact mem_range.mp hi
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ lt,
      mul_zero]
  rw [low, zero_add, ← mul_sum, power_sum hp, mul_neg_one, neg_eq_zero] at s
  by_contra! bad
  have d : T.natDegree = p - 1 := by omega
  have ne : T ≠ 0 := by intro z; rw [z, natDegree_zero] at d; omega
  exact leadingCoeff_ne_zero.mpr ne (by rw [leadingCoeff, d, s])

public theorem solution {p : ℕ} (hp : p.Prime) :
    IsGreatest {d : ℕ | d ≤ p - 1 ∧ ∃ T : (ZMod p)[X], T.natDegree = d ∧
      Function.Injective (fun x ↦ T.eval x)} (if p = 2 then 1 else p - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  split
  · next h =>
      subst p
      exact ⟨⟨le_rfl, X, natDegree_X, by simp [Function.Injective]⟩, fun _ hd ↦ hd.1⟩
  · next h =>
      have gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h)
      refine ⟨⟨by omega, X ^ (p - 2), natDegree_X_pow _, ?_⟩, ?_⟩
      · have e (x : ZMod p) : x ^ (p - 2) = x⁻¹ := by
          by_cases hx : x = 0
          · simp [hx, zero_pow (by omega : p - 2 ≠ 0)]
          · apply eq_inv_of_mul_eq_one_left
            rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]
        simpa [e] using (inv_injective : Function.Injective (Inv.inv : ZMod p → ZMod p))
      · rintro _ ⟨hd, T, rfl, inj⟩
        exact upper gt T hd inj

end Bariz.Turkey.MO2000.P4
