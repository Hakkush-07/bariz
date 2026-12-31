module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2021, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2751575p24027734)

## Restatement

A polynomial of degree $d$ with real coefficients has at least $d$
coefficients equal to $1$ and all its roots are real, counted with
multiplicity. What is the largest possible value of $d$?

## Solution

**Answer.** $4$. Indeed,
$$
x^4+x^3-4x^2+x+1=(x-1)^2(x^2+3x+1)
$$
has four real roots counting multiplicity.

Write $P(x)=a_0+a_1x+\cdots+a_dx^d$ and put $D(P)=a_1^2-2a_0a_2$.
For a linear or constant polynomial $D(P)\ge0$. Also, by multiplying
out the first three coefficients, we get
$$
D(PQ)=P(0)^2D(Q)+Q(0)^2D(P).
$$
Thus $D(P)\ge0$ whenever $P$ factors into real linear factors.
In particular, $a_0,a_1,a_2$ cannot all be $1$.

The same argument applied to $x^dP(1/x)$ shows that the last three
coefficients cannot all be $1$ either. If $d\ge5$, the two triples
are disjoint, so at least two coefficients differ from $1$. This is
impossible. $\square$
-/

namespace Bariz.Turkey.MO2021.P2

open Polynomial Finset

private noncomputable def D (P : ℝ[X]) : ℝ :=
  P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2

private lemma product (P Q : ℝ[X]) :
    D (P * Q) = P.coeff 0 ^ 2 * D Q + Q.coeff 0 ^ 2 * D P := by
  have coeff (n : ℕ) : (P * Q).coeff n =
      ∑ i ∈ range (n + 1), P.coeff i * Q.coeff (n - i) := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => P.coeff i * Q.coeff j)]
  unfold D
  rw [coeff, coeff, coeff]
  norm_num [sum_range_succ]
  ring

private lemma nonneg {P : ℝ[X]} (h : P.Splits) : 0 ≤ D P := by
  induction h using Submonoid.closure_induction with
  | mem f hf =>
    obtain (⟨r, rfl⟩ | ⟨r, rfl⟩) := hf <;> norm_num [D, coeff_X, coeff_C]
  | one => norm_num [D, coeff_one]
  | mul f g _ _ hf hg =>
    rw [product]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hg) (mul_nonneg (sq_nonneg _) hf)

private lemma reverse_splits {P : ℝ[X]} (h : P.Splits) : P.reverse.Splits := by
  induction h using Submonoid.closure_induction with
  | mem f hf =>
    apply Splits.of_natDegree_le_one
    refine f.reverse_natDegree_le.trans ?_
    obtain (⟨r, rfl⟩ | ⟨r, rfl⟩) := hf <;> simp
  | one =>
    apply Splits.of_natDegree_le_one
    exact (1 : ℝ[X]).reverse_natDegree_le.trans (by simp)
  | mul f g _ _ hf hg => rw [reverse_mul_of_domain]; exact hf.mul hg

private lemma missing {P : ℝ[X]} (h : P.Splits) : ∃ i ≤ 2, P.coeff i ≠ 1 := by
  by_contra! all
  have d := nonneg h
  norm_num [D, all 0 (by decide), all 1 (by decide), all 2 le_rfl] at d

@[expose] public noncomputable def ones (P : ℝ[X]) : Finset ℕ :=
  (range (P.natDegree + 1)).filter fun i => P.coeff i = 1

private lemma upper (P : ℝ[X]) (realRoots : P.roots.card = P.natDegree)
    (count : P.natDegree ≤ (ones P).card) : P.natDegree ≤ 4 := by
  by_contra! big
  have split := splits_iff_card_roots.mpr realRoots
  obtain ⟨i, hi, ai⟩ := missing split
  obtain ⟨j, hj, aj⟩ := missing (reverse_splits split)
  rw [coeff_reverse, revAt_le (by omega)] at aj
  have two : 1 < ((range (P.natDegree + 1)).filter fun l => ¬P.coeff l = 1).card := by
    exact one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ai⟩,
      P.natDegree - j, mem_filter.mpr ⟨mem_range.mpr (by omega), aj⟩, by omega⟩
  have total := card_filter_add_card_filter_not (s := range (P.natDegree + 1))
    (fun l => P.coeff l = 1)
  rw [card_range] at total
  unfold ones at count
  omega

private noncomputable def quartic : ℝ[X] := X ^ 4 + X ^ 3 - C 4 * X ^ 2 + X + 1

private lemma example_splits : quartic.Splits := by
  let r := (3 + Real.sqrt 5) / 2
  let s := (3 - Real.sqrt 5) / 2
  have sum : r + s = 3 := by unfold r s; ring
  have prod : r * s = 1 := by
    unfold r s
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have factor : (X + C r) * (X + C s) = X ^ 2 + C 3 * X + 1 := by
    calc
      _ = X ^ 2 + C (r + s) * X + C (r * s) := by rw [map_add, map_mul]; ring
      _ = _ := by rw [sum, prod, map_one]
  have eq : quartic = (X - C 1) ^ 2 * ((X + C r) * (X + C s)) := by
    rw [factor]
    unfold quartic
    rw [map_one, map_ofNat, map_ofNat]
    ring
  rw [eq]
  exact ((Splits.X_sub_C _).pow _).mul ((Splits.X_add_C _).mul (Splits.X_add_C _))

private lemma degree_four : quartic.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [quartic, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one, show n ≠ 4 by omega,
      show n ≠ 3 by omega, show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
  · norm_num [quartic, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]

public theorem solution :
    IsGreatest {d : ℕ | ∃ P : ℝ[X], P.natDegree = d ∧ P.roots.card = d ∧
      d ≤ (ones P).card} 4 := by
  constructor
  · refine ⟨quartic, degree_four, example_splits.natDegree_eq_card_roots.symm.trans degree_four, ?_⟩
    have sub : ({0, 1, 3, 4} : Finset ℕ) ⊆ ones quartic := by
      intro i hi
      unfold ones
      rw [degree_four]
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        norm_num [quartic, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul]
    exact le_trans (by decide) (card_le_card sub)
  · rintro _ ⟨P, rfl, roots, count⟩
    exact upper P roots count

end Bariz.Turkey.MO2021.P2
