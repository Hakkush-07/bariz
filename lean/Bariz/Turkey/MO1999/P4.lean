module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 1999, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h383464p2126812)

## Restatement

Find all sequences $a_1,\ldots,a_{2000}$ of real numbers with
$$
\sum_{i=1}^{2000} a_i=1999,\qquad \tfrac12<a_i<1\quad(1\le i\le2000),
$$
such that $a_{i+1}=a_i(2-a_i)$ for $1\le i<2000$.

## Solution

There are no such sequences. Set $b_i=1-a_i$. Then $0<b_i<1/2$ and
$b_{i+1}=b_i^2<b_i/2$. Thus the sum of the $b_i$ is less than the
geometric sum $2b_1<1$. But the required sum of the $a_i$ gives
$\sum b_i=1$, a contradiction. $\square$
-/

namespace Bariz.Turkey.MO1999.P4

open Finset

private lemma estimate (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i < n + 1, 1 / 2 < a i ∧ a i < 1)
    (h : ∀ i < n, a (i + 1) = a i * (2 - a i)) :
    ∑ i ∈ range (n + 1), (1 - a i) + (1 - a n) ≤ 2 * (1 - a 0) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have prev := ih (fun i hi => ha i (by omega)) (fun i hi => h i (by omega))
    have hn := ha n (by omega)
    rw [sum_range_succ]
    nlinarith only [prev, h n (by omega), mul_pos (sub_pos.mpr hn.1) (sub_pos.mpr hn.2)]

public theorem solution : ¬ ∃ a : ℕ → ℝ, ∑ i ∈ range 2000, a i = 1999 ∧
    (∀ i < 2000, 1 / 2 < a i ∧ a i < 1) ∧
    ∀ i < 1999, a (i + 1) = a i * (2 - a i) := by
  rintro ⟨a, hs, ha, h⟩
  have bound := estimate a 1999 ha h
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hs] at bound
  norm_num at bound
  linarith only [bound, (ha 0 (by decide)).1, (ha 1999 (by decide)).2]

end Bariz.Turkey.MO1999.P4
