module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Set.Card

/-!
# Turkey JBMO Team Selection Test 2014, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594597p3526777)

## Restatement

Find all real numbers $a$ for which the equation
$$
x(x+1)^3=(2x+a+1)(x+a)
$$
has four distinct real roots.

## Solution

**Answer.** $0<a<5/4$, with $a\ne1/4$ and $a\ne1$.

The equation factors as
$$
(x^2-a)(x^2+3x+1+a)=0.
$$
The first quadratic has two distinct real roots precisely when $a>0$.
The second has two distinct real roots precisely when $5-4a>0$.

It remains to exclude common roots. Substituting $a=x^2$ in the second
factor gives $(x+1)(2x+1)=0$. Thus a common root occurs precisely when
$a=1$ or $a=1/4$. $\square$
-/

namespace Bariz.Turkey.JTST2014.P5

private def roots (b c : ℝ) := {x : ℝ | (x + b) ^ 2 = c}

private lemma quadratic (b c : ℝ) :
    (roots b c).Finite ∧ (roots b c).ncard ≤ 2 ∧ ((roots b c).ncard = 2 ↔ 0 < c) := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · have e : roots b c = ∅ := by
      ext x
      simp only [roots, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      linarith [sq_nonneg (x + b)]
    simp [e, h.not_gt]
  · have e : roots b 0 = {-b} := by
      ext x
      simp [roots, eq_neg_iff_add_eq_zero]
    simp [e]
  · have e : roots b c = {Real.sqrt c - b, -Real.sqrt c - b} := by
      ext x
      simp only [roots, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← Real.sq_sqrt h.le, Real.sqrt_sq (by positivity), sq_eq_sq_iff_eq_or_eq_neg]
      simp only [eq_sub_iff_add_eq]
    have ne : Real.sqrt c - b ≠ -Real.sqrt c - b := by
      linarith [Real.sqrt_pos.mpr h]
    simp [e, Set.ncard_pair ne, h]

private lemma separate (a : ℝ) :
    Disjoint (roots 0 a) (roots (3 / 2) (5 / 4 - a)) ↔ a ≠ 1 / 4 ∧ a ≠ 1 := by
  simp only [roots, Set.disjoint_left, Set.mem_ofPred_eq, add_zero]
  constructor
  · intro h
    exact ⟨fun e => @h (-1 / 2) (by linarith) (by linarith),
      fun e => @h (-1) (by linarith) (by linarith)⟩
  rintro ⟨p, q⟩ x hx hy
  have both : (x + 1) * (2 * x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp both with h | h
  · apply q
    rw [show x = -1 by linarith] at hx
    linarith
  · apply p
    rw [show x = -1 / 2 by linarith] at hx
    linarith

public theorem solution (a : ℝ) :
    {x : ℝ | x * (x + 1) ^ 3 = (2 * x + a + 1) * (x + a)}.ncard = 4 ↔
    0 < a ∧ a < 5 / 4 ∧ a ≠ 1 / 4 ∧ a ≠ 1 := by
  have factor : {x : ℝ | x * (x + 1) ^ 3 = (2 * x + a + 1) * (x + a)} =
      roots 0 a ∪ roots (3 / 2) (5 / 4 - a) := by
    ext x
    simp only [roots, Set.mem_union, Set.mem_ofPred_eq, add_zero]
    rw [← sub_eq_zero, show x * (x + 1) ^ 3 - (2 * x + a + 1) * (x + a) =
      (x ^ 2 - a) * ((x + 3 / 2) ^ 2 - (5 / 4 - a)) by ring, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
  obtain ⟨f, hf, ef⟩ := quadratic 0 a
  obtain ⟨g, hg, eg⟩ := quadratic (3 / 2) (5 / 4 - a)
  rw [factor, ← separate, ← sub_pos (b := a) (a := 5 / 4), ← ef, ← eg]
  constructor
  · intro h
    have u := Set.ncard_union_add_ncard_inter _ _ f g
    refine ⟨by omega, by omega, Set.disjoint_left.mpr ?_⟩
    intro x hx hy
    have := (Set.ncard_pos (f.inter_of_left (t := roots (3 / 2) (5 / 4 - a)))).mpr ⟨x, hx, hy⟩
    omega
  · rintro ⟨e, j, d⟩
    rw [Set.ncard_union_eq d f g, e, j]

end Bariz.Turkey.JTST2014.P5
