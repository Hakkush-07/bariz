module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2015, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072726p4670811)

## Restatement

Find all functions $f:\mathbb R\to\mathbb R$ satisfying
$$
f(x^2)+4y^2 f(y)=(f(x-y)+y^2)(f(x+y)+f(y))
$$
for all real numbers $x,y$.

## Solution

**Answer.** $f(x)=0$ for all $x$, or $f(x)=x^2$ for all $x$.

Write $P(x,y)$ for the given equation. From $P(0,y)$ we have
$$
f(0)=2f(y)(f(-y)-y^2).
$$
Replacing $y$ by $-y$ and subtracting gives $y^2(f(y)-f(-y))=0$,
so $f$ is even. Hence $f(0)=2f(y)(f(y)-y^2)$. Subtracting $P(x,-y)$
from $P(x,y)$ now yields
$$
(f(y)-y^2)(f(x+y)-f(x-y))=0.
$$

If $f(y)=y^2$ for every nonzero $y$, the formula for $f(0)$ gives $f(0)=0$.
Otherwise choose $u\ne 0$ such that $f(u)\ne u^2$. Then $2u$ is a period
of $f$. Applying the formula for $f(0)$ at $x+2u$ and $x-2u$ and adding,
we get
$$
2f(0)=4f(x)(f(x)-x^2)-16u^2f(x)=2f(0)-16u^2f(x).
$$
Thus $f$ vanishes identically. Both functions satisfy the equation by
substitution. $\square$
-/

namespace Bariz.Turkey.TST2015.P7

public theorem solution (f : ℝ → ℝ) :
    (∀ x y, f (x ^ 2) + 4 * y ^ 2 * f y =
      (f (x - y) + y ^ 2) * (f (x + y) + f y)) ↔
    (∀ x, f x = 0) ∨ (∀ x, f x = x ^ 2) := by
  constructor
  · intro h
    have base (y : ℝ) : f 0 = 2 * f y * (f (-y) - y ^ 2) := by
      have e := h 0 y
      rw [zero_pow (by decide : 2 ≠ 0), zero_sub, zero_add] at e
      linarith
    have even (y : ℝ) : f (-y) = f y := by
      by_cases hy : y = 0
      · simp [hy]
      have e := base (-y)
      rw [neg_neg] at e
      apply mul_left_cancel₀ (pow_ne_zero 2 hy)
      linarith [base y]
    have formula (y : ℝ) : f 0 = 2 * f y * (f y - y ^ 2) := by
      simpa only [even] using base y
    by_cases sq : ∀ y, y ≠ 0 → f y = y ^ 2
    · right
      intro x
      obtain rfl | hx := eq_or_ne x 0
      · simpa [sq 1 one_ne_zero] using formula 1
      exact sq x hx
    left
    push Not at sq
    obtain ⟨u, hu, ne⟩ := sq
    have shift (x : ℝ) : f (x + u) = f (x - u) := by
      have eq := h x (-u)
      rw [even, sub_neg_eq_add, ← sub_eq_add_neg x] at eq
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linarith [h x u]
    intro x
    have l := formula (x + 2 * u)
    have r := formula (x - 2 * u)
    rw [show x + 2 * u = x + u + u by ring, shift, add_sub_cancel_right] at l
    rw [show x - 2 * u = x - u - u by ring, ← shift, sub_add_cancel] at r
    apply (mul_eq_zero.mp (show u ^ 2 * f x = 0 by linarith [formula x])).resolve_left
    exact pow_ne_zero _ hu
  · rintro (h | h) x y
    · simp [h]
    · simp only [h]
      ring

end Bariz.Turkey.TST2015.P7
