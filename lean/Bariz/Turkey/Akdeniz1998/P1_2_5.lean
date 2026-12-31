module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1998, High Schools 1 and 2, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191704p5815437)

## Restatement

Find all real quadruples $(a,b,c,d)$ satisfying
$$
a+b=c^2,\qquad b+c=d^2,\qquad c+d=a^2,\qquad d+a=b^2.
$$

## Solution

**Answer.** $(0,0,0,0)$ and $(2,2,2,2)$.

Adding the equations gives
$$
(a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2=4.
$$
Hence $(a+c-2)^2\le2((a-1)^2+(c-1)^2)\le8<9$, so $1+a+c>0$.
Similarly $1+b+d>0$.

Subtracting opposite equations gives
$$
(a-c)(1+a+c)=-(b-d),\qquad (b-d)(1+b+d)=a-c.
$$
Multiplying by $a-c$ and $b-d$, respectively, and adding yields
$$
(a-c)^2(1+a+c)+(b-d)^2(1+b+d)=0.
$$
Thus $a=c$ and $b=d$. Now $a^2=a+b=b^2$. If $a=-b$, then $a=b=0$.
Otherwise $a=b$ and $a^2=2a$. Both listed quadruples work. $\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P1_2_5

private lemma positive {a c : ℝ} (le : (a - 1) ^ 2 + (c - 1) ^ 2 ≤ 4) :
    0 < 1 + a + c := by
  have bound : (a + c - 2) ^ 2 ≤ 8 := by linarith [sq_nonneg (a - c)]
  by_contra! h
  nlinarith

public theorem solution (a b c d : ℝ) :
    (a + b = c ^ 2 ∧ b + c = d ^ 2 ∧ c + d = a ^ 2 ∧ d + a = b ^ 2) ↔
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have ac : 0 < 1 + a + c := positive (by linarith [sq_nonneg (b - 1), sq_nonneg (d - 1)])
    have bd : 0 < 1 + b + d := positive (by linarith [sq_nonneg (a - 1), sq_nonneg (c - 1)])
    have u : (a - c) * (1 + a + c) = -(b - d) := by linarith
    have v : (b - d) * (1 + b + d) = a - c := by linarith
    have eq : (a - c) ^ 2 * (1 + a + c) + (b - d) ^ 2 * (1 + b + d) = 0 := by
      linear_combination (a - c) * u + (b - d) * v
    have same : a = c := by
      by_contra ne
      have := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) ac
      linarith [mul_nonneg (sq_nonneg (b - d)) bd.le]
    subst c
    have same' : b = d := by linarith
    subst d
    have ab : a = b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a ^ 2 = b ^ 2 by linarith) with e | e
      · exact e
      · nlinarith [sq_nonneg (a - b)]
    subst b
    have zero : a * (a - 2) = 0 := by linarith
    rcases mul_eq_zero.mp zero with e | e
    · exact Or.inl ⟨e, e, e, e⟩
    · exact Or.inr (by simp [sub_eq_zero.mp e])
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

end Bariz.Turkey.Akdeniz1998.P1_2_5
