module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2025, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566392p34801690)

## Restatement

Find all triples of positive real numbers $(a,b,c)$ satisfying
$$
\begin{aligned}
a^2+\frac{b}{a} &= 8, \\
ab+c^2 &= 18, \\
3a+b+c &= 9\sqrt{3}.
\end{aligned}
$$

## Solution

**Answer.** $(a,b,c)=(\sqrt{3},5\sqrt{3},\sqrt{3})$.

The first two equations give $3(a^2+b/a)+ab+c^2=42$. To complete the
squares, subtract $2\sqrt{3}$ times the third equation and add $12$.
Using $ab=(b/a)a^2$ and $b=(b/a)a$, we get
$$
\begin{aligned}
\left(3+\frac{b}{a}\right)(a-\sqrt{3})^2+(c-\sqrt{3})^2
&=3\left(a^2+\frac{b}{a}\right)+ab+c^2+12-2\sqrt{3}(3a+b+c) \\
&=42+12-54=0.
\end{aligned}
$$
Since $3+b/a>0$, both squares vanish. Hence $a=c=\sqrt{3}$ and the last
equation gives $b=5\sqrt{3}$. Substitution verifies all three equations. $\square$
-/

namespace Bariz.Turkey.JTST2025.P3

@[expose] public def IsSolution (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b / a = 8 ∧
    a * b + c ^ 2 = 18 ∧
    3 * a + b + c = 9 * √3

lemma sqrt_three_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

/-- Completing the squares makes the equality case of Cauchy–Schwarz explicit. -/
lemma IsSolution.squares {a b c : ℝ} (h : IsSolution a b c) :
    (3 + b / a) * (a - √3) ^ 2 + (c - √3) ^ 2 = 0 := by
  obtain ⟨ha, _, _, h₁, h₂, h₃⟩ := h
  calc
    _ = 3 * (a ^ 2 + b / a) + (a * b + c ^ 2) + 12 - 2 * √3 * (3 * a + b + c) := by
      rw [sub_sq, sub_sq, sqrt_three_sq]
      field_simp
      ring
    _ = 0 := by
      rw [h₁, h₂, h₃]
      linarith only [sqrt_three_sq]

public theorem solution (a b c : ℝ) :
    IsSolution a b c ↔ a = √3 ∧ b = 5 * √3 ∧ c = √3 := by
  constructor
  · intro h
    have zero := h.squares
    obtain ⟨ha, hb, _, _, _, sum⟩ := h
    have weight : 0 < 3 + b / a := by positivity
    rw [add_eq_zero_iff_of_nonneg (mul_nonneg weight.le (sq_nonneg _)) (sq_nonneg _),
      mul_eq_zero_iff_left weight.ne', sq_eq_zero_iff, sq_eq_zero_iff,
      sub_eq_zero, sub_eq_zero] at zero
    obtain ⟨rfl, rfl⟩ := zero
    exact ⟨rfl, by linarith only [sum], rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have pos : 0 < √3 := by positivity
    refine ⟨pos, by positivity, pos, ?_, ?_, ?_⟩
    · rw [sqrt_three_sq, mul_div_cancel_right₀ _ pos.ne']
      norm_num
    · linarith only [sqrt_three_sq]
    · ring

end Bariz.Turkey.JTST2025.P3
