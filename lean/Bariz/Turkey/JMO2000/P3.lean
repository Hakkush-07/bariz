module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2000, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517023p2908481)

## Restatement

For which real numbers $a$ does there exist a function $f:\mathbb R\to\mathbb R$
such that
$$f(x)f(y)-af(xy)=x+y$$
for all real numbers $x,y$?

## Solution

Setting $x=0$ gives $f(0)(f(y)-a)=y$. Hence $f(0)\ne0$ and, taking $y=0$,
we get $f(0)=a$. In particular $a(f(1)-a)=1$. Taking $x=y=1$ gives
$f(1)(f(1)-a)=2$, so $f(1)=2a$ and $a^2=1$.
Conversely, for either $a=1$ or $a=-1$, the function $f(x)=a(1+x)$
satisfies the equation. $\square$
-/

namespace Bariz.Turkey.JMO2000.P3

public theorem solution (a : ℝ) :
    (∃ f : ℝ → ℝ, ∀ x y, f x * f y - a * f (x * y) = x + y) ↔
      a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨f, h⟩
    have hz (y : ℝ) : f 0 * (f y - a) = y := by
      simpa [mul_sub, mul_comm a] using h 0 y
    have h1 := hz 1
    have ha : f 0 = a := by
      rcases mul_eq_zero.mp (hz 0) with e | e
      · simp [e] at h1
      exact sub_eq_zero.mp e
    rw [ha] at h1
    have h2 : f 1 = 2 * a := by
      apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1)
      have e := h 1 1
      rw [mul_one] at e
      linarith only [e, h1]
    rw [h2] at h1
    have e : (a - 1) * (a + 1) = 0 := by linarith
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · rintro (rfl | rfl) <;> refine ⟨fun x => ?_, ?_⟩
    · exact 1 + x
    · intro x y; ring
    · exact -(1 + x)
    · intro x y; ring

end Bariz.Turkey.JMO2000.P3
