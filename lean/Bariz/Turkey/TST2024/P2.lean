module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2024, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279877p30201356)

## Restatement

Find all functions $f:\mathbb R\to\mathbb R$ such that for all real $x,y$,
$$
f(x+y)^3=(x+2y)f(x^2)+f(f(y))(x^2+3xy+y^2).
$$

## Solution

**Answer.** $f(x)=0$ and $f(x)=x$.

Put $g(x)=f(f(x))$. Taking $x=y=0$ gives $f(0)=0$. Setting each variable
in turn equal to zero, we obtain
$$
xf(x^2)=f(x)^3=x^2g(x).
$$
Thus $f(x^2)=xg(x)$, also for $x=0$.

Substitute this into the original equation and interchange $x$ and $y$.
The two left sides agree, so subtraction gives
$$
(x+y)(yg(x)-xg(y))=0.
$$
Taking $y=1$, we get $g(x)=xg(1)$ except possibly at $x=-1$. But
$-g(-1)=f(1)=g(1)$, so the same formula holds there as well.

It follows that $f(x)^3=x^3g(1)=x^3f(1)^3$, whence $f(x)=xf(1)$.
Finally $f(1)=g(1)=f(1)^2$, so $f(1)$ is either $0$ or $1$.
Both functions satisfy the equation. $\square$
-/

namespace Bariz.Turkey.TST2024.P2

@[expose] public def Satisfies (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + y) ^ 3 =
    (x + 2 * y) * f (x ^ 2) + f (f y) * (x ^ 2 + 3 * x * y + y ^ 2)

variable {f : ℝ → ℝ} (h : Satisfies f)
include h

lemma at_zero : f 0 = 0 := by
  have h₀ := h 0 0
  simpa using h₀

lemma cube (x : ℝ) : f x ^ 3 = x ^ 2 * f (f x) := by
  simpa [at_zero h, mul_comm] using h 0 x

lemma square (x : ℝ) : f (x ^ 2) = x * f (f x) := by
  by_cases hx : x = 0
  · simp [hx, at_zero h]
  apply mul_left_cancel₀ hx
  have e : f x ^ 3 = x * f (x ^ 2) := by simpa [at_zero h] using h x 0
  rw [← e, cube h x, sq, mul_assoc]

lemma symmetry (x y : ℝ) : (x + y) * (y * f (f x) - x * f (f y)) = 0 := by
  have e := h x y
  have e' := h y x
  rw [square h] at e
  rw [square h, add_comm y x] at e'
  linarith only [e, e']

lemma linear (x : ℝ) : f x = x * f 1 := by
  have hx : f (f x) = x * f (f 1) := by
    rcases mul_eq_zero.mp (symmetry h x 1) with e | e
    · have : x = -1 := by linarith
      subst x
      have e₁ := square h 1
      have e₂ := square h (-1)
      norm_num at e₁ e₂ ⊢
      linarith
    · simpa using sub_eq_zero.mp e
  apply (show Odd 3 from ⟨1, rfl⟩).pow_inj.mp
  rw [cube h x, hx, mul_pow, cube h 1]
  ring

omit h in
public theorem solution (f : ℝ → ℝ) : Satisfies f ↔ f = (fun _ => 0) ∨ f = id := by
  constructor
  · intro hf
    have e := square hf 1
    simp only [one_pow, one_mul, linear hf (f 1)] at e
    have : f 1 * (f 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h₁ | h₁
    · left
      funext x
      rw [linear hf x, h₁, mul_zero]
    · right
      funext x
      rw [linear hf x, sub_eq_zero.mp h₁, mul_one, id_eq]
  · rintro (rfl | rfl) x y <;> simp only [id_eq] <;> ring

end Bariz.Turkey.TST2024.P2
