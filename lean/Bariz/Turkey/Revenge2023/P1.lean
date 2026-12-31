module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2023, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3027077p27225698)

## Restatement

Find all real numbers $c$ for which there is a function $f:\mathbb R\to\mathbb R$
satisfying
$$
(f(x)+1)(f(y)+1)=f(x+y)+f(xy+c)
$$
for all real $x,y$.

Proposed by Kaan Bilge

## Solution

**Answer.** $c=1$ and $c=-1$, with $f(x)=x$ and $f(x)=x^2$, respectively.

Write $P(x,y)$ for the equation. By $P(x,0)$, either $f(0)=0$ or $f$ is
constant. The latter would give $f(0)^2+1=0$. Thus $f(0)=0$, $f(c)=1$
and $c\ne0$.

If $t$ is a period of $f$, then $P(x,t)$ gives $f(tx+c)=1$ for every $x$.
Hence $t=0$.

Comparing $P(1,-1)$ with $P(c,-1)$ gives $f(1)=1$ or $f(-1)=-1$.

**Case 1.** Let $f(1)=1$. Comparing $P(x,1)$ with $P(x,c)$ gives
$f(x+1)=f(c(x+1))$, so $f(cx)=f(x)$. Now $P(cx,c)$ and $P(x,1)$ give
$$
f(cx+1)=f(c^2x+c)=f(x+c)=f(cx+c^2).
$$
Thus $c^2-1$ is a period and $c=\pm1$.

**Case 2.** Let $f(-1)=-1$. By $P(x+1,-1)$, $f(c-1-x)=-f(x)$.
If $f(1)=-1$, then $P(x-1,1)$ gives $f(x+c-1)=-f(x)$.
Thus $2(c-1)$ is a period, giving $c=1$.

Otherwise, adding $P(x,1)$ and $P(-x-2,1)$ gives
$(f(x)+f(-x-2)+2)(f(1)+1)=0$. Hence
$$
f(x+c+1)=-f(-x-2)=f(x)+2.
$$
Subtracting $P(0,1)$ from $P(c+1,1)$ now gives $2(f(1)+1)=4$, reducing
to Case 1. $\square$
-/

namespace Bariz.Turkey.Revenge2023.P1

@[expose] public def Satisfies (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, (f x + 1) * (f y + 1) = f (x + y) + f (x * y + c)

variable {c : ℝ} {f : ℝ → ℝ} (h : Satisfies c f)
include h

lemma initial : f 0 = 0 ∧ f c = 1 := by
  have g (x) := h x 0
  simp only [add_zero, mul_zero, zero_add] at g
  have first : f 0 = 0 := by
    by_contra ne
    have same : f c = f 0 := by
      apply mul_right_cancel₀ ne
      linarith [g c, g 0]
    nlinarith [g 0, sq_nonneg (f 0)]
  exact ⟨first, by simpa [first] using (g 0).symm⟩

lemma aperiodic (t : ℝ) (period : ∀ x, f (x + t) = f x) : t = 0 := by
  by_contra ne
  have e := h (-c / t) t
  have zero := (initial h).1
  have ft := period 0
  rw [zero_add, zero] at ft
  rw [ft, period, div_mul_cancel₀ _ ne, neg_add_cancel, zero] at e
  linarith

lemma first_case (one : f 1 = 1) : c = 1 ∨ c = -1 := by
  obtain ⟨zero, fc⟩ := initial h
  have nc : c ≠ 0 := by rintro rfl; linarith
  have scale (x : ℝ) : f (c * x) = f x := by
    have l := h (x - 1) 1
    have r := h (x - 1) c
    rw [one, sub_add_cancel, mul_one] at l
    rw [fc, show (x - 1) * c + c = c * x by ring] at r
    linarith
  have step (x : ℝ) : f (c * x + c ^ 2) = f (c * x + 1) := by
    have l := h (c * x) c
    have r := h x 1
    rw [fc, scale, ← mul_add_one, scale,
      show c * x * c + c = c * (c * x + 1) by ring, scale] at l
    rw [one, mul_one] at r
    rw [show c * x + c ^ 2 = c * (x + c) by ring, scale]
    linarith
  have sq : c ^ 2 - 1 = 0 := by
    apply aperiodic h
    intro x
    have e := step ((x - 1) / c)
    rw [mul_div_cancel₀ _ nc, sub_add_cancel] at e
    rwa [show x + (c ^ 2 - 1) = x - 1 + c ^ 2 by ring]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith : c ^ 2 = (1 : ℝ) ^ 2)

lemma second_case (neg : f (-1) = -1) : c = 1 ∨ c = -1 := by
  have anti (x : ℝ) : f (c - 1 - x) = -f x := by
    have e := h (x + 1) (-1)
    rw [neg, show x + 1 + -1 = x by ring, show (x + 1) * -1 + c = c - 1 - x by ring] at e
    linarith
  by_cases ne : f 1 + 1 = 0
  · have step (x : ℝ) : f (x + (c - 1)) = -f x := by
      have e := h (x - 1) 1
      rw [ne, sub_add_cancel, mul_one, show x - 1 + c = x + (c - 1) by ring] at e
      linarith
    have e : (c - 1) + (c - 1) = 0 := by
      apply aperiodic h
      intro x
      rw [← add_assoc, step, step, neg_neg]
    exact Or.inl (by linarith)
  have shift (x : ℝ) : f (x + (c + 1)) = f x + 2 := by
    have l := h x 1
    have r := h (-x - 2) 1
    rw [mul_one] at l r
    rw [show -x - 2 + 1 = c - 1 - (x + c) by ring, anti,
        show -x - 2 + c = c - 1 - (x + 1) by ring, anti] at r
    have diff : f x + f (-x - 2) + 2 = 0 := by
      apply mul_right_cancel₀ ne
      linarith
    rw [show x + (c + 1) = c - 1 - (-x - 2) by ring, anti]
    linarith
  apply first_case h
  have e := h (0 + (c + 1)) 1
  rw [shift, add_right_comm (0 : ℝ) (c + 1) 1, shift, mul_one,
    add_right_comm (0 : ℝ) (c + 1) c, shift] at e
  have z := h 0 1
  rw [mul_one] at z
  linarith

omit h in
public theorem solution (c : ℝ) : (∃ f, Satisfies c f) ↔ c = 1 ∨ c = -1 := by
  constructor
  · rintro ⟨g, hg⟩
    have e := hg 1 (-1)
    have r := hg c (-1)
    rw [one_mul, add_neg_cancel, add_comm (-1)] at e
    rw [(initial hg).2, mul_neg_one, neg_add_cancel] at r
    have split : (g 1 - 1) * (g (-1) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp split with a | b
    · exact first_case hg (by linarith)
    · exact second_case hg (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨fun x => x, fun x y => by ring⟩
    · exact ⟨fun x => x ^ 2, fun x y => by ring⟩

end Bariz.Turkey.Revenge2023.P1
