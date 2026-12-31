module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2021, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2569113p22042772)

## Restatement

Let $c$ be a real number and let $f:\mathbb R\to\mathbb R$ be a
nonconstant function satisfying
$$
f(x-f(y))=f(x-y)+c(f(x)-f(y))
$$
for all real $x,y$.

(a) Find all possible values of $c$.

(b) Can $f$ be periodic?

## Solution

Write $P(x,y)$ for the given equation. By $P(x,x)$ we have
$f(x-f(x))=f(0)$. Thus $P(x,x-f(x))$ gives
$$
f(x-f(0))=f(f(x))+c(f(x)-f(0)).
$$
Comparing with $P(x,0)$, we get $f(f(x))=f(x)$. Thus $P(x,f(y))$
simplifies to
$c(f(x)-f(y))=0$ for all $x,y$. Since $f$ is nonconstant, $c=0$.

Conversely, take $f(x)=x-\lfloor x\rfloor$. This function is nonconstant
and has period $1$. Since $x-f(y)$ and $x-y$ differ by an integer, their
fractional parts coincide. Thus $c=0$ works and $f$ can be periodic. $\square$
-/

namespace Bariz.Turkey.TST2021.P8

@[expose] public def Valid (c : ℝ) (f : ℝ → ℝ) : Prop :=
  (∃ x y, f x ≠ f y) ∧ ∀ x y, f (x - f y) = f (x - y) + c * (f x - f y)

private lemma forced {c : ℝ} {f : ℝ → ℝ} (h : Valid c f) : c = 0 := by
  obtain ⟨⟨a, b, ne⟩, eq⟩ := h
  have idem (x : ℝ) : f (f x) = f x := by
    have diag : f (x - f x) = f 0 := by simpa using eq x x
    have e := eq x (x - f x)
    rw [diag, sub_sub_cancel, eq x 0, sub_zero] at e
    exact (add_right_cancel e).symm
  have e := eq a (f b)
  rw [idem] at e
  have zero : c * (f a - f b) = 0 := by linarith [eq a b]
  exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne)

private lemma example_fract : Valid 0 Int.fract := by
  constructor
  · refine ⟨0, 1 / 2, ?_⟩
    rw [Int.fract_zero, Int.fract_eq_self.mpr (by norm_num)]
    norm_num
  · intro x y
    rw [Int.fract_sub_fract, zero_mul, add_zero]

public theorem solution (c : ℝ) :
    ((∃ f, Valid c f) ↔ c = 0) ∧ (∃ f, Valid 0 f ∧ Function.Periodic f 1) := by
  refine ⟨⟨?_, ?_⟩, Int.fract, example_fract, Int.fract_add_one⟩
  · rintro ⟨f, hf⟩
    exact forced hf
  · rintro rfl
    exact ⟨_, example_fract⟩

end Bariz.Turkey.TST2021.P8
