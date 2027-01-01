module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Periodic

/-!
# Turkey Team Selection Test 2002, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528433p3006273)

## Restatement

A point $(a,f(a))$ is a center of symmetry of the graph of a function
$f:\mathbb R\to\mathbb R$ if
$$
f(a-x)+f(a+x)=2f(a)
$$
for every real $x$. Prove that if the graph has at least two centers of
symmetry, then $f$ is the sum of a linear function and a periodic function.

## Solution

Let the abscissas of two distinct centers be $a,b$. Reflecting first
about one center and then about the other gives
$$
f(x+2(b-a))=2f(b)-f(2a-x)=f(x)+2(f(b)-f(a)).
$$
Put $k=(f(b)-f(a))/(b-a)$. The function $g(x)=f(x)-kx$ then has the
nonzero period $2(b-a)$, so $f(x)=kx+g(x)$ is the desired decomposition.
$\square$
-/

namespace Bariz.Turkey.TST2002.P4

@[expose] public def Center (f : ℝ → ℝ) (a : ℝ) :=
  ∀ x, f (a - x) + f (a + x) = 2 * f a

public theorem solution {f : ℝ → ℝ} {a b : ℝ}
    (ha : Center f a) (hb : Center f b) (hne : a ≠ b) :
    ∃ (k T : ℝ) (g : ℝ → ℝ), T ≠ 0 ∧ Function.Periodic g T ∧
      ∀ x, f x = k * x + g x := by
  let k := (f b - f a) / (b - a)
  have h : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨k, 2 * (b - a), fun x => f x - k * x, mul_ne_zero (by norm_num) h, ?_,
    fun x => by ring⟩
  intro x
  have h₁ := ha (x - a)
  have h₂ := hb (x + b - 2 * a)
  rw [show a - (x - a) = 2 * a - x by ring, add_sub_cancel] at h₁
  rw [show b - (x + b - 2 * a) = 2 * a - x by ring,
    show b + (x + b - 2 * a) = x + 2 * (b - a) by ring] at h₂
  have hk : k * (b - a) = f b - f a := div_mul_cancel₀ _ h
  linarith

end Bariz.Turkey.TST2002.P4
