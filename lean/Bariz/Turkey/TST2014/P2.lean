module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2014, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580308p3426129)

## Restatement

Find all functions $f:\mathbb R\to\mathbb R$ such that
$$
f(f(y)+x^2+1)+2x=y+f(x+1)^2
$$
for all real $x,y$.

## Solution

**Answer.** $f(x)=x$.

Write $b=f(1)$. Taking $x=0$ gives $f(f(y)+1)=y+b^2$, so $f$ is
surjective. Subtracting this identity from the original equation and
writing $t=f(y)+1$, we get
$$
f(t+x^2)-f(t)=f(x+1)^2-b^2-2x.
$$
Thus for each $h\ge0$ the difference $f(t+h)-f(t)$ is independent of
$t$. Taking two consecutive steps of length $|x|$ about $1$ gives
$f(1+x)+f(1-x)=2b$.

On the other hand, comparing the original equation at $x$ and $-x$ gives
$f(1+x)^2-f(1-x)^2=4x$. Combining the last two identities, we obtain
$$
b(f(1+x)-b)=x.
$$
In particular $b\ne0$. Taking $x=b$ and using $f(1+b)=1+b^2$, we find
$b^2(b-1)=0$. Hence $b=1$ and $f$ is the identity, which indeed works. $\square$
-/

namespace Bariz.Turkey.TST2014.P2

public theorem solution (f : ℝ → ℝ) :
    (∀ x y : ℝ, f (f y + x ^ 2 + 1) + 2 * x = y + f (x + 1) ^ 2) ↔
    ∀ x : ℝ, f x = x := by
  constructor
  · intro h
    have base (y : ℝ) : f (f y + 1) = y + f 1 ^ 2 := by simpa using h 0 y
    have onto : Function.Surjective f := fun t =>
      ⟨f (t - f 1 ^ 2) + 1, by rw [base]; ring⟩
    have step (x t : ℝ) : f (t + x ^ 2) - f t = f (x + 1) ^ 2 - f 1 ^ 2 - 2 * x := by
      obtain ⟨y, hy⟩ := onto (t - 1)
      have eq := h x y
      rw [show f y + x ^ 2 + 1 = t + x ^ 2 by linarith] at eq
      have b := base y
      rw [show f y + 1 = t by linarith] at b
      linarith
    have mid (x : ℝ) (hx : 0 ≤ x) : f (x + 1) + f (-x + 1) = 2 * f 1 := by
      have e := (step (Real.sqrt x) 1).trans (step (Real.sqrt x) (-x + 1)).symm
      rw [Real.sq_sqrt hx, add_comm 1 x, show -x + 1 + x = 1 by ring] at e
      linarith
    have affine (x : ℝ) : f 1 * (f (x + 1) - f 1) = x := by
      have sum : f (x + 1) + f (-x + 1) = 2 * f 1 := by
        rcases le_total 0 x with hx | hx
        · exact mid x hx
        · simpa [add_comm] using mid (-x) (neg_nonneg.mpr hx)
      have neg := h (-x) 0
      rw [neg_sq] at neg
      have diff := congrArg (· ^ 2)
        (show f (-x + 1) = 2 * f 1 - f (x + 1) by linarith)
      linarith only [neg, h x 0, diff]
    have nz : f 1 ≠ 0 := by
      intro z
      have bad := affine 1
      rw [z] at bad
      norm_num at bad
    have eq := affine (f 1)
    rw [base] at eq
    have one : f 1 = 1 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (f 1) ^ 2 * (f 1 - 1) = 0 by linarith)).resolve_left
      exact pow_ne_zero 2 nz
    intro x
    have e := affine (x - 1)
    rw [one, sub_add_cancel] at e
    linarith
  · intro h x y
    rw [h, h, h]
    ring

end Bariz.Turkey.TST2014.P2
