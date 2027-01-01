module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2004, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h381953p2115261)

## Restatement

Find all functions $f:\mathbb Z\to\mathbb Z$ such that
$$
f(n)-f(n+f(m))=m
$$
for all integers $m,n$.

## Solution

There is no such function. Taking $n=0$ gives $f(f(m))=f(0)-m$, so
$f$ is injective. Now $m=0$ gives $f(n)=f(n+f(0))$, whence $f(0)=0$.
In particular $f(f(-1))=1$. Substituting $m=f(-1)$, we obtain
$$
f(n+1)-f(n)=-f(-1)=f(1).
$$
Thus $f(n)=nf(1)$ for all integers $n$. But then
$-1=f(f(1))=f(1)^2$, a contradiction. $\square$
-/

namespace Bariz.Turkey.MO2004.P4

public theorem solution :
    ¬ ∃ f : ℤ → ℤ, ∀ m n, f n - f (n + f m) = m := by
  rintro ⟨f, h⟩
  have twice (m) : f (f m) = f 0 - m := by
    have := h m 0
    rw [zero_add] at this
    omega
  have inj : Function.Injective f := by
    intro a b he
    have := congrArg f he
    rw [twice, twice] at this
    omega
  have zero : f 0 = 0 := inj (by rw [twice, sub_zero])
  have step (n) : f (n + 1) = f n + f 1 := by
    have hn := h (f (-1)) n
    have h0 := h (f (-1)) 0
    rw [twice, zero, show (0 : ℤ) - -1 = 1 by decide] at hn h0
    norm_num at h0
    omega
  have linear (n : ℤ) : f n = n * f 1 := by
    induction n using Int.induction_on with
    | zero => simp [zero]
    | succ i ih => rw [step, ih, add_mul, one_mul]
    | pred i ih =>
      have := step (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [sub_mul, one_mul]
      omega
  nlinarith [linear (f 1), twice 1, sq_nonneg (f 1)]

end Bariz.Turkey.MO2004.P4
