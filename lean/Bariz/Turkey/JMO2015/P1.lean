module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2015, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1171267p5626356)

## Restatement

Let $f:\mathbb R\to\mathbb R$ be a nonconstant function. Prove that there are
real numbers $x,y$ such that $f(x+y)<f(xy)$.

## Solution

Suppose that $f(x+y)\ge f(xy)$ for all real $x,y$. Taking $y=0$ gives
$f(x)\ge f(0)$, while taking $y=-x$ gives $f(0)\ge f(-x^2)$.
Thus $f(t)=f(0)$ for all $t\le0$.

Now take $x=-t$ and $y=-1$ for $t>0$. We get
$$
f(0)=f(-t-1)\ge f(t)\ge f(0).
$$
Hence $f$ is constant, a contradiction. $\square$
-/

namespace Bariz.Turkey.JMO2015.P1

public theorem solution (f : ℝ → ℝ) (h : ¬ ∃ c, ∀ x, f x = c) :
    ∃ x y, f (x + y) < f (x * y) := by
  by_contra! bad
  have lower (t : ℝ) : f 0 ≤ f t := by simpa using bad t 0
  have neg (t : ℝ) (ht : t ≤ 0) : f t = f 0 := by
    have eq : Real.sqrt (-t) * -Real.sqrt (-t) = t := by
      rw [mul_neg, ← sq, Real.sq_sqrt (neg_nonneg.mpr ht), neg_neg]
    have upper := bad (Real.sqrt (-t)) (-Real.sqrt (-t))
    rw [eq, add_neg_cancel] at upper
    exact le_antisymm upper (lower t)
  refine h ⟨f 0, fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · exact neg t ht
  · have up := bad (-t) (-1)
    rw [neg_mul_neg, mul_one, neg (-t + -1) (by linarith)] at up
    exact le_antisymm up (lower t)

end Bariz.Turkey.JMO2015.P1
