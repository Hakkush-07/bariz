module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2022, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802500p24693210)

## Restatement

Find all real $c$ for which $f(c)f(-c)\ge f(a)$ holds for every quadratic
$f(x)=x^2-2ax+b$ with $a,b\in\mathbb R$.

## Solution

**Answer.** $c=\pm1/2$.

Take $a=c$ and $b=1/2-c^2$. Then
$$
0\le f(c)f(-c)-f(a)=-\left(2c^2-\frac12\right)^2,
$$
so $c^2=1/4$. Conversely, if $c^2=1/4$, then for any $a,b$ we obtain
$$
f(c)f(-c)-f(a)=\left(b-\frac14\right)^2\ge0.\quad\square
$$
-/

namespace Bariz.Turkey.JTST2022.P6

@[expose] public def f (a b x : ℝ) := x ^ 2 - 2 * a * x + b

public theorem solution (c : ℝ) :
    (∀ a b : ℝ, f a b a ≤ f a b c * f a b (-c)) ↔ c = 1 / 2 ∨ c = -(1 / 2) := by
  constructor
  · intro h
    have test := h c (1 / 2 - c ^ 2)
    unfold f at test
    have zero : 2 * c ^ 2 - 1 / 2 = 0 := by
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne]
    have prod : (c - 1 / 2) * (c - -(1 / 2)) = 0 := by linarith
    simpa only [mul_eq_zero, sub_eq_zero] using prod
  · rintro (rfl | rfl) a b <;> unfold f <;> nlinarith [sq_nonneg (b - 1 / 4)]

end Bariz.Turkey.JTST2022.P6
