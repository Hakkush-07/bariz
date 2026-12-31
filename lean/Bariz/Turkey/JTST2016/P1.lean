module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2016, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246237p6393667)

## Restatement

Find all pairs $(x,y)$ of real numbers satisfying
$$
\begin{aligned}
x^2+y&=xy^2,\\
2x^2y+y^2&=x+y+3xy.
\end{aligned}
$$

## Solution

**Answer.** The seven pairs are
$$
(0,0),\qquad \left(\frac12,1\pm\frac{\sqrt6}2\right),
\qquad (t,-1),\quad (t,t)\quad\text{for }t=\frac{1\pm\sqrt5}2.
$$

Multiply the second equation by $x$ and substitute $xy^2=x^2+y$.
After factoring, we get
$$
y(2x-1)(x^2-x-1)=0.
$$
If $y=0$, then $x=0$. If $x=1/2$, the first equation gives
$2y^2-4y-1=0$, hence $y=1\pm\sqrt6/2$.

Finally, if $x^2=x+1$, then $x=(1\pm\sqrt5)/2$ and the second equation
reduces to $(y+1)(y-x)=0$. Substitution verifies every pair. $\square$
-/

namespace Bariz.Turkey.JTST2016.P1

open Real

private lemma golden (x : ℝ) :
    x ^ 2 - x - 1 = 0 ↔ x = (1 + √5) / 2 ∨ x = (1 - √5) / 2 := by
  have sq := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor
  · intro h
    have e : (2 * x - 1 - √5) * (2 * x - 1 + √5) = 0 := by linarith
    rcases mul_eq_zero.mp e with e | e
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> linarith

private lemma half (y : ℝ) :
    2 * y ^ 2 - 4 * y - 1 = 0 ↔ y = 1 + √6 / 2 ∨ y = 1 - √6 / 2 := by
  have sq := sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  constructor
  · intro h
    have e : (2 * y - 2 - √6) * (2 * y - 2 + √6) = 0 := by linarith
    rcases mul_eq_zero.mp e with e | e
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> linarith

public theorem solution (x y : ℝ) :
    (x ^ 2 + y = x * y ^ 2 ∧ 2 * x ^ 2 * y + y ^ 2 = x + y + 3 * x * y) ↔
    (x = 0 ∧ y = 0) ∨ (x = 1 / 2 ∧ (y = 1 + √6 / 2 ∨ y = 1 - √6 / 2)) ∨
    ((x = (1 + √5) / 2 ∨ x = (1 - √5) / 2) ∧ (y = -1 ∨ y = x)) := by
  rw [← golden, ← half]
  constructor
  · rintro ⟨a, b⟩
    have product : y * (2 * x - 1) * (x ^ 2 - x - 1) = 0 := by
      linear_combination a + x * b
    rcases mul_eq_zero.mp product with e | e
    · rcases mul_eq_zero.mp e with hy | hx
      · left
        subst y
        exact ⟨sq_eq_zero_iff.mp (by linarith), rfl⟩
      · have ex : x = 1 / 2 := by linarith
        rw [ex] at a
        exact Or.inr (Or.inl ⟨ex, by linarith⟩)
    · have f : (y + 1) * (y - x) = 0 := by linear_combination b - 2 * y * e
      exact Or.inr (Or.inr ⟨e, (mul_eq_zero.mp f).imp (by intro h; linarith) sub_eq_zero.mp⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨h, hy⟩)
    · norm_num
    · constructor <;> linarith
    · rcases hy with h' | h' <;> subst y
      · constructor <;> linarith
      · constructor
        · linear_combination -x * h
        · linear_combination 2 * x * h

end Bariz.Turkey.JTST2016.P1
