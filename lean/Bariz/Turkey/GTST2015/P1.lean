module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2015, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1284754p6769641)

## Restatement

Let $a$ be a real number. Find all pairs $(x,y)$ of real numbers satisfying
$$
\begin{aligned}
y^2&=x^3+(a-1)x^2+a^2x,\\
x^2&=y^3+(a-1)y^2+a^2y.
\end{aligned}
$$

## Solution

**Answer.** We always have $(0,0)$. For $-2\le a\le 2/3$ we also have
$$
x=y=\frac{2-a\pm\sqrt{(2-3a)(a+2)}}{2}.
$$

Adding $x^2$ to both sides of the first equation and $y^2$ to both sides of
the second, we get
$$
x^3+ax^2+a^2x=x^2+y^2=y^3+ay^2+a^2y.
$$
Factoring and multiplying by two gives
$$
(x-y)\big((x+y+a)^2+x^2+y^2+a^2\big)=0.
$$
Hence $x=y$, and the two equations reduce to
$x(x^2+(a-2)x+a^2)=0$. The discriminant of the quadratic factor is
$(2-3a)(a+2)$, giving exactly the pairs above. $\square$
-/

namespace Bariz.Turkey.GTST2015.P1

open Real

private lemma diagonal {a x y : ℝ}
    (h : y ^ 2 = x ^ 3 + (a - 1) * x ^ 2 + a ^ 2 * x)
    (k : x ^ 2 = y ^ 3 + (a - 1) * y ^ 2 + a ^ 2 * y) : x = y := by
  have eq : (x - y) * ((x + y + a) ^ 2 + x ^ 2 + y ^ 2 + a ^ 2) = 0 := by
    linear_combination 2 * k - 2 * h
  rcases mul_eq_zero.mp eq with e | e
  · exact sub_eq_zero.mp e
  · nlinarith [sq_nonneg (x + y + a), sq_nonneg (x - y), sq_nonneg (x + y)]

private lemma roots (a x : ℝ) :
    x ^ 2 + (a - 2) * x + a ^ 2 = 0 ↔
      -2 ≤ a ∧ a ≤ 2 / 3 ∧
        (x = (2 - a + √((2 - 3 * a) * (a + 2))) / 2 ∨
         x = (2 - a - √((2 - 3 * a) * (a + 2))) / 2) := by
  let d := (2 - 3 * a) * (a + 2)
  have hd (l : -2 ≤ a) (r : a ≤ 2 / 3) : 0 ≤ d :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · intro h
    have eq : (2 * x + a - 2) ^ 2 = d := by unfold d; linarith
    have le : 0 ≤ (2 - 3 * a) * (a + 2) := (sq_nonneg _).trans_eq eq
    have l : -2 ≤ a := by nlinarith [sq_nonneg (a + 2)]
    have r : a ≤ 2 / 3 := by nlinarith [sq_nonneg (2 - 3 * a)]
    have split : (2 * x + a - 2 - √d) * (2 * x + a - 2 + √d) = 0 := by
      linarith only [eq, sq_sqrt (hd l r)]
    refine ⟨l, r, ?_⟩
    unfold d at split
    rcases mul_eq_zero.mp split with s | s
    · left; linarith
    · right; linarith
  · rintro ⟨l, r, e⟩
    have eq := sq_sqrt (hd l r)
    unfold d at eq
    rcases e with e | e <;> rw [e] <;> linarith only [eq]

public theorem solution (a x y : ℝ) :
    (y ^ 2 = x ^ 3 + (a - 1) * x ^ 2 + a ^ 2 * x ∧
     x ^ 2 = y ^ 3 + (a - 1) * y ^ 2 + a ^ 2 * y) ↔
    x = y ∧ (x = 0 ∨ (-2 ≤ a ∧ a ≤ 2 / 3 ∧
      (x = (2 - a + √((2 - 3 * a) * (a + 2))) / 2 ∨
       x = (2 - a - √((2 - 3 * a) * (a + 2))) / 2))) := by
  rw [← roots, ← mul_eq_zero]
  constructor
  · rintro ⟨h, k⟩
    have e := diagonal h k
    rw [← e] at h
    exact ⟨e, by linarith⟩
  · rintro ⟨rfl, eq⟩
    constructor <;> linarith

end Bariz.Turkey.GTST2015.P1
