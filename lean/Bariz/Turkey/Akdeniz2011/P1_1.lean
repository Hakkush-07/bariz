module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High School 1, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192094p5818945)

## Restatement

Write $\{a\}$ for the fractional part of $a$. Let $\sqrt2<x<\sqrt3$ satisfy
$$
\left\{\frac1x\right\}=\{x^2\}.
$$
Find $x(x^7-21)$.

## Solution

**Answer.** $13$.

Since $0<1/x<1$ and $2<x^2<3$, the condition reads $1/x=x^2-2$. Hence
$$
0=x^3-2x-1=(x+1)(x^2-x-1),
$$
so $x^2=x+1$. The positive root $(1+\sqrt5)/2$ lies in the given interval.
Squaring twice gives $x^4=3x+2$ and $x^8=21x+13$. Thus the required value
is $13$. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P1_1

private lemma fractions {x : ℝ} (lo : √2 < x) (hi : x < √3) :
    Int.fract (1 / x) = Int.fract (x ^ 2) ↔ x ^ 2 = x + 1 := by
  have px : 0 < x := (Real.sqrt_nonneg _).trans_lt lo
  have h₂ := (Real.sqrt_lt' px).mp lo
  have h₃ := (Real.lt_sqrt px.le).mp hi
  have hx : 1 < x := by nlinarith
  have unit : Int.fract (1 / x) = 1 / x :=
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one px).mpr hx⟩
  have two : ⌊x ^ 2⌋ = 2 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
  rw [unit, Int.fract, two, div_eq_iff px.ne']
  norm_num
  constructor
  · intro e
    apply mul_left_cancel₀ (show x + 1 ≠ 0 by linarith)
    linarith
  · intro e
    linear_combination -(x + 1) * e

public theorem solution (v : ℝ) :
    (∃ x : ℝ, √2 < x ∧ x < √3 ∧ Int.fract (1 / x) = Int.fract (x ^ 2) ∧
      x * (x ^ 7 - 21) = v) ↔ v = 13 := by
  have value {x : ℝ} (e : x ^ 2 = x + 1) : x * (x ^ 7 - 21) = 13 := by
    have fourth : x ^ 4 = 3 * x + 2 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, e]
      linarith
    rw [mul_sub, ← pow_succ', show x ^ 8 = (x ^ 4) ^ 2 by ring, fourth]
    linarith
  constructor
  · rintro ⟨x, lo, hi, h, rfl⟩
    exact value ((fractions lo hi).mp h)
  · rintro rfl
    let x := (1 + √5) / 2
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have px : 0 < x := by unfold x; positivity
    have e : x ^ 2 = x + 1 := by unfold x; linarith
    have lo : √2 < x := (Real.sqrt_lt' px).mpr (by nlinarith)
    have hi : x < √3 := (Real.lt_sqrt px.le).mpr (by nlinarith)
    exact ⟨x, lo, hi, (fractions lo hi).mpr e, value e⟩

end Bariz.Turkey.Akdeniz2011.P1_1
