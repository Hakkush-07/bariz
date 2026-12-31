module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey JBMO Team Selection Test 2023, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063104p27627652)

## Restatement

Prove that for all positive real numbers $a,b,c$,
$$
\frac{a^4+1}{b^3+b^2+b}+\frac{b^4+1}{c^3+c^2+c}+\frac{c^4+1}{a^3+a^2+a}\ge 2.
$$

## Solution

Put $A=a^3+a^2+a$ and define $B,C$ similarly. Since
$$
3(a^4+1)-2A=(a-1)^2(3a^2+4a+3)\ge 0,
$$
the left hand side is at least
$$
\frac23\left(\frac AB+\frac BC+\frac CA\right)\ge 2
$$
by AM–GM. Equality holds when $a=b=c=1$. $\square$
-/

namespace Bariz.Turkey.JTST2023.P5

/-- The three-term AM–GM inequality in cyclic form, by completing squares. -/
private lemma cyclic {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    3 ≤ A / B + B / C + C / A := by
  let m := (A + B + C) / 3
  have hm : 0 < m := by unfold m; positivity
  have bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      2 * x * m - x * y ≤ m ^ 2 * (x / y) := by
    field_simp
    nlinarith [mul_nonneg hx.le (sq_nonneg (m - y))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  have h : A * B + B * C + C * A ≤ 3 * m ^ 2 := by
    unfold m
    nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
  have e : A + B + C = 3 * m := by unfold m; linarith
  linarith [bound hA hB, bound hB hC, bound hC hA, congrArg (· * m) e]

private lemma term {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * ((x ^ 3 + x ^ 2 + x) / y) ≤ 3 * ((x ^ 4 + 1) / y) := by
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ 3 * x ^ 2 + 4 * x + 3 by positivity)]

public theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 ≤ (a ^ 4 + 1) / (b ^ 3 + b ^ 2 + b) + (b ^ 4 + 1) / (c ^ 3 + c ^ 2 + c) +
      (c ^ 4 + 1) / (a ^ 3 + a ^ 2 + a) := by
  have hA : 0 < a ^ 3 + a ^ 2 + a := by positivity
  have hB : 0 < b ^ 3 + b ^ 2 + b := by positivity
  have hC : 0 < c ^ 3 + c ^ 2 + c := by positivity
  linarith [term ha hB, term hb hC, term hc hA, cyclic hA hB hC]

end Bariz.Turkey.JTST2023.P5
