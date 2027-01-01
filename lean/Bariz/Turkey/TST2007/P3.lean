module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Team Selection Test 2007, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h143106p810857)

## Restatement

Let $a,b,c$ be positive real numbers with $a+b+c=1$. Prove that
$$
\frac1{ab+2c^2+2c}+\frac1{bc+2a^2+2a}+\frac1{ca+2b^2+2b}
\ge\frac1{ab+bc+ca}.
$$

## Solution

Write $q=ab+bc+ca$. Since $a+b+c=1$, we have
$$
q^2-ab(ab+2c^2+2c)=c^2(a-b)^2\ge0.
$$
Thus the first fraction is at least $ab/q^2$. Adding this estimate
and its cyclic versions gives the desired bound $q/q^2=1/q$. $\square$
-/

namespace Bariz.Turkey.TST2007.P3

private lemma term {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : a + b + c = 1) (hq : q = a * b + b * c + c * a) :
    a * b / q ^ 2 ≤ 1 / (a * b + 2 * c ^ 2 + 2 * c) := by
  subst q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination -2 * a * b * c * hp + sq_nonneg (c * (a - b))

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = 1) :
    1 / (a * b + b * c + c * a) ≤ 1 / (a * b + 2 * c ^ 2 + 2 * c) +
      1 / (b * c + 2 * a ^ 2 + 2 * a) + 1 / (c * a + 2 * b ^ 2 + 2 * b) := by
  let q := a * b + b * c + c * a
  have one : 1 / q = a * b / q ^ 2 + b * c / q ^ 2 + c * a / q ^ 2 := by
    rw [← add_div, ← add_div, show a * b + b * c + c * a = q by rfl, sq,
      div_mul_eq_div_div, div_self (show q ≠ 0 by unfold q; positivity)]
  rw [one]
  exact add_le_add (add_le_add (term ha hb hc h rfl)
    (term hb hc ha (by linarith) (by unfold q; ring)))
    (term hc ha hb (by linarith) (by unfold q; ring))

end Bariz.Turkey.TST2007.P3
