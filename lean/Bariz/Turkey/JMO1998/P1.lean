module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 1998, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517012p2908450)

## Restatement

Points $F,D,E$ lie on $AB,BC,CA$, respectively, of triangle $ABC$.
Triangle $DEF$ is right isosceles with hypotenuse $EF\parallel BC$.
The altitude from $A$ is $10$ cm and $BC=30$ cm. Find the perimeter
of $DEF$.

## Solution

Let $h$ be the distance between $EF$ and $BC$. By similarity,
$EF=30(10-h)/10$. The altitude from $D$ bisects the hypotenuse
and has length $EF/2$. Thus $2h=3(10-h)$, giving $h=6$ and
$EF=12$. Both legs have length $6\sqrt2$, so the perimeter is
$12+12\sqrt2$ cm. $\square$

## Formalization

Take $B=(0,0)$, $C=(30,0)$, $A=(x,10)$, $D=(d,0)$,
$E=(e,h)$ and $F=(f,h)$. The side incidences, equal legs and
right angle are expressed using determinants and dot products.
-/

namespace Bariz.Turkey.JMO1998.P1

open Real

public theorem solution {x d e f h l : ℝ} (ord : f < e) (hh : 0 < h) (hl : 0 < l)
    (ab : 10 * f = x * h) (ac : 10 * (e - 30) = (x - 30) * h)
    (df : (f - d) ^ 2 + h ^ 2 = l ^ 2) (de : (e - d) ^ 2 + h ^ 2 = l ^ 2)
    (right : (e - d) * (f - d) + h ^ 2 = 0) :
    e - f + 2 * l = 12 + 12 * √2 := by
  have mid : e + f = 2 * d := by
    apply mul_left_cancel₀ (sub_pos.mpr ord).ne'
    linear_combination de - df
  have hyp : (e - f) ^ 2 = (2 * h) ^ 2 := by
    linear_combination (e + f - 2 * d) * mid - 4 * right
  have height : h = 6 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyp with t | t <;> linarith
  have leg : l ^ 2 = (6 * √2) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have ed : e - d = 6 := by linarith
    rw [ed, height] at de
    linarith
  have hz := sqrt_nonneg 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp leg with t | t <;> linarith

end Bariz.Turkey.JMO1998.P1
