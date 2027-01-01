module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 1999, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517015p2908455)

## Restatement

A chord $CD$ is parallel to the diameter $AB$ of a circle.
The tangent at $A$ meets the lines $BC$ and $BD$ at $E$ and $F$,
respectively. If $AB=10$, find $AE\cdot AF$.

## Solution

Take $B=(0,0)$ and $A=(10,0)$, with the chord above the horizontal
axis. Write $C=(u,h)$ and $D=(v,h)$. Then $u,v$ are the distinct
roots of $x^2-10x+h^2=0$, so $uv=h^2$. The tangent at $A$ is $x=10$,
whence $u\cdot AE=v\cdot AF=10h$. Thus $AE\cdot AF=100$. $\square$
-/

namespace Bariz.Turkey.JMO1999.P1

public theorem solution {u v h e f : ℝ} (hh : 0 < h) (distinct : u ≠ v)
    (c : u ^ 2 + h ^ 2 = 10 * u) (d : v ^ 2 + h ^ 2 = 10 * v)
    (be : u * e = 10 * h) (bf : v * f = 10 * h) :
    e * f = 100 := by
  have sum : u + v = 10 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr distinct)
    linear_combination c - d
  have prod : u * v = h ^ 2 := by linear_combination u * sum - c
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  calc
    _ = (u * e) * (v * f) := by rw [← prod]; ring
    _ = _ := by rw [be, bf]; ring

end Bariz.Turkey.JMO1999.P1
