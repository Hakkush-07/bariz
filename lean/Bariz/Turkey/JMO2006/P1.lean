module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2006, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517354p2910511)

## Restatement

In trapezoid $ABCD$ with $AD\parallel BC$, the internal angle bisectors at
$A$ and $B$ meet at a point $M$ on segment $DC$. If $BC=9$ and $AD=4$,
find $AB$.

## Solution

Draw the parallel to the bases through $M$, meeting $AB$ at $N$. By
alternate angles and the angle bisectors, $AN=NM=NB$. Thus $N$ is the
midpoint of $AB$ and $NM$ is the midline of the trapezoid. It follows that
$AB=2NM=AD+BC=13$. $\square$

## Formalization

Take $B=(0,0)$, $A=(x,h)$ and $AB=l$. At each vertex the bisector
direction is the sum of the two unit side vectors, multiplied by $l$.
-/

namespace Bariz.Turkey.JMO2006.P1

public theorem bases {x h l a b s t r : ℝ} (hh : h ≠ 0)
    (fromA : x + s * (l - x) = t * (x + l)) (level : h - s * h = t * h)
    (onDC : t * (x + l) = r * (x + a) + (1 - r) * b)
    (height : t * h = r * h) (hl : 0 < l) : l = a + b := by
  have hs : s + t = 1 := mul_right_cancel₀ hh (by linarith)
  have ht : t = r := mul_right_cancel₀ hh height
  have eq : s = t := mul_right_cancel₀ hl.ne' (by linarith [congrArg (x * ·) hs])
  have half : t = 1 / 2 := by linarith
  rw [← ht, half] at onDC
  linarith

public theorem solution {x h l s t r : ℝ} (hh : h ≠ 0)
    (fromA : x + s * (l - x) = t * (x + l)) (level : h - s * h = t * h)
    (onDC : t * (x + l) = r * (x + 4) + (1 - r) * 9)
    (height : t * h = r * h) (hl : 0 < l) : l = 13 := by
  linarith [bases hh fromA level onDC height hl]

end Bariz.Turkey.JMO2006.P1
