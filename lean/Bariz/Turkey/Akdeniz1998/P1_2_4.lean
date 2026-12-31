module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1998, High Schools 1 and 2, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191700p5815418)

## Restatement

Let $ABC$ be an equilateral triangle of side length $1$ cm and let $D$ lie on
segment $AB$. The perpendiculars from $D$ to $AC$ and $BC$ meet these sides
at $E$ and $F$, respectively. Let $E_1,F_1$ be the feet of the perpendiculars
from $E,F$ to $AB$. Prove that $E_1F_1=3/4$ cm.

## Solution

Projecting first onto $AC$ and then back onto $AB$ gives
$$
AE_1=AE\cos60^\circ=AD\cos^2 60^\circ=\frac{AD}4.
$$
Similarly $BF_1=BD/4$. Therefore
$$
E_1F_1=AB-AE_1-BF_1=1-\frac{AD+BD}4=\frac34.
$$
$\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P1_2_4

/-- Use A = (0,0), B = (1,0), C = (1/2,h), D = (d,0).
The equations say (x,y) lies on AC and D minus this point is perpendicular to AC. -/
@[expose] public def foot (h d x y : ℝ) : Prop :=
  y = 2 * h * x ∧ d - x = 2 * h * y

lemma project {h d x y : ℝ} (height : h ^ 2 = 3 / 4) (p : foot h d x y) :
    x = d / 4 := by
  linear_combination -x * height - h / 2 * p.1 - p.2 / 4

/-- The second projection uses the same equations with the horizontal axis reversed. -/
public theorem solution {h d x y u v : ℝ} (height : h ^ 2 = 3 / 4)
    (E : foot h d x y) (F : foot h (1 - d) (1 - u) v) : |u - x| = 3 / 4 := by
  rw [show u - x = 3 / 4 by linarith [project height E, project height F]]
  exact abs_of_pos (by norm_num)

end Bariz.Turkey.Akdeniz1998.P1_2_4
