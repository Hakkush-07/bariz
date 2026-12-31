module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2021, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570829p22068028)

## Restatement

Let $ABC$ be an acute triangle. Let $D$ be a point where the altitude
from $C$ meets the circle with diameter $AB$, and let $E$ be a point
where the altitude from $B$ meets the circle with diameter $AC$.
If $F=BD\cap CE$, prove that $AF\perp DE$.

## Solution

Take $A$ as the origin. Since $AD\perp BD$ and $CD\perp AB$,
$$
AD^2=\overrightarrow{AD}\cdot\overrightarrow{AB}
=\overrightarrow{AC}\cdot\overrightarrow{AB}.
$$
Similarly $AE^2$ is the same dot product, so $AD=AE$.

Now $AD\perp DF$ and $AE\perp EF$, whence $FD=FE$ by Pythagoras.
Thus $AF$ is the perpendicular bisector of $DE$. $\square$
-/

namespace Bariz.Turkey.JTST2021.P1

public abbrev Point := ℝ × ℝ

@[expose] public noncomputable def dot (u v : Point) := u.1 * v.1 + u.2 * v.2

/-- A is the origin. D lies on the circle with diameter AB and on
the altitude from C. The parameter t places F on BD. -/
@[expose] public def Construction (B C D F : Point) : Prop :=
  dot D (D - B) = 0 ∧ dot (D - C) B = 0 ∧
    ∃ t : ℝ, F = D + t • (B - D)

private lemma projection {B C D F : Point} (h : Construction B C D F) :
    dot F D = dot C B := by
  obtain ⟨circle, altitude, t, rfl⟩ := h
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  linear_combination (1 - t) * circle + altitude

public theorem solution {B C D E F : Point}
    (d : Construction B C D F) (e : Construction C B E F) :
    dot F (E - D) = 0 := by
  have hd := projection d
  have he := projection e
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at *
  linear_combination he - hd

end Bariz.Turkey.JTST2021.P1
