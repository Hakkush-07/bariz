module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2012, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471781p2641329)

## Restatement

Let $D$ be an interior point of side $BC$ of an acute triangle $ABC$.
Let $M_1,M_2,M_3,M_4,M_5$ be the midpoints of $AD,AB,AC,BD,CD$,
respectively, and let $O_1,O_2,O_3,O_4$ be the circumcenters of
$ABD,ACD,M_1M_2M_4,M_1M_3M_5$, respectively. If $S,T$ are the midpoints
of $AO_1,AO_2$, respectively, prove that $SO_3O_4T$ is an isosceles
trapezoid.

## Solution

The homothety with center $A$ and ratio $1/2$ takes $ABD$ to
$AM_2M_1$. Hence $S$ is the circumcenter of $AM_2M_1$.
Since $AM_2M_4M_1$ is a parallelogram, the half-turn about the midpoint
of $M_1M_2$ takes $A$ to $M_4$ and $S$ to $O_3$. But $S$ lies on
the perpendicular bisector of $M_1M_2$. Thus $S$ and $O_3$ are
reflections of each other across $M_1M_2$.

Similarly $T$ and $O_4$ are reflections of each other across the same
line $M_1M_2M_3$. As $\angle BAD,\angle CAD$ are acute, $O_1,O_2$
lie on the same side of $BC$ as $A$. Hence $S,T$ lie on the same
side of $M_1M_2M_3$. Their perpendiculars to this line are distinct
since $O_1,O_2$ project onto $BC$ at $M_4,M_5$, respectively.
We have $SO_3\parallel TO_4$ and $ST=O_3O_4$, as desired.
$\square$
-/

namespace Bariz.Turkey.TST2012.P2

/-- Set D at the origin and A = (x,h). For an endpoint (b,0), O and U
are the circumcenters of the original triangle and its medial triangle. -/
public structure Centers (x h b : ℝ) (O U : ℝ × ℝ) : Prop where
  base : (O.1 - b) ^ 2 + O.2 ^ 2 = O.1 ^ 2 + O.2 ^ 2
  apex : (O.1 - x) ^ 2 + (O.2 - h) ^ 2 = O.1 ^ 2 + O.2 ^ 2
  horizontal : (U.1 - (x + b) / 2) ^ 2 + (U.2 - h / 2) ^ 2 =
    (U.1 - x / 2) ^ 2 + (U.2 - h / 2) ^ 2
  third : (U.1 - b / 2) ^ 2 + U.2 ^ 2 = (U.1 - x / 2) ^ 2 + (U.2 - h / 2) ^ 2

/-- Reflection across the line at height h/2. -/
private lemma reflect {x h b : ℝ} {O U : ℝ × ℝ} (C : Centers x h b O U)
    (hb : b ≠ 0) (hh : 0 < h) (acute : 0 < x * (x - b) + h ^ 2) :
    O.1 = b / 2 ∧ 0 < O.2 ∧ (x + O.1) / 2 = U.1 ∧ (h + O.2) / 2 + U.2 = h := by
  have loc : O.1 = b / 2 := by
    apply mul_left_cancel₀ hb
    linear_combination -C.base / 2
  have height : 2 * h * O.2 = x * (x - b) + h ^ 2 := by
    linear_combination -C.apex - 2 * x * loc
  have mid : U.1 = (2 * x + b) / 4 := by
    apply mul_left_cancel₀ hb
    linear_combination -C.horizontal
  refine ⟨loc, pos_of_mul_pos_right (height.symm ▸ acute) (by positivity), ?_, ?_⟩
  · rw [loc, mid]
    ring
  · apply mul_left_cancel₀ hh.ne'
    linear_combination C.third - (x - b) * mid + height / 4

/-- The bases are distinct vertical segments and the legs have equal lengths. -/
@[expose] public def IsoscelesTrapezoid (S U V T : ℝ × ℝ) : Prop :=
  S.1 = U.1 ∧ T.1 = V.1 ∧ S.1 < T.1 ∧ U.2 < S.2 ∧ V.2 < T.2 ∧
  (T.1 - S.1) ^ 2 + (T.2 - S.2) ^ 2 = (V.1 - U.1) ^ 2 + (V.2 - U.2) ^ 2

public theorem solution {x h b c : ℝ} {O₁ O₂ O₃ O₄ : ℝ × ℝ}
    (hb : b < 0) (hc : 0 < c) (hh : 0 < h)
    (bx : b < x) (cx : x < c) (acute : 0 < (x - b) * (x - c) + h ^ 2)
    (left : Centers x h b O₁ O₃) (right : Centers x h c O₂ O₄) :
    IsoscelesTrapezoid ((x + O₁.1) / 2, (h + O₁.2) / 2) O₃ O₄
      ((x + O₂.1) / 2, (h + O₂.2) / 2) := by
  obtain ⟨ob, pb, sb, rb⟩ := reflect left hb.ne hh
    (by linarith [mul_pos (sub_pos.mpr bx) hc])
  obtain ⟨oc, pc, tc, rc⟩ := reflect right hc.ne' hh
    (by linarith [mul_pos_of_neg_of_neg (sub_neg.mpr cx) hb])
  unfold IsoscelesTrapezoid
  refine ⟨sb, tc, ?_, ?_, ?_, ?_⟩ <;> dsimp
  · linarith
  · linarith
  · linarith
  · rw [sb, tc, show (h + O₂.2) / 2 - (h + O₁.2) / 2 = -(O₄.2 - O₃.2) by linarith,
      neg_sq]

end Bariz.Turkey.TST2012.P2
