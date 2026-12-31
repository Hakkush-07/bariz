module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2014, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h591696p3506431)

## Restatement

In a triangle $ABC$, the external bisector of $\angle BAC$ meets ray
$BC$ at $D$. Let $E,F$ be the feet of the perpendiculars from $B,C$
to $AD$, respectively, and let $G$ be the foot of the perpendicular
from $D$ to $AC$. Prove that $\angle DGE+\angle DGF=180^\circ$.

## Solution

Take $A=(0,0)$ and $D=(1,0)$. By the external bisector property,
we can write $B=(-e,me)$ and $C=(f,mf)$ with $m,e,f>0$. Thus
$E=(-e,0)$ and $F=(f,0)$. As $B,C,D$ are collinear,
$$
e(1-f)=f(1+e).
$$
In particular $f<1$.

Write $G=(x,mx)$. Then $(1+m^2)x=1$, and $(m,-1)$ is a direction
vector of ray $GD$. Its dot products with $\overrightarrow{GE}$
and $\overrightarrow{GF}$ are $-me,mf$, and the corresponding
determinants are $-1-e,f-1$. Hence
$$
\cot\angle DGE=\frac{-me}{1+e}
=-\frac{mf}{1-f}=-\cot\angle DGF.
$$
The two angles are supplementary. $\square$
-/

namespace Bariz.Turkey.JTST2014.P1

public abbrev Point := ℝ × ℝ

/-- Relative to u, the rays v and w have opposite cotangents. -/
@[expose] public def Supplementary (u v w : Point) : Prop :=
  ∃ s : ℝ, 0 < s ∧ u.1 * w.2 - u.2 * w.1 ≠ 0 ∧
    u.1 * v.1 + u.2 * v.2 = -s * (u.1 * w.1 + u.2 * w.2) ∧
    u.1 * v.2 - u.2 * v.1 = s * (u.1 * w.2 - u.2 * w.1)

/-- The three vectors are GD, GE and GF. -/
public theorem solution {m e f x : ℝ} (hm : 0 < m) (he : 0 < e) (hf : 0 < f)
    (line : (-e - 1) * (m * f) = (f - 1) * (m * e)) (foot : (1 + m ^ 2) * x = 1) :
    Supplementary (1 - x, -m * x) (-e - x, -m * x) (f - x, -m * x) := by
  have rel : e * (1 - f) = f * (1 + e) := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination line
  have h : f < 1 := by nlinarith
  have hx : 0 < x := by
    exact pos_of_mul_pos_right (foot.symm ▸ one_pos : 0 < (1 + m ^ 2) * x) (by positivity)
  refine ⟨e / f, by positivity, ?_, ?_, ?_⟩ <;> dsimp
  · have neg := mul_pos (mul_pos hm hx) (sub_pos.mpr h)
    linarith
  · field_simp
    linear_combination x * (e + f) * foot
  · field_simp
    linear_combination rel

end Bariz.Turkey.JTST2014.P1
