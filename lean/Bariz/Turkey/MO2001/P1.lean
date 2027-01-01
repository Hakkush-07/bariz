module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2001, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434844p2453876)

## Restatement

Let $ABCD$ be a convex quadrilateral. The perpendicular bisectors
of $AD,BC$ intersect at an interior point $P$, and those of $AB,CD$
meet at a unique interior point $Q$. If $\angle APD=\angle BPC$,
prove that $\angle AQB=\angle CQD$.

## Solution

Since $PA=PD$ and $PB=PC$, rotation about $P$ taking $D$ to $A$
also takes $B$ to $C$. Hence $BD=AC$.

Take $Q$ as origin and let $J$ denote rotation by $90^\circ$.
Since $QA=QB$ and $QC=QD$, we can write
$$
A=u+tJu,\quad B=-u+tJu,\quad C=v+kJv,\quad D=-v+kJv
$$
where $2u=\overrightarrow{BA}$ and $2v=\overrightarrow{DC}$.
Then
$$
0=AC^2-BD^2=4(k-t)\det(u,v).
$$
The perpendicular bisectors of $AB,CD$ have a unique intersection,
so $u,v$ are not parallel. Thus $t=k$, and the direct similarity
centered at $Q$ taking $u$ to $v$ takes $A,B$ to $C,D$, respectively.
This proves the claim. $\square$

## Formalization

Choose axes so that $u=(x,0)$, $v=(y,z)$. Write $c,s$ for the cosine
and sine of the rotation about $P$, and $h,l$ for its translation
terms in the coordinates centered at $Q$.
-/

namespace Bariz.Turkey.MO2001.P1

@[expose] public def Rotates (c s h l : ℝ) (U V : ℝ × ℝ) :=
  V.1 = c * U.1 - s * U.2 + h ∧ V.2 = s * U.1 + c * U.2 + l

@[expose] public def sq (U : ℝ × ℝ) := U.1 ^ 2 + U.2 ^ 2

private lemma diagonal {c s h l : ℝ} {A B C D : ℝ × ℝ} (unit : c ^ 2 + s ^ 2 = 1)
    (da : Rotates c s h l D A) (bc : Rotates c s h l B C) :
    sq (A - C) = sq (B - D) := by
  dsimp [sq]
  rw [da.1, da.2, bc.1, bc.2]
  linear_combination ((B.1 - D.1) ^ 2 + (B.2 - D.2) ^ 2) * unit

public theorem solution {x y z t k c s h l : ℝ} (hx : x ≠ 0) (hz : z ≠ 0)
    (unit : c ^ 2 + s ^ 2 = 1)
    (da : Rotates c s h l (-y - k * z, -z + k * y) (x, t * x))
    (bc : Rotates c s h l (-x, t * x) (y - k * z, z + k * y)) :
    t = k := by
  have eq := diagonal unit da bc
  dsimp [sq] at eq
  apply mul_left_cancel₀ (show 4 * x * z ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hz)
  linear_combination -eq

end Bariz.Turkey.MO2001.P1
