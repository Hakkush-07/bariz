module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2015, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1285716p6777841)

## Restatement

Let $D$ be the midpoint of side $BC$ in triangle $ABC$. A point $P$ inside
triangle $ABD$ satisfies
$$
\angle PAD=90^\circ-\angle PBD=\angle CAD.
$$
Let $Q=PC\cap AD$. Prove that $\angle PQB=\angle BAC$.

## Solution

Take $D=(0,0)$, $A=(1,0)$, $B=(x,y)$ and $C=(-x,-y)$ with $y>0$.
Since $P$ is inside triangle $ABD$, we have $\angle BAD>\angle CAD$.
Comparing their cotangents $(1-x)/y$ and $(1+x)/y$ gives $x>0$.

The rays $AP$ and $AC$ are reflections in $AD$. Write
$P=(1-t(1+x),ty)$ with $t>0$, and put $Q=(q,0)$. Since $P,Q,C$
are collinear,
$$
(1+t)q=1-t-2tx.
$$
Now $\cot\angle PBD=\tan\angle CAD$ gives
$$
\frac{x(x-1+t(1+x))+(1-t)y^2}{y(1-t-2tx)}
=\frac{y}{1+x}.
$$
After clearing denominators, this becomes
$$
x\big((1+t)(x^2+y^2)-(1-t-2tx)\big)=0.
$$
Hence $q=x^2+y^2$.

Thus $DA\cdot DQ=DB^2=DC^2$. Since $Q$ lies between $P$ and $C$
and inside $AD$, similarity gives $\angle QBD=\angle BAD$ and
$\angle QCD=\angle CAD$. By the exterior angle theorem,
$$
\angle PQB=\angle QBC+\angle QCB=\angle BAD+\angle CAD=\angle BAC.
$$
$\square$

## Formalization

We compare the dot products and determinants of the pairs of rays.
Multiplying both by the same positive factor leaves the angle unchanged.
-/

namespace Bariz.Turkey.GTST2015.P2

public abbrev Point := ℝ × ℝ

@[expose] public def SameAngle (a b c d : Point) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    a.1 * b.1 + a.2 * b.2 = s * (c.1 * d.1 + c.2 * d.2) ∧
    a.1 * b.2 - a.2 * b.1 = s * (c.1 * d.2 - c.2 * d.1)

/-- Use the directions QP, QB, AB, AC, in that order. -/
public theorem solution {x y t q : ℝ} (hy : 0 < y) (ht : 0 < t)
    (inside : 1 - x < 1 + x)
    (line : (1 + t) * q = 1 - t - 2 * t * x)
    (angle : (1 + x) * (x * (x - 1 + t * (1 + x)) + (1 - t) * y ^ 2) =
      y ^ 2 * (1 - t - 2 * t * x)) :
    SameAngle (1 - t * (1 + x) - q, t * y) (x - q, y) (x - 1, y) (-x - 1, -y) := by
  have radius : q = x ^ 2 + y ^ 2 := by
    apply mul_left_cancel₀ (mul_pos (show 0 < x by linarith) (add_pos one_pos ht)).ne'
    linear_combination x * line - angle
  have dir : 1 - t * (1 + x) - q = t * (q + x) := by linear_combination -line
  rw [dir, radius]
  refine ⟨t * (x ^ 2 + y ^ 2), mul_pos ht (add_pos_of_nonneg_of_pos
    (sq_nonneg _) (sq_pos_of_pos hy)), ?_, ?_⟩ <;> dsimp <;> ring

end Bariz.Turkey.GTST2015.P2
