module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2005, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517350p2910507)

## Restatement

In an acute triangle $ABC$, let $H$ be the foot of the altitude
from $B$ and let $D$ be the projection of $H$ on $BC$. Let $O_1,O_2,O_3$
be the circumcenters of triangles $ABH,BHD,HDC$, respectively.
Find $[O_1O_2O_3]/[ABH]$.

## Solution

The three triangles are right triangles, so $O_1,O_2,O_3$ are the
midpoints of $AB,BH,HC$, respectively. Thus $O_1O_2$ is parallel
to $AH$ and has half its length. The distance from $O_3$ to $O_1O_2$
is $BH/2$, so the required ratio is $1/4$. $\square$

## Formalization

Write $H=(0,0)$, $A=(-a,0)$, $B=(0,b)$ and $C=(c,0)$.
Write $D=(u,v)$ and $O_1=(p,q)$, $O_2=(r,s)$, $O_3=(t,w)$.
The centers are specified by equal distances from the three vertices.
We compare twice the two areas using determinants, with both triples
oriented counterclockwise.
-/

namespace Bariz.Turkey.JMO2005.P1

@[expose] public def twice (P Q R : ℝ × ℝ) : ℝ :=
  (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

/-- X is as far from (x,y) as from the origin H. -/
@[expose] public def through (p q x y : ℝ) :=
  2 * (p * x + q * y) = x ^ 2 + y ^ 2

public theorem solution {a b c u v p q r s t w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (onBC : b * u + c * v = b * c) (perp : c * u = b * v)
    (o₁ : through p q (-a) 0 ∧ through p q 0 b)
    (o₂ : through r s u v ∧ through r s 0 b)
    (o₃ : through t w u v ∧ through t w c 0) :
    twice (p, q) (t, w) (r, s) / twice (-a, 0) (0, 0) (0, b) = 1 / 4 := by
  have hu : u ≠ 0 := by
    intro z
    have : v = 0 := by simpa [z, hb.ne'] using perp
    simp [z, this, hb.ne', hc.ne'] at onBC
  have hv : v ≠ 0 := fun z => mul_ne_zero hc.ne' hu (by rw [perp, z, mul_zero])
  have hd : u ^ 2 + v ^ 2 = c * u := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination u * onBC - v * perp
  unfold through at o₁ o₂ o₃
  have hp : p = -a / 2 := by apply mul_right_cancel₀ ha.ne'; linarith [o₁.1]
  have hq : q = b / 2 := by apply mul_right_cancel₀ hb.ne'; linarith [o₁.2]
  have hs : s = b / 2 := by apply mul_right_cancel₀ hb.ne'; linarith [o₂.2]
  have ht : t = c / 2 := by apply mul_right_cancel₀ hc.ne'; linarith [o₃.2]
  rw [hs] at o₂
  rw [ht] at o₃
  have hr : r = 0 := by apply mul_right_cancel₀ hu; linarith [o₂.1]
  have hw : w = 0 := by apply mul_right_cancel₀ hv; linarith [o₃.1]
  rw [hp, hq, hr, hs, ht, hw]
  dsimp [twice]
  simp only [zero_sub, sub_zero, zero_mul]
  field_simp
  ring

end Bariz.Turkey.JMO2005.P1
