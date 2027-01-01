module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1992, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396514p2204960)

## Restatement

Let $E$ be the intersection of the diagonals of a cyclic
quadrilateral $ABCD$. The feet of the perpendiculars from $E$ to
$AB,BC,CD,DA$ are $P,Q,R,S$, respectively. Prove that
$PQ+RS=QR+SP$.

## Solution

The feet $P,Q$ lie on the circle of diameter $BE$. Therefore
$PQ=BE\sin\angle ABC$, also valid when one foot is $B$ by direct
projection. If $R_0$ is the circumradius of $ABCD$, the sine rule
gives $2R_0\sin\angle ABC=AC$. Applying this at all four vertices,
$$
2R_0(PQ+RS)=(BE+DE)AC=BD\cdot AC=(CE+AE)BD=2R_0(QR+SP).
$$
Dividing gives the assertion. $\square$

## Formalization

At each vertex take the incident unit vectors to be $(1,0)$ and
$(c,s)$ and write $E=(x,y)$. The projections are $(x,0)$ and
$t(c,s)$, with $t=xc+ys$. The local data include the sine rule for
the chord of the original circle opposite that vertex.
Write $a,b,c,d$ for $AE,BE,CE,DE$ and $p,q,r,s$ for $PQ,QR,RS,SP$.
-/

namespace Bariz.Turkey.TST1992.P4

@[expose] public def corner (radius chord d side : ℝ) : Prop :=
  0 ≤ side ∧ ∃ x y c s t : ℝ, x ^ 2 + y ^ 2 = d ^ 2 ∧ c ^ 2 + s ^ 2 = 1 ∧
    t = x * c + y * s ∧ side ^ 2 = (t * c - x) ^ 2 + (t * s) ^ 2 ∧
    2 * radius * s = chord

private lemma product {radius chord d side : ℝ} (hr : 0 < radius)
    (hc : 0 < chord) (hd : 0 < d) (data : corner radius chord d side) :
    2 * radius * side = d * chord := by
  obtain ⟨hs, x, y, c, s, t, len, unit, foot, dist, sin⟩ := data
  have key : side ^ 2 = d ^ 2 * s ^ 2 := by
    linear_combination dist + (t ^ 2 - x ^ 2) * unit + s ^ 2 * len +
      (t - x * c + y * s) * foot
  apply mul_right_cancel₀ (show 0 < 2 * radius * side + d * chord by positivity).ne'
  linear_combination (2 * radius) ^ 2 * key + d ^ 2 * (2 * radius * s + chord) * sin

public theorem solution {radius a b c d p q r s : ℝ} (hr : 0 < radius)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (atB : corner radius (a + c) b p) (atC : corner radius (b + d) c q)
    (atD : corner radius (a + c) d r) (atA : corner radius (b + d) a s) :
    p + r = q + s := by
  have ac := add_pos ha hc
  have bd := add_pos hb hd
  apply mul_left_cancel₀ (show 0 < 2 * radius by positivity).ne'
  linear_combination product hr ac hb atB + product hr ac hd atD -
    product hr bd hc atC - product hr bd ha atA

end Bariz.Turkey.TST1992.P4
