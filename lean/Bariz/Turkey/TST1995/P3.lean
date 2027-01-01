module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1995, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h417052p2350228)

## Restatement

Let $D$ move along the open minor arc $AC$ of the circumcircle of
an equilateral triangle $ABC$ with center $O$. Let $E,F$ be its
projections onto the lines $BC,AC$, respectively. Find the locus
of $EF\cap OD$.

## Solution

The locus is the open minor arc of the incircle cut out by the
rays $OA,OC$. In fact the intersection is the midpoint of $OD$.

To see this, choose $O=(0,0)$, $C=(2,0)$, $A=(-1,1)$, $B=(-1,-1)$,
where one vertical unit has length $\sqrt3$. Write $D=(x,y)$, so
$x^2+3y^2=4$, $-1<x<2$ and $y>0$. Orthogonal projection gives
$$
E=(2-3u,-u),\quad F=(2-3v,v),\qquad
u=\frac{2-x-y}4,\quad v=\frac{2-x+y}4.
$$
The determinant of $tD-E$ and $F-E$ simplifies to
$(t-1/2)(2-x)(x+1)$ using the circle equation. Thus $t=1/2$
is the unique intersection parameter. Conversely, doubling any
point of the indicated arc gives an admissible point $D$. $\square$
-/

namespace Bariz.Turkey.TST1995.P3

@[expose] public noncomputable def det (x y t : ℝ) : ℝ :=
  let u := (2 - x - y) / 4
  let v := (2 - x + y) / 4
  (t * x - (2 - 3 * u)) * (v + u) - (t * y + u) * (3 * (u - v))

private lemma midpoint {x y t : ℝ} (circ : x ^ 2 + 3 * y ^ 2 = 4)
    (lo : -1 < x) (hi : x < 2) : det x y t = 0 ↔ t = 1 / 2 := by
  have key : det x y t = (t - 1 / 2) * (2 - x) * (x + 1) := by
    dsimp [det]
    linear_combination (t / 2 - 1 / 8) * circ
  have left : x + 1 ≠ 0 := by linarith
  have right := (sub_pos.mpr hi).ne'
  simp [key, left, right, sub_eq_zero]

public theorem solution (a b : ℝ) :
    (∃ x y t : ℝ, x ^ 2 + 3 * y ^ 2 = 4 ∧ -1 < x ∧ x < 2 ∧ 0 < y ∧
      det x y t = 0 ∧ a = t * x ∧ b = t * y) ↔
    a ^ 2 + 3 * b ^ 2 = 1 ∧ -1 / 2 < a ∧ a < 1 ∧ 0 < b := by
  constructor
  · rintro ⟨x, y, t, circ, lo, hi, pos, line, rfl, rfl⟩
    rw [(midpoint circ lo hi).mp line]
    exact ⟨by linear_combination circ / 4, by linarith, by linarith, by positivity⟩
  · rintro ⟨circ, lo, hi, pos⟩
    have outer : (2 * a) ^ 2 + 3 * (2 * b) ^ 2 = 4 := by linear_combination 4 * circ
    have l : -1 < 2 * a := by linarith
    have h : 2 * a < 2 := by linarith
    exact ⟨2 * a, 2 * b, 1 / 2, outer, l, h, by positivity,
      (midpoint outer l h).mpr rfl, by ring, by ring⟩

end Bariz.Turkey.TST1995.P3
