module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2002, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396110p2202296)

## Restatement

Two circles touch each other externally at $A$ and a larger circle
$\Gamma$ internally at $B,C$, respectively. Their common tangent at
$A$ cuts a chord of $\Gamma$ with midpoint $D$. If the three centers
are not collinear, prove that $A$ is the incenter of $BCD$.

## Solution

Take $A=(0,0)$, $D=(1,0)$ and let the centers of the three circles be
$(0,r)$, $(0,-s)$ and $(1,v)$, with radii $r,s,R$, respectively.
Internal tangency gives
$$
1+(r-v)^2=(R-r)^2,\qquad 1+(s+v)^2=(R-s)^2.
$$
Hence $r(R-v)=s(R+v)=w$, where $2w=R^2-1-v^2>0$.
The points of tangency lie on the lines of centers, giving
$$
B=\left(-\frac r{R-r},\frac w{R-r}\right),\qquad
C=\left(-\frac s{R-s},-\frac w{R-s}\right).
$$
The three sides have equations
$$
BD:\ w-wx-Ry=0,\qquad CD:\ w-wx+Ry=0,\qquad
BC:\ w+(1+w)x+vy=0.
$$
For the last equation use $w(R+v)=r(1+2w)$ and $w(R-v)=s(1+2w)$.

Each left side is positive at the opposite vertex, so $A$ is interior.
Moreover $(1+w)^2+v^2=w^2+R^2$, so all three distances from $A$
equal $w/\sqrt{w^2+R^2}$. This proves the result. $\square$
-/

namespace Bariz.Turkey.MO2002.P2

public abbrev Point := ℝ × ℝ

/-- Side UV has equation n · X + w = 0, with W in the positive half-plane. -/
@[expose] public def Side (U V W n : Point) (w : ℝ) :=
  w + n.1 * U.1 + n.2 * U.2 = 0 ∧ w + n.1 * V.1 + n.2 * V.2 = 0 ∧
  0 < w + n.1 * W.1 + n.2 * W.2

/-- Equal positive offsets and equal normal lengths make the origin the incenter. -/
@[expose] public def Center (B C D : Point) :=
  ∃ (w : ℝ) (n m p : Point), 0 < w ∧ Side B D C n w ∧ Side C D B m w ∧ Side B C D p w ∧
    n.1 ^ 2 + n.2 ^ 2 = m.1 ^ 2 + m.2 ^ 2 ∧ n.1 ^ 2 + n.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2

public theorem solution {R r s v x y u t : ℝ}
    (hr : 0 < r) (_hs : 0 < s) (rb : r < R) (sc : s < R) (inside : 1 + v ^ 2 < R ^ 2)
    (one : 1 + (r - v) ^ 2 = (R - r) ^ 2) (two : 1 + (s + v) ^ 2 = (R - s) ^ 2)
    (bx : (R - r) * x = -r) (by' : (R - r) * y = r * (R - v))
    (cx : (R - s) * u = -s) (cy : (R - s) * t = -s * (R + v)) :
    Center (x, y) (u, t) (1, 0) := by
  let w := (R ^ 2 - 1 - v ^ 2) / 2
  have hw : 0 < w := by unfold w; linarith
  have eq : R ^ 2 - v ^ 2 = 1 + 2 * w := by unfold w; ring
  have bw : r * (R - v) = w := by linarith
  have cw : s * (R + v) = w := by linarith
  rw [bw] at by'
  rw [neg_mul, cw] at cy
  have bp := sub_pos.mpr rb
  have cp := sub_pos.mpr sc
  have rp := hr.trans rb
  refine ⟨w, (-w, -R), (-w, R), (1 + w, v), hw, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by dsimp; ring, ?_⟩
    · dsimp
      apply mul_left_cancel₀ bp.ne'
      linear_combination -w * bx - R * by'
    · dsimp
      apply pos_of_mul_pos_right _ cp.le
      have : 0 < 2 * R * w := by positivity
      linarith only [this, congrArg (w * ·) cx, congrArg (R * ·) cy]
  · refine ⟨?_, by dsimp; ring, ?_⟩
    · dsimp
      apply mul_left_cancel₀ cp.ne'
      linear_combination -w * cx + R * cy
    · dsimp
      apply pos_of_mul_pos_right _ bp.le
      have : 0 < 2 * R * w := by positivity
      linarith only [this, congrArg (w * ·) bx, congrArg (R * ·) by']
  · refine ⟨?_, ?_, by dsimp; linarith⟩
    · dsimp
      apply mul_left_cancel₀ bp.ne'
      linear_combination (1 + w) * bx + v * by' + r * eq - (R + v) * bw
    · dsimp
      apply mul_left_cancel₀ cp.ne'
      linear_combination (1 + w) * cx + v * cy + s * eq - (R - v) * cw
  · dsimp
    ring
  · dsimp
    linarith

end Bariz.Turkey.MO2002.P2
