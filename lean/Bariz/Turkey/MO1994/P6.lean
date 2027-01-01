module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1994, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112314p638057)

## Restatement

The incircle of $ABC$ touches $BC,CA$ at $D,E$, respectively.
Take $K$ on $CB$ and $L$ on $CA$ with $CK=BD$ and $CL=AE$.
Let $P=AK\cap BL$, let $Q$ be the midpoint of $BC$ and let
$I,G$ be the incenter and centroid. Prove that $IQ\parallel AK$
and that triangles $AIG$ and $QPG$ have equal areas.

## Solution

Put $x=AE$, $y=BD$, $z=CD=CE$ and $s=x+y+z$. Equal tangents
give $BC=y+z$, $CA=x+z$, $AB=x+y$. In affine coordinates
$A=(0,0)$, $B=(1,0)$, $C=(0,1)$ we have
$$
K=\frac{(y,z)}{y+z},\qquad L=\frac{(0,z)}{x+z},\qquad
I=\frac{(x+z,x+y)}{2s}.
$$
The coordinates of $I$ follow from the three areas with common
height equal to the inradius. Now $Q-I=(y,z)/(2s)$, proving
the parallelism.

Writing $P=(p,q)$, the two cevians give $zp=yq$ and
$(x+z)q=z(1-p)$, so $P=(y,z)/s$. Thus $G=(1/3,1/3)$ lies on
$IP$ with $GP=2GI$. Since also $GA=2GQ$, the two triangles have
equal areas, each $|z-y|/(6s)$ times $[ABC]$. $\square$
-/

namespace Bariz.Turkey.MO1994.P6

@[expose] public noncomputable def twice (A B C : ℝ × ℝ) : ℝ :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

public theorem solution {x y z s p q u v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (perim : s = x + y + z)
    (ak : z * p = y * q) (bl : (x + z) * q = z * (1 - p))
    (ix : 2 * s * u = x + z) (iy : 2 * s * v = x + y) :
    (1 / 2 - u) * z = (1 / 2 - v) * y ∧
      twice (0, 0) (u, v) (1 / 3, 1 / 3) =
        twice (1 / 2, 1 / 2) (p, q) (1 / 3, 1 / 3) := by
  have hs : 0 < s := by linarith
  have xp : s * q = z := by linear_combination q * perim + bl - ak
  have yp : s * p = y := by
    apply mul_left_cancel₀ hz.ne'
    linear_combination s * ak + y * xp
  constructor
  · apply mul_left_cancel₀ hs.ne'
    linear_combination ((z - y) * perim - z * ix + y * iy) / 2
  · apply mul_left_cancel₀ hs.ne'
    dsimp [twice]
    linear_combination (ix - iy + yp - xp) / 6

end Bariz.Turkey.MO1994.P6
