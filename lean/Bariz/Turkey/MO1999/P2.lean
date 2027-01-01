module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1999, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h383462p2126809)

## Restatement

From an exterior point $S$ draw tangents $SP,SQ$ to a circle
with center $O$. The line $SO$ meets the circle at $A,B$, with $B$
nearer $S$. For $X$ in the interior of the minor arc $PB$, let
$C=QX\cap OS$ and $D=PX\cap OS$. Prove that
$$
\frac1{AC}+\frac1{AD}=\frac2{AB}.
$$

## Solution

Take the unit circle with $A=(-1,0)$, $B=(1,0)$ and $S$ to the
right of $B$. By symmetry write $P=(p,q)$ and $Q=(p,-q)$, with
$p,q>0$. If $X=(x,y)$ then $0<y<q$ and $x>p$. The horizontal
coordinates $c,d$ of $C,D$ satisfy
$$
(q+y)c=qx+py,\qquad (q-y)d=qx-py.
$$
Multiplying and using $x^2+y^2=p^2+q^2=1$ gives
$(q^2-y^2)cd=q^2-y^2$, hence $cd=1$. Both coordinates are
positive, so
$$
\frac1{1+c}+\frac1{1+d}=1=\frac2{AB}.
$$
$\square$
-/

namespace Bariz.Turkey.MO1999.P2

public theorem solution {p q x y c d : ℝ} (hp : 0 < p) (hx : p < x) (hy : 0 < y)
    (hq : y < q) (onP : p ^ 2 + q ^ 2 = 1) (onX : x ^ 2 + y ^ 2 = 1)
    (lineQ : (q + y) * c = q * x + p * y) (lineP : (q - y) * d = q * x - p * y) :
    1 / |1 + c| + 1 / |1 + d| = 2 / 2 := by
  have posq := hy.trans hq
  have posx := hp.trans hx
  have hc : 0 < c := pos_of_mul_pos_right
    (show 0 < (q + y) * c by rw [lineQ]; positivity) (by positivity)
  have prod : c * d = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero (add_pos posq hy).ne' (sub_pos.mpr hq).ne')
    calc
      _ = ((q + y) * c) * ((q - y) * d) := by ring
      _ = _ := by
        rw [lineQ, lineP]
        linear_combination q ^ 2 * onX - y ^ 2 * onP
  have hd : 0 < d := pos_of_mul_pos_right (prod.symm ▸ zero_lt_one) hc.le
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp
  linarith

end Bariz.Turkey.MO1999.P2
