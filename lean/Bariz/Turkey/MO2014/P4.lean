module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2014, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614355p3655579)

## Restatement

Let $P,Q$ be the midpoints of two nonparallel chords of a circle $\omega$.
The tangents at the endpoints of the first chord meet at $A$, and those
at the endpoints of the second meet at $B$. Reflect the orthocenter of
triangle $ABP$ in $AB$ to obtain $R$. Let $R_1,R_2,R_3,R_4$ be the feet
of the perpendiculars from $R$ to $AP,BP,AQ,BQ$, respectively.
Assuming the ratios are defined, prove that
$$
\frac{AR_1}{PR_1}\cdot\frac{PR_2}{BR_2}
=\frac{AR_3}{QR_3}\cdot\frac{QR_4}{BR_4}.
$$

## Solution

Let $O$ be the center of $\omega$. By the right triangle altitude
theorem applied to the radii and tangents,
$$
OA\cdot OP=OB\cdot OQ
$$
since both products are the square of the radius. Thus $A,B,P,Q$
are concyclic. The reflection of the orthocenter in a side lies on
the circumcircle, so $R$ lies on this circle as well.

Write $T$ for the foot from $R$ to $AB$. By the Simson line theorem,
$R_1,R_2,T$ are collinear, as are $R_3,R_4,T$. Hence by Menelaus'
theorem in triangles $ABP$ and $ABQ$,
$$
\frac{AR_1}{PR_1}\cdot\frac{PR_2}{BR_2}
=\frac{AT}{BT}=\frac{AR_3}{QR_3}\cdot\frac{QR_4}{BR_4}.
$$
If $T=A$, then $R=A$ and both products are zero. The case $T=B$
is excluded by $BR_2\ne0$. $\square$

## Formalization

Write $A=(0,0)$, $B=(1,0)$, $O=(a,b)$, $P=(r,z)$ and $R=(r,s)$.
The altitude from $A$ gives $sz=r(r-1)$. Put $P=tO$, $Q=B+l(O-B)$.
For a point $X$ on the common circle, write the two feet as
$A+i(X-A)$ and $B+j(X-B)$. We derive the signed ratio directly
from the projection formulas, then take absolute values.
-/

namespace Bariz.Turkey.MO2014.P4

public structure Feet (r s x y i j : ℝ) : Prop where
  ax : x ^ 2 + y ^ 2 ≠ 0
  bx : (x - 1) ^ 2 + y ^ 2 ≠ 0
  first : (x ^ 2 + y ^ 2) * i = r * x + s * y
  second : ((x - 1) ^ 2 + y ^ 2) * j = (r - 1) * (x - 1) + s * y
  defined : 1 - i ≠ 0 ∧ j ≠ 0

variable {r s x y i j k z a b t l u v m n : ℝ}

private lemma ratio (h : Feet r s x y i j) (ne : 1 - r ≠ 0)
    (onX : x ^ 2 + y ^ 2 = x + k * y) (onR : r ^ 2 + s ^ 2 = r + k * s) :
    |i| / |1 - i| * (|1 - j| / |j|) = |-r / (1 - r)| := by
  rw [← abs_div, ← abs_div, ← abs_mul]
  apply congrArg abs
  have hi := h.defined.1
  have hj := h.defined.2
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero h.ax h.bx)
  linear_combination
    ((x - 1) ^ 2 + y ^ 2) * (1 - r - j) * h.first +
    (r * (x ^ 2 + y ^ 2) - (r * x + s * y)) * h.second +
    s * y * onX - y ^ 2 * onR

public theorem solution
    (hz : z ≠ 0) (px : r = t * a) (py : z = t * b)
    (qx : u = 1 + l * (a - 1)) (qy : v = l * b)
    (chords : (1 - t) * (a ^ 2 + b ^ 2) = (1 - l) * ((a - 1) ^ 2 + b ^ 2))
    (alt : s * z = r * (r - 1))
    (p : Feet r s r z i j) (q : Feet r s u v m n) :
    |i| / |1 - i| * (|1 - j| / |j|) = |m| / |1 - m| * (|1 - n| / |n|) := by
  have ne : 1 - r ≠ 0 := by
    intro e
    have er : r = 1 := by linarith
    apply mul_ne_zero p.bx p.defined.2
    rw [p.second, alt, er]
    ring
  have ht : t ≠ 0 := fun e => hz (by rw [py, e, zero_mul])
  have onP : r ^ 2 + z ^ 2 = r + (s + z) * z := by linear_combination -alt
  have onR : r ^ 2 + s ^ 2 = r + (s + z) * s := by linear_combination -alt
  have center : t * (a ^ 2 + b ^ 2) = a + (s + z) * b := by
    apply mul_left_cancel₀ ht
    linear_combination onP - (r + t * a - 1) * px - (t * b - s) * py
  have onQ : u ^ 2 + v ^ 2 = u + (s + z) * v := by
    rw [qx, qy]
    linear_combination l * (center + chords)
  exact (ratio p ne onP onR).trans (ratio q ne onQ onR).symm

end Bariz.Turkey.MO2014.P4
