module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2013, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527835p2999852)

## Restatement

In an acute triangle $ABC$ with $\angle B\ne\angle C$, let $O,I$ be the
circumcenter and incenter. Let $D,E,F$ be the midpoints of $BC,CA,AB$,
respectively, and let $T$ be the foot of the perpendicular from $I$ to $AB$.
Write $P$ for the circumcenter of $DEF$ and $Q$ for the midpoint of $OI$.
If $A,P,Q$ are collinear, prove that
$$
\frac{AO}{OD}-\frac{BC}{AT}=4.
$$

## Solution

Put $a=BC$, $b=CA$, $c=AB$, $s=a+b+c$ and $v=b^2+c^2-a^2$.
Take $A$ as origin and use $\overrightarrow{AB},\overrightarrow{AC}$
as basis. Write $O=(x,y)$. From $OA=OB=OC$ we get
$$
2c^2x+vy=c^2,\qquad vx+2b^2y=b^2.
$$
Hence, writing $L=4b^2c^2-v^2$,
$$
Lx=b^2(2c^2-v),\qquad Ly=c^2(2b^2-v).
$$

The homothety $X\mapsto(B+C-X)/2$ takes $ABC$ to $DEF$, so
$2P=(1-x,1-y)$. By the usual barycentric coordinates of the incenter,
$2Q=(x+b/s,y+c/s)$. The collinearity condition gives
$$
0=(1-x)(sy+c)-(1-y)(sx+b)=s(y-x)+c-b-cx+by.
$$
Multiplying by $L$ and substituting for $Lx,Ly$ gives
$$
0=(b-c)s\big((2b+2c-a)v-bc(b+c-a)\big).
$$
Since $b\ne c$, we get $(2b+2c-a)v=bc(b+c-a)$.
Now $OD=AO\cos A=AO\cdot v/(2bc)$ since the triangle is acute.
Using $AT=(b+c-a)/2$ gives the required equality. $\square$
-/

namespace Bariz.Turkey.TST2013.P3

/-- In the oblique basis AB, AC the dot product of the basis vectors is v/2. -/
private lemma coordinates {b c v x y : ℝ}
    (ob : 2 * c ^ 2 * x + v * y = c ^ 2) (oc : v * x + 2 * b ^ 2 * y = b ^ 2) :
    (4 * b ^ 2 * c ^ 2 - v ^ 2) * x = b ^ 2 * (2 * c ^ 2 - v) ∧
      (4 * b ^ 2 * c ^ 2 - v ^ 2) * y = c ^ 2 * (2 * b ^ 2 - v) := by
  constructor
  · linear_combination 2 * b ^ 2 * ob - v * oc
  · linear_combination 2 * c ^ 2 * oc - v * ob

/-- R = AO, d = OD. Recover the ratio from the two squared distances. -/
private lemma ratio {a b c v x y R d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hv : 0 < v) (hR : 0 < R) (hd : 0 < d)
    (eq : v = b ^ 2 + c ^ 2 - a ^ 2)
    (ob : 2 * c ^ 2 * x + v * y = c ^ 2) (oc : v * x + 2 * b ^ 2 * y = b ^ 2)
    (radius : R ^ 2 = c ^ 2 * x ^ 2 + v * x * y + b ^ 2 * y ^ 2)
    (right : 4 * d ^ 2 + a ^ 2 = 4 * R ^ 2) : R * v = 2 * b * c * d := by
  obtain ⟨hx, hy⟩ := coordinates ob oc
  have r : 2 * R ^ 2 = c ^ 2 * x + b ^ 2 * y := by
    linear_combination 2 * radius + x * ob + y * oc
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linear_combination -((4 * b ^ 2 * c ^ 2 - v ^ 2) * r + c ^ 2 * hx + b ^ 2 * hy) / 2 -
    b ^ 2 * c ^ 2 * right + b ^ 2 * c ^ 2 * eq

/-- The last hypothesis is the determinant of 2P and twice the perimeter times Q. -/
public theorem solution {a b c v x y R d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (hv : 0 < v) (hR : 0 < R) (hd : 0 < d) (ht : 0 < t)
    (eq : v = b ^ 2 + c ^ 2 - a ^ 2)
    (ob : 2 * c ^ 2 * x + v * y = c ^ 2) (oc : v * x + 2 * b ^ 2 * y = b ^ 2)
    (radius : R ^ 2 = c ^ 2 * x ^ 2 + v * x * y + b ^ 2 * y ^ 2)
    (right : 4 * d ^ 2 + a ^ 2 = 4 * R ^ 2) (touch : 2 * t = b + c - a)
    (line : (1 - x) * ((a + b + c) * y + c) = (1 - y) * ((a + b + c) * x + b)) :
    R / d - a / t = 4 := by
  have r := ratio hb hc hv hR hd eq ob oc radius right
  obtain ⟨hx, hy⟩ := coordinates ob oc
  have factor : (2 * b + 2 * c - a) * v = b * c * (b + c - a) := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hne)
      (by positivity : a + b + c ≠ 0))
    linear_combination (4 * b ^ 2 * c ^ 2 - v ^ 2) * line +
      (a + b + 2 * c) * hx - (a + 2 * b + c) * hy - (b - c) * (v - b * c) * eq
  field_simp
  apply mul_left_cancel₀ hv.ne'
  linear_combination t * r - d * factor + d * (b * c - 2 * v) * touch

end Bariz.Turkey.TST2013.P3
