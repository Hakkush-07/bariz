module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2005, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h285783p1544078)

## Restatement

Let $N$ be the midpoint of $AB$ in a triangle $ABC$ with
$\angle A>\angle B$. Take $D$ on ray $AC$ with $CD=BC$.
A point $P$ on ray $DN$ lies on the same side of $BC$ as $A$ and
satisfies $\angle PBC=\angle A$. Put $E=PC\cap AB$ and $T=DP\cap BC$.
Find
$$
\frac{BC}{TC}-\frac{EA}{EB}.
$$

## Solution

Set $BC=1$ and $AC=a$. Since $a<1$, $D$ is beyond $C$.
Take $F$ on ray $CA$ with $CF=1/a$. Then triangles $CBF$ and
$CAB$ are similar, so $\angle FBC=\angle A$ and $P$ lies on $BF$.

Using unit vectors along $CA,CB$ as a basis with origin $C$ gives
$A=(a,0)$, $B=(0,1)$, $D=(-1,0)$, $N=(a/2,1/2)$.
The equations of $DN$ and $BF$ are
$$
x+1=(a+2)y,\qquad ax+y=1.
$$
Therefore $TC=1/(a+2)$, and $P$ has equal coordinates. Thus
$CP$ bisects $\angle ACB$ and $EA/EB=a$. The required value is
$(a+2)-a=2$. $\square$

## Formalization

Write $P=(x,y)$, $T=(0,t)$ and $E=(a(1-e),e)$, so $e=EA/AB$.
-/

namespace Bariz.Turkey.TST2005.P2

public theorem solution {a x y t e : ℝ} (ha : 0 < a)
    (dn : x + 1 = (a + 2) * y) (bf : a * x + y = 1)
    (ht : 1 = (a + 2) * t) (ce : x * e = y * (a * (1 - e))) :
    1 / t - e / (1 - e) = 2 := by
  have eq : x = y := by
    apply mul_left_cancel₀ (show a + 1 ≠ 0 by positivity)
    linear_combination dn + bf
  subst y
  have hx : x ≠ 0 := by rintro rfl; simp at bf
  have ae := mul_left_cancel₀ hx ce
  have ne : 1 - e ≠ 0 := by intro h; rw [h, mul_zero] at ae; linarith
  have nt : t ≠ 0 := by rintro rfl; simp at ht
  rw [(div_eq_iff nt).mpr ht, (div_eq_iff ne).mpr ae]
  ring

end Bariz.Turkey.TST2005.P2
