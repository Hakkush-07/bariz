module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2021, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2751579p24027766)

## Restatement

A circle $\Gamma$ touches the interiors of sides $BC,AC$ of a triangle
$ABC$ at $X,Y$, respectively. Take $P$ in the interior of $AB$. Let
$XP,YP$ meet $\Gamma$ again at $K,L$, respectively, and let $AK,BL$
meet it again at $R,S$, respectively. Prove that $XR$ and $YS$
intersect on $AB$.

## Solution

Take $C$ as origin and $\overrightarrow{CX},\overrightarrow{CY}$ as
basis, scaling so that $CX=CY=1$. Put $q=XY$. In this basis the
circle has equation
$$
(1-x-z)^2=q^2xz,
$$
since its quadratic part is $x^2+(2-q^2)xz+z^2$ and its restrictions
to the axes have double roots at $1$. Use homogeneous coordinates
$(x:y:z)$ in which the ordinary coordinates are $(x,z)/(x+qy+z)$.
Then $\Gamma$ becomes $xz=y^2$, and we have
$$
X=(1:0:0),\quad Y=(0:0:1),\quad A=(0:-a:1),\quad B=(1:-b:0)
$$
for some $a,b>0$. Consequently $P=(p:-ar-bp:r)$ for $p,r>0$.

Write $K=(k^2:k:1)$ and $R=(u^2:u:1)$. Likewise write $L=(1:l:l^2)$
and $S=(1:v:v^2)$. From $X,P,K$ and $Y,P,L$ collinear we get
$$
r(k+a)=-bp,\qquad p(l+b)=-ar.
$$
The chord $KR$ has equation $x-(k+u)y+kuz=0$. Substituting $A$
and doing the same for $B$ on $LS$ gives
$$
(k+a)(u+a)=a^2,\qquad(l+b)(v+b)=b^2.
$$
Now $(k+a)(l+b)=ab$, so $(u+a)(v+b)=ab$, or $uv+bu+av=0$.
Also $u,v<0$. Hence
$$
(-u:-uv:-v)=(-u)B+(-v)A
$$
represents a point of segment $AB$. It satisfies both $y=uz$ and
$y=vx$, the equations of $XR$ and $YS$. $\square$
-/

namespace Bariz.Turkey.MO2021.P3

/-- Homogeneous coordinates with circle xz=y². The two charts
(t²,t,1) and (1,t,t²) omit X and Y respectively. Neither R=X nor S=Y
is possible, since then AK=AX or BL=BY would force P to be an endpoint. -/
public structure Figure (a b p r k l u v : ℝ) : Prop where
  contacts : 0 < a ∧ 0 < b
  interior : 0 < p ∧ 0 < r
  onXP : r * k = -a * r - b * p
  onYP : p * l = -a * r - b * p
  second : k ≠ u ∧ l ≠ v
  onAK : k ^ 2 * (u + a) = u ^ 2 * (k + a)
  onBL : l ^ 2 * (v + b) = v ^ 2 * (l + b)

private lemma chord {a k u : ℝ} (ne : k ≠ u)
    (col : k ^ 2 * (u + a) = u ^ 2 * (k + a)) : (k + a) * (u + a) = a ^ 2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination col

/-- The point i B + j A = (i,−bi−aj,j) lies on XR and YS. -/
public theorem solution {a b p r k l u v : ℝ} (f : Figure a b p r k l u v) :
    ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ -b * i - a * j = u * j ∧ -b * i - a * j = v * i := by
  obtain ⟨ha, hb⟩ := f.contacts
  obtain ⟨hp, hr⟩ := f.interior
  have e : r * (k + a) = -(b * p) := by linear_combination f.onXP
  have g : p * (l + b) = -(a * r) := by linear_combination f.onYP
  have first : (k + a) * (l + b) = a * b := by
    apply mul_left_cancel₀ (mul_pos hr hp).ne'
    rw [mul_mul_mul_comm, e, g]
    ring
  have ca := chord f.second.1 f.onAK
  have cb := chord f.second.2 f.onBL
  have last : (u + a) * (v + b) = a * b := by
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    calc
      _ = ((k + a) * (l + b)) * ((u + a) * (v + b)) := by rw [first]
      _ = _ := by rw [mul_mul_mul_comm, ca, cb]; ring
  have hu : 0 < -u := by
    by_contra! bad
    have neg : k + a < 0 := neg_of_mul_neg_right (e.trans_lt (neg_neg_of_pos (mul_pos hb hp))) hr.le
    exact (mul_neg_of_neg_of_pos neg (by linarith : 0 < u + a)).not_ge
      (ca.symm ▸ sq_nonneg a)
  have hv : 0 < -v := by
    by_contra! bad
    have neg : l + b < 0 := neg_of_mul_neg_right (g.trans_lt (neg_neg_of_pos (mul_pos ha hr))) hp.le
    exact (mul_neg_of_neg_of_pos neg (by linarith : 0 < v + b)).not_ge
      (cb.symm ▸ sq_nonneg b)
  exact ⟨-u, -v, hu, hv, by linear_combination last, by linear_combination last⟩

end Bariz.Turkey.MO2021.P3
