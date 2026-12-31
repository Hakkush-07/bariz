module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2024, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279869p30201261)

## Restatement

In a scalene triangle $ABC$ with incenter $I$ and circumcenter $O$, the line
$IO$ meets the lines $BC,CA,AB$ at $D,E,F$, respectively. Let $A_1=BE\cap CF$
and define $B_1,C_1$ cyclically. The incircle touches $BC,CA,AB$ at $X,Y,Z$.
Let $A_2=XA_1\cap IO$, $B_2=YB_1\cap IO$ and $C_2=ZC_1\cap IO$. Prove
that the circles with diameters $AA_2,BB_2,CC_2$ have a common point.

## Solution

Take $IO$ as the horizontal axis. By a similarity we can make the two
intersections of this axis with the circumcircle $(0,0)$ and $(q+1,0)$,
where $I=(q,0)$ and $q>0$. Put $h=q+1$ and write
$$
P(t)=\left(\frac{ht^2}{1+t^2},\frac{ht}{1+t^2}\right).
$$
Let $A=P(a),B=P(b),C=P(c)$. These parameters are finite, nonzero and
distinct, since in a scalene triangle the line $IO$ misses all three vertices.

For a point $(x,y)$ abbreviate $h-x$ by $v$. The chord $BC$ has equation
$x+bcv=(b+c)y$. We claim that $A_2$ has abscissa $x$ satisfying $x=bcv$.

**Claim 1.** $A_1$ lies on the line
$$
a(x-bcv)+(a^2-bc)y=0.
$$
Indeed, the equations of $BE$ and $CF$ are respectively
$$
bx+abcv=(b^2+ac)y,\qquad cx+abcv=(c^2+ab)y.
$$
Subtracting gives $x=(b+c-a)y$, and substitution proves the claim.

**Claim 2.** $X$ lies on the same line.

The squared distance from $I$ to $BC$ is $(q+bc)^2/((1+b^2)(1+c^2))$.
Equating the distances to $AB$ and $AC$ and canceling $b-c$ gives
$$
U_a=-(b+c)q^2+2a(1-bc)q+a^2(b+c)=0.
$$
Likewise $U_b=0$. Subtracting and dividing by $b-a$ gives
$V=q^2+2q+ab+bc+ca=0$.

Put $p=bc$, $z=b+c$ and $N=(1-p)^2+z^2$. Projecting $I$ onto $BC$ gives
$$
x=q-(1-p)\frac{q+p}{N},\qquad y=z\frac{q+p}{N}.
$$
Substituting and collecting terms gives
$$
N\big(a(x-pv)+(a^2-p)y\big)
=(q+2-p)U_a+\big((q-p)z-2a(1-p)\big)V=0,
$$
as desired.

Consequently $A_2$ lies on this line and $y=0$ gives $x=bcv$.
Finally, for $W=(x,0)$ we have
$$
(P(t)-A)\cdot(P(t)-W)=\frac{h(t-a)(tv-ax)}{(1+t^2)(1+a^2)}.
$$
Taking $W=A_2$ and $t=abc$ makes this zero. By symmetry $P(abc)$ belongs
to all three circles. $\square$
-/

namespace Bariz.Turkey.TST2024.P9

public structure Point where
  x : ℝ
  y : ℝ

@[expose] public def axis (x : ℝ) : Point := ⟨x, 0⟩

/-- The circumcircle has horizontal diameter from 0 to q + 1, with I = (q,0). -/
@[expose] public noncomputable def P (q t : ℝ) : Point :=
  ⟨(q + 1) * t ^ 2 / (1 + t ^ 2), (q + 1) * t / (1 + t ^ 2)⟩

@[expose] public def onLine (B C W : Point) :=
  ∃ t : ℝ, W.x = (1 - t) * B.x + t * C.x ∧ W.y = (1 - t) * B.y + t * C.y

@[expose] public def diameter (A B W : Point) :=
  (W.x - A.x) * (W.x - B.x) + (W.y - A.y) * (W.y - B.y) = 0

/-- The chord joining P(b), P(c). -/
@[expose] public def chord (q b c : ℝ) (W : Point) :=
  W.x + b * c * (q + 1 - W.x) = (b + c) * W.y

/-- The distance from I to the chord is the inradius r. -/
@[expose] public def tangent (q r b c : ℝ) :=
  (q + b * c) ^ 2 = r ^ 2 * (1 + b ^ 2) * (1 + c ^ 2)

/-- Use x-coordinates d,e,f for the three intersections with the horizontal axis.
The vector from I to X is normal to BC. -/
public structure Construction (q a b c e f : ℝ) (X A₁ : Point) (x : ℝ) : Prop where
  foot : chord q b c X
  normal : ∃ k : ℝ, X.x = q - (1 - b * c) * k ∧ X.y = (b + c) * k
  be : onLine (P q b) (axis e) A₁
  cf : onLine (P q c) (axis f) A₁
  meet : onLine X A₁ (axis x)

variable {q r a b c d e f x : ℝ} {X A₁ : Point}

/-- A linear equation holding at both endpoints holds on the entire line. -/
lemma along {U V W : Point} (h : onLine U V W) (l m n : ℝ)
    (u : l * U.x + m * (q + 1 - U.x) = n * U.y)
    (v : l * V.x + m * (q + 1 - V.x) = n * V.y) :
    l * W.x + m * (q + 1 - W.x) = n * W.y := by
  obtain ⟨t, hx, hy⟩ := h
  rw [hx, hy]
  linear_combination (1 - t) * u + t * v

lemma cevian {W : Point} (side : chord q a c (axis e)) (through : onLine (P q b) (axis e) W) :
    b * W.x + a * b * c * (q + 1 - W.x) = (b ^ 2 + a * c) * W.y := by
  apply along through
  · unfold P
    field_simp
    ring
  · unfold chord at side
    simp only [axis, mul_zero] at side ⊢
    linear_combination b * side

lemma first (ne : b ≠ c) (he : chord q c a (axis e)) (hf : chord q a b (axis f))
    (h : Construction q a b c e f X A₁ x) :
    a * A₁.x + -(a * b * c) * (q + 1 - A₁.x) = (b * c - a ^ 2) * A₁.y := by
  have B := cevian (a := a) (c := c) (by simpa [chord, mul_comm, add_comm] using he) h.be
  have C := cevian hf h.cf
  have sub : A₁.x = (b + c - a) * A₁.y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination B - C
  linear_combination (a + b) * sub - B

/-- Equal squared distances to two sides through A. -/
lemma bisector (ne : b ≠ c) (hf : tangent q r a b) (he : tangent q r c a) :
    -(b + c) * q ^ 2 + 2 * a * (1 - b * c) * q + a ^ 2 * (b + c) = 0 := by
  unfold tangent at hf he
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (1 + c ^ 2) * hf - (1 + b ^ 2) * he

lemma contact (bc : b ≠ c) (ca : c ≠ a) (ab : a ≠ b)
    (hd : tangent q r b c) (he : tangent q r c a) (hf : tangent q r a b)
    (h : Construction q a b c e f X A₁ x) :
    a * X.x + -(a * b * c) * (q + 1 - X.x) = (b * c - a ^ 2) * X.y := by
  have U := bisector bc hf he
  have V : q ^ 2 + 2 * q + a * b + b * c + c * a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ab.symm)
    linear_combination bisector ca hd hf - U
  obtain ⟨k, hx, hy⟩ := h.normal
  have foot := h.foot
  unfold chord at foot
  rw [hx, hy] at foot ⊢
  have N : 0 < (1 - b * c) ^ 2 + (b + c) ^ 2 := by
    rw [show (1 - b * c) ^ 2 + (b + c) ^ 2 = (1 + b ^ 2) * (1 + c ^ 2) by ring]
    positivity
  apply mul_left_cancel₀ N.ne'
  linear_combination (q + 2 - b * c) * U +
    ((q - b * c) * (b + c) - 2 * a * (1 - b * c)) * V +
    (a * (1 - (b * c) ^ 2) - (a ^ 2 - b * c) * (b + c)) * foot

lemma second (ha : a ≠ 0) (bc : b ≠ c) (ca : c ≠ a) (ab : a ≠ b)
    (hd : tangent q r b c) (he : tangent q r c a) (hf : tangent q r a b)
    (E : chord q c a (axis e)) (F : chord q a b (axis f))
    (h : Construction q a b c e f X A₁ x) :
    x = b * c * (q + 1 - x) := by
  have line := along h.meet _ _ _ (contact bc ca ab hd he hf h) (first bc E F h)
  simp only [axis, mul_zero] at line
  apply mul_left_cancel₀ ha
  linear_combination line

lemma right_angle (eq : x = b * c * (q + 1 - x)) :
    diameter (P q a) (axis x) (P q (a * b * c)) := by
  have dot (t : ℝ) :
      ((P q t).x - (P q a).x) * ((P q t).x - x) +
      ((P q t).y - (P q a).y) * (P q t).y =
      (q + 1) * (t - a) * (t * (q + 1 - x) - a * x) / ((1 + t ^ 2) * (1 + a ^ 2)) := by
    unfold P
    field_simp
    ring
  simp only [diameter, axis, sub_zero, dot]
  rw [show a * b * c * (q + 1 - x) - a * x = 0 by linear_combination -a * eq]
  simp

public theorem solution {Y Z B₁ C₁ : Point} {y z : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (bc : b ≠ c) (ca : c ≠ a) (ab : a ≠ b)
    (hd : tangent q r b c) (he : tangent q r c a) (hf : tangent q r a b)
    (D : chord q b c (axis d)) (E : chord q c a (axis e)) (F : chord q a b (axis f))
    (A : Construction q a b c e f X A₁ x)
    (B : Construction q b c a f d Y B₁ y)
    (C : Construction q c a b d e Z C₁ z) :
    ∃ M, diameter (P q a) (axis x) M ∧ diameter (P q b) (axis y) M ∧
      diameter (P q c) (axis z) M := by
  refine ⟨P q (a * b * c), right_angle (second ha bc ca ab hd he hf E F A), ?_, ?_⟩
  · rw [show a * b * c = b * c * a by ring]
    exact right_angle (second hb ca ab bc he hf hd F D B)
  · rw [show a * b * c = c * a * b by ring]
    exact right_angle (second hc ab bc ca hf hd he D E C)

end Bariz.Turkey.TST2024.P9
