module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2022, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800673p24671021)

## Restatement

Let the incircle of a triangle $ABC$ with incenter $I$ touch $BC,CA,AB$
at $D,E,F$, respectively. Drop perpendiculars from $A,B,C$ to a line
through $I$, with feet $X,Y,Z$. Prove that $DX,EY,FZ$ are concurrent.

## Solution

Take the incircle to be the unit circle with the given line as horizontal
axis. Choose the orientation so that $D,E,F$ occur counterclockwise.
We use half angles. For a unit vector $d=(u,v)$ write
$$
D=(u^2-v^2,2uv).
$$
Similarly let $e=(s,t)$ and $f=(a,b)$ give $E$ and $F$.
This parametrization includes the two ends of the horizontal diameter.

First observe that
$$
(d\cdot e)(e\cdot f)(f\cdot d)<0.
$$
Indeed, choose arguments of $D,E,F$ in increasing order within one turn.
Each successive gap is less than $180^\circ$ since $I$ lies inside
$DEF$. Thus among the three differences of the half angles, the two
successive ones are acute and the remaining one is obtuse. Changing the
sign of a half-angle vector does not affect the product.

The tangent equations $A\cdot E=A\cdot F=1$ give the abscissa of $X$,
$$
x=\frac{sa-tb}{sa+tb}.
$$
Consequently a point $(p,q)$ lies on $DX$ if
$$
uv\big((sa+tb)p-(sa-tb)\big)+(v^2sa-u^2tb)q=0.
$$
The other two equations follow by cyclic permutation.

To see the common solution, put
$$
H=usa,\quad J=vsa+uta+usb,\quad
L=vta+vsb+utb,\quad K=vtb.
$$
These symmetric sums give
$$
uv(sa+tb)=vH+uK,\qquad v^2sa-u^2tb=vJ-uL.
$$
So the equation of $DX$ reads
$$
v\big(H(p-1)+Jq\big)+u\big(K(p+1)-Lq\big)=0.
$$
It suffices to make both parentheses vanish, since $H,J,L,K$ are
symmetric. This gives the common point
$$
(p,q)=\left(\frac{HL-KJ}{HL+KJ},\frac{2HK}{HL+KJ}\right).
$$
The denominator is nonzero, for
$HL+KJ=(d\cdot e)(e\cdot f)(f\cdot d)-H^2-K^2<0$. $\square$
-/

namespace Bariz.Turkey.TST2022.P3

public abbrev Point := ℝ × ℝ

@[expose] public noncomputable def dot (d e : Point) := d.1 * e.1 + d.2 * e.2

@[expose] public noncomputable def det (d e : Point) := d.1 * e.2 - d.2 * e.1

/-- A unit half-angle vector parametrizes a point of contact. -/
@[expose] public noncomputable def contact (d : Point) : Point :=
  (d.1 ^ 2 - d.2 ^ 2, 2 * d.1 * d.2)

/-- Positive oriented area between two successive radii. -/
@[expose] public def Turn (d e : Point) := 0 < det (contact d) (contact e)

/-- The vertex A is the intersection of the two indicated tangents. -/
@[expose] public def Vertex (e f A : Point) :=
  dot A (contact e) = 1 ∧ dot A (contact f) = 1

/-- P lies on the line from D to (A.x,0), the foot from A to the x-axis. -/
@[expose] public def Through (D A P : Point) : Prop :=
  D.2 * (P.1 - A.1) + (A.1 - D.1) * P.2 = 0

variable {d e f A B C : Point}

private lemma turn_pos (h : Turn d e) : 0 < det d e * dot d e := by
  have eq : det (contact d) (contact e) = 2 * (det d e * dot d e) := by
    unfold det dot contact
    dsimp
    ring
  unfold Turn at h
  linarith

/-- The product of the three half-angle cosines is negative. -/
private lemma negative (hd : dot d d = 1) (de : Turn d e) (ef : Turn e f) (fd : Turn f d) :
    dot d e * dot e f * dot f d < 0 := by
  have a := turn_pos de
  have b := turn_pos ef
  have c := turn_pos fd
  have rel : det e f + dot d e * det f d + dot f d * det d e = 0 := by
    unfold dot det at *
    linear_combination -(e.1 * f.2 - e.2 * f.1) * hd
  have neg : dot d e * dot f d * det e f < 0 := by
    have eq : dot d e * dot f d * det e f +
        (dot d e) ^ 2 * (det f d * dot f d) + (dot f d) ^ 2 * (det d e * dot d e) = 0 := by
      linear_combination dot d e * dot f d * rel
    have u := mul_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul a.ne')) c
    have v := mul_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul c.ne')) a
    linarith
  apply neg_of_mul_neg_left _ (sq_nonneg (det e f))
  convert mul_neg_of_neg_of_pos neg b using 1
  ring

private lemma projected (he : dot e e = 1) (hf : dot f f = 1)
    (ef : Turn e f) (a : Vertex e f A) :
    dot e f * A.1 = e.1 * f.1 - e.2 * f.2 := by
  obtain ⟨s, t⟩ := a
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (left_ne_zero_of_mul (turn_pos ef).ne'))
  dsimp [dot, det, contact] at he hf s t ⊢
  linear_combination 2 * f.1 * f.2 * (s - he) - 2 * e.1 * e.2 * (t - hf)

private noncomputable def point (d e f : Point) : Point :=
  let H := d.1 * e.1 * f.1
  let J := d.2 * e.1 * f.1 + d.1 * e.2 * f.1 + d.1 * e.1 * f.2
  let L := d.2 * e.2 * f.1 + d.2 * e.1 * f.2 + d.1 * e.2 * f.2
  let K := d.2 * e.2 * f.2
  ((H * L - K * J) / (H * L + K * J), 2 * H * K / (H * L + K * J))

private lemma cyclic (d e f : Point) : point d e f = point e f d := by
  unfold point
  apply Prod.ext <;> dsimp <;> ring_nf

private lemma on_line (hd : dot d d = 1) (he : dot e e = 1) (hf : dot f f = 1)
    (de : Turn d e) (ef : Turn e f) (fd : Turn f d) (a : Vertex e f A) :
    Through (contact d) A (point d e f) := by
  let H := d.1 * e.1 * f.1
  let J := d.2 * e.1 * f.1 + d.1 * e.2 * f.1 + d.1 * e.1 * f.2
  let L := d.2 * e.2 * f.1 + d.2 * e.1 * f.2 + d.1 * e.2 * f.2
  let K := d.2 * e.2 * f.2
  have nz : H * L + K * J ≠ 0 := by
    have eq : H * L + K * J = dot d e * dot e f * dot f d - H ^ 2 - K ^ 2 := by
      unfold H J L K dot
      ring
    linarith [negative hd de ef fd, sq_nonneg H, sq_nonneg K]
  let P := point d e f
  have first : H * (P.1 - 1) + J * P.2 = 0 := by
    change H * ((H * L - K * J) / (H * L + K * J) - 1) + J * (2 * H * K / (H * L + K * J)) = 0
    field_simp
    ring
  have second : K * (P.1 + 1) - L * P.2 = 0 := by
    change K * ((H * L - K * J) / (H * L + K * J) + 1) - L * (2 * H * K / (H * L + K * J)) = 0
    field_simp
    ring
  have x := projected he hf ef a
  change Through (contact d) A P
  unfold Through
  apply mul_left_cancel₀ (right_ne_zero_of_mul (turn_pos ef).ne')
  dsimp [dot, contact] at x hd ⊢
  dsimp [H, J, L, K] at first second
  linear_combination 2 * d.2 * first + 2 * d.1 * second +
    (P.2 - 2 * d.1 * d.2) * x - (e.1 * f.1 - e.2 * f.2) * P.2 * hd

public theorem solution (hd : dot d d = 1) (he : dot e e = 1) (hf : dot f f = 1)
    (de : Turn d e) (ef : Turn e f) (fd : Turn f d)
    (a : Vertex e f A) (b : Vertex f d B) (c : Vertex d e C) :
    ∃ P : Point, Through (contact d) A P ∧ Through (contact e) B P ∧ Through (contact f) C P := by
  refine ⟨point d e f, on_line hd he hf de ef fd a, ?_, ?_⟩
  · rw [cyclic]
    exact on_line he hf hd ef fd de b
  · rw [cyclic, cyclic e f d]
    exact on_line hf hd he fd de ef c

end Bariz.Turkey.TST2022.P3
