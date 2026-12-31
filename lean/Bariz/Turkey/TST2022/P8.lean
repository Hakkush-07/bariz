module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2022, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800678p24671067)

## Restatement

In a triangle $ABC$ with $AB<BC<CA$, let $I$ be the incenter and
$H_A,H_B,H_C$ the orthocenters of $IBC,ICA,IAB$, respectively.
The line $H_BH_C$ meets $BC$ at $K_A$, and the perpendicular to
$H_BH_C$ through $I$ meets $BC$ at $L_A$. Define $K_B,L_B,K_C,L_C$
cyclically. Prove that
$$
K_AL_A=K_BL_B+K_CL_C.
$$

## Solution

We have restored the cyclic subscripts in the archived statement.

Let $D,E,F$ be the points of tangency of the incircle with $BC,CA,AB$
and $M_A,M_B,M_C$ the midpoints of these sides. We claim that $H_BH_C$
is the polar of $M_A$ with respect to the incircle.

Take the inradius to be $1$, and denote the tangent lengths from
$A,B,C$ by $a,b,c$. Put $I=(0,1)$, $B=(-b,0)$, $C=(c,0)$ and
$A=(u,v)$. The tangents from $C$ are $y=0$ and
$2c(x-c)+(c^2-1)y=0$, as is seen by taking the distance to $I$.
Similarly the second tangent from $B$ is $-2b(x+b)+(b^2-1)y=0$.
Solving for $A$ gives
$$
(1-bc)u=c-b,\qquad (bc-1)v=2bc.
$$
If $H_B=(x,y)$, then $IH_B\perp AC$ and $AH_B\perp IC$, so
$$
(c^2-1)x=2c(y-1),\qquad y-v=c(x-u).
$$
Eliminating $y$ gives $(1+c^2)x=2c(1-v+cu)$. Substituting the
coordinates of $A$ gives $(1-bc)x=2c$, and hence $2y=(c-b)x$.

By symmetry $H_C$ lies on the same line. Its equation is
$\overrightarrow{IM_A}\cdot\overrightarrow{IP}=1$ for $P=(x,y)$,
so this is precisely the polar of $M_A$. In particular it passes
through $D$ and is perpendicular to $IM_A$. Thus $K_A=D$ and $L_A=M_A$.

Finally $a+b<b+c<c+a$ gives $b<a<c$. Applying the same argument
cyclically,
$$
K_AL_A=\frac{c-b}2=\frac{c-a}2+\frac{a-b}2=K_BL_B+K_CL_C.
\quad\square
$$
-/

namespace Bariz.Turkey.TST2022.P8

/-- Work at unit inradius. B=(−b,0), C=(c,0), I=(0,1), A=(u,v).
The equations are those of the second tangents from B and C. -/
@[expose] public def Sides (b c u v : ℝ) : Prop :=
  -2 * b * (u + b) + (b ^ 2 - 1) * v = 0 ∧
    2 * c * (u - c) + (c ^ 2 - 1) * v = 0

/-- H=(x,y) is the orthocenter of ICA if IH ⟂ AC and AH ⟂ IC. -/
@[expose] public def Ortho (c u v x y : ℝ) : Prop :=
  (c ^ 2 - 1) * x = 2 * c * (y - 1) ∧ y - v = c * (x - u)

/-- H_B=(x,y), H_C=(z,w), K_A=(k,0), L_A=(l,0). Reflecting the
horizontal coordinate interchanges the roles of B and C. -/
@[expose] public def Frame (b c k l : ℝ) : Prop :=
  ∃ u v x y z w : ℝ, Sides b c u v ∧ Ortho c u v x y ∧ Ortho b (-u) v (-z) w ∧
    (k - x) * (w - y) = -y * (z - x) ∧ l * (z - x) = w - y

variable {a b c u v x y k l : ℝ}

private lemma polar (hb : 0 < b) (hc : 0 < c) (s : Sides b c u v)
    (h : Ortho c u v x y) : (1 - b * c) * x = 2 * c ∧ 2 * y = (c - b) * x := by
  obtain ⟨left, right⟩ := s
  obtain ⟨ih, ah⟩ := h
  have ux : (1 - b * c) * u = c - b := by
    apply mul_left_cancel₀ (show 2 * (b + c) ≠ 0 by positivity)
    linear_combination (c ^ 2 - 1) * left - (b ^ 2 - 1) * right
  have vy : (b * c - 1) * v = 2 * b * c := by
    apply mul_left_cancel₀ (add_pos hb hc).ne'
    linear_combination c * left + b * right
  have xx : (1 - b * c) * x = 2 * c := by
    apply mul_left_cancel₀ (show 1 + c ^ 2 ≠ 0 by positivity)
    linear_combination -(1 - b * c) * (ih + 2 * c * ah) + 2 * c * (vy + c * ux)
  refine ⟨xx, ?_⟩
  apply mul_left_cancel₀ hc.ne'
  linear_combination -ih - xx

/-- The two intersections on BC are the point of tangency and the midpoint. -/
public theorem intersections (hb : 0 < b) (hc : 0 < c) (ne : b ≠ c)
    (f : Frame b c k l) : k = 0 ∧ 2 * l = c - b := by
  obtain ⟨u, v, x, y, z, w, s, h, h', meet, perp⟩ := f
  obtain ⟨xx, yy⟩ := polar hb hc s h
  have flip : Sides c b (-u) v := by
    exact ⟨by linear_combination s.2, by linear_combination s.1⟩
  obtain ⟨zz, ww⟩ := polar hc hb flip h'
  have diff : z - x ≠ 0 := by
    intro e
    have eq : (1 - b * c) * (z - x) = -2 * (b + c) := by linear_combination -xx - zz
    rw [e, mul_zero] at eq
    linarith
  have dir : 2 * (w - y) = (c - b) * (z - x) := by linear_combination ww - yy
  have slope : w - y ≠ 0 := by
    intro e
    rw [e, mul_zero] at dir
    exact (mul_ne_zero (sub_ne_zero.mpr ne.symm) diff) dir.symm
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero two_ne_zero slope)
    linear_combination 2 * meet + x * dir - (z - x) * yy
  · apply mul_right_cancel₀ diff
    linear_combination 2 * perp + dir

public theorem solution {ka la kb lb kc lc : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (first : a + b < b + c) (second : b + c < c + a)
    (A : Frame b c ka la) (B : Frame c a kb lb) (C : Frame a b kc lc) :
    |ka - la| = |kb - lb| + |kc - lc| := by
  obtain ⟨rfl, hla⟩ := intersections hb hc (by linarith) A
  obtain ⟨rfl, hlb⟩ := intersections hc ha (by linarith) B
  obtain ⟨rfl, hlc⟩ := intersections ha hb (by linarith) C
  rw [abs_of_neg (show 0 - la < 0 by linarith), abs_of_pos (show 0 < 0 - lb by linarith),
    abs_of_pos (show 0 < 0 - lc by linarith)]
  linarith

end Bariz.Turkey.TST2022.P8
