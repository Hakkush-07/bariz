module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2006, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h127270p722411)

## Restatement

Let the incircle of a nonright triangle $ABC$ touch $BC,CA,AB$ at
$N_A,N_B,N_C$ respectively. Let $H_A,H_B,H_C$ be the corresponding
feet of the altitudes to the side lines. Let $I_A$ be the incenter of
$AH_CH_B$, and define $I_B,I_C$ similarly. Prove that the six sides of
$I_AN_BI_CN_AI_BN_C$ are equal.

## Solution

In fact all six lengths are equal to the inradius $r$ of $ABC$.
Let $I$ be the incenter and take $A$ as origin. Put $c=\cos A$.
Reflecting in the angle bisector at $A$ and then multiplying by $c$
takes $B$ to $H_B$ and $C$ to $H_C$. This similarity takes $I$ to
$I_A=cI$, since $I$ lies on the angle bisector.

Write $d=AN_B=AN_C$. We have
$$
c=\frac{d^2-r^2}{d^2+r^2},\qquad
I_AN_C^2=(1-c)^2d^2+c^2r^2=r^2.
$$
The same holds for $I_AN_B$, and the other four equalities follow
cyclically. $\square$

## Formalization

Use local coordinates with the vertex at the origin and adjacent
unit vectors $(1,0)$ and $(c,s)$. For adjacent side lengths $u,v$,
the feet are $(uc^2,ucs)$ and $(vc,0)$. The opposite side lengths
of the smaller triangle are proportional to those of the original.
We use the side-weighted formula for its incenter and the area formula
for the inradius.
-/

namespace Bariz.Turkey.MO2006.P5

public structure Corner where
  a : ℝ
  u : ℝ
  v : ℝ
  c : ℝ
  s : ℝ
  per : 0 < a + u + v
  unit : c ^ 2 + s ^ 2 = 1
  cosine : a ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * c

namespace Corner

variable (T : Corner)

@[expose] public def HasRadius (r : ℝ) := (T.a + T.u + T.v) * r = T.u * T.v * T.s

@[expose] public noncomputable def x :=
  (T.v * (T.u * T.c ^ 2) + T.u * (T.v * T.c)) / (T.a + T.u + T.v)

@[expose] public noncomputable def y :=
  T.v * (T.u * T.c * T.s) / (T.a + T.u + T.v)

@[expose] public noncomputable def d := (T.u + T.v - T.a) / 2

@[expose] public def Sides (r : ℝ) :=
  (T.x - T.d) ^ 2 + T.y ^ 2 = r ^ 2 ∧
  (T.x - T.c * T.d) ^ 2 + (T.y - T.s * T.d) ^ 2 = r ^ 2

private lemma corner {r : ℝ} (h : T.HasRadius r) : T.Sides r := by
  have hn := T.per.ne'
  have hd : (T.a + T.u + T.v) * T.d = T.u * T.v * (1 + T.c) := by
    unfold d
    linear_combination -T.cosine / 2
  unfold HasRadius at h
  have hx : T.x = T.c * T.d := by
    apply (div_eq_iff hn).mpr
    linear_combination -T.c * hd
  have hy : T.y = T.c * r := by
    apply (div_eq_iff hn).mpr
    linear_combination -T.c * h
  have eq : (1 - T.c) * T.d = T.s * r := by
    apply mul_left_cancel₀ hn
    linear_combination (1 - T.c) * hd - T.s * h - T.u * T.v * T.unit
  unfold Sides
  rw [hx, hy]
  constructor
  · linear_combination (T.d - T.c * T.d + T.s * r) * eq + r ^ 2 * T.unit
  · have e : T.s * T.d = (1 + T.c) * r := by
      apply mul_left_cancel₀ hn
      linear_combination T.s * hd - (1 + T.c) * h
    rw [e]
    ring

end Corner

public theorem solution {r : ℝ} {A B C : Corner}
    (ha : A.HasRadius r) (hb : B.HasRadius r) (hc : C.HasRadius r) :
    A.Sides r ∧ B.Sides r ∧ C.Sides r :=
  ⟨A.corner ha, B.corner hb, C.corner hc⟩

end Bariz.Turkey.MO2006.P5
