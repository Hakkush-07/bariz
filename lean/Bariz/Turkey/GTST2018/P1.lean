module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2018, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1588914p9840730)

## Restatement

Let $ABCD$ be a cyclic quadrilateral with $AD\not\parallel BC$. Let $E$
lie inside its circumcircle so that $DE$ meets the interior of segment
$AB$ at $F$ between $D$ and $E$. The tangent to $(AEF)$ at $E$ contains
a point $G$ inside $ABCD$. Suppose that
$$
\angle GAD=\angle BAE,\qquad
\angle GCB+\angle GAB=\angle EAD+\angle AGD+\angle ABE.
$$
Prove that $BC,AD,EG$ are concurrent.

## Solution

Take directed angles modulo $180^\circ$, orienting $ABCD$ counterclockwise.
By the tangent-chord theorem,
$$
\angle(EG,ED)=\angle(AE,AB)=\angle(AG,AD).
$$
Thus $A,D,G,E$ are concyclic. In particular,
$\angle(GD,AD)=\angle(GE,AE)$.

Writing the second condition with directed angles gives
$$
\angle(CG,CB)+\angle(AB,AG)
=\angle(AE,AD)+\angle(GD,GA)+\angle(BA,BE).
$$
Canceling the common directions, we find
$$
\angle(CG,CB)
=\angle(AE,BE)+\angle(GD,AD)=\angle(GE,BE).
$$
It follows that $B,C,G,E$ are concyclic as well. Now $AD,BC,EG$ are the
three radical axes of $(ABCD),(ADGE),(BCGE)$, so they are concurrent.
$\square$

## Formalization

Take $AD\cap BC$ as the complex origin. Write $s(XY)=\overline{X-Y}/(X-Y)$.
A directed angle from one line to another is encoded by the ratio of
their $s$ values. For the original circle with power function $p$, a circle
through $A,D$ has equation $p(z)=k(\bar z-s(AD)z)$. We prove this test
for cyclicity in both directions and use it for both pairs of vertices.
-/

namespace Bariz.Turkey.GTST2018.P1

open scoped ComplexConjugate

/-- Direction of a line, independent of the order of its endpoints. -/
@[expose] public noncomputable def dir (a b : ℂ) : ℂ := (conj a - conj b) / (a - b)

/-- Power with respect to the circle with center o and squared radius r. -/
@[expose] public noncomputable def power (o r z : ℂ) : ℂ := (z - o) * (conj z - conj o) - r

private lemma dir_ne {a b : ℂ} (h : a ≠ b) : dir a b ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (by
    intro e
    apply h
    simpa using congrArg (fun z : ℂ => conj z) e)) (sub_ne_zero.mpr h)

private lemma swap (a b : ℂ) : dir a b = dir b a := by
  unfold dir
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

private lemma test {a d e g o r : ℂ} (had : a ≠ d) (hae : a ≠ e)
    (hgd : g ≠ d) (heg : e ≠ g) (pa : power o r a = 0) (pd : power o r d = 0)
    (ha : conj a = dir a d * a) (hd : conj d = dir a d * d) :
    dir a e * dir g d = dir a d * dir e g ↔
      power o r g * (conj e - dir a d * e) = power o r e * (conj g - dir a d * g) := by
  let w := dir a d
  let j (z : ℂ) := (z - a) * (conj z - conj d)
  let l (z : ℂ) := conj z - w * z
  change conj a = w * a at ha
  change conj d = w * d at hd
  have expand (z : ℂ) : power o r z = j z + (a - o) * l z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr had)
    unfold power at pa pd ⊢
    dsimp [j, l]
    rw [ha] at pa
    rw [hd] at pd ⊢
    linear_combination (z - d) * pa + (a - z) * pd
  have h : (dir a e * dir g d - w * dir e g) * ((a - e) * (g - d) * (e - g)) =
      power o r g * l e - power o r e * l g := by
    rw [expand g, expand e]
    dsimp [dir, j, l]
    field_simp [sub_ne_zero.mpr hae, sub_ne_zero.mpr hgd, sub_ne_zero.mpr heg]
    rw [ha, hd]
    ring
  have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hae) (sub_ne_zero.mpr hgd))
    (sub_ne_zero.mpr heg)
  change dir a e * dir g d = w * dir e g ↔ power o r g * l e = power o r e * l g
  rw [← sub_eq_zero, ← sub_eq_zero (a := power o r g * l e), ← h, mul_eq_zero]
  simp [hn]

/-- F has been eliminated using AF = AB and EF = ED as lines. The two
angle conditions are written as products of directions after cancellation. -/
public structure Figure (a b c d e g o r : ℂ) : Prop where
  ad : a ≠ d
  bc : b ≠ c
  ab : a ≠ b
  ae : a ≠ e
  ag : a ≠ g
  be : b ≠ e
  ed : e ≠ d
  gc : g ≠ c
  gd : g ≠ d
  eg : e ≠ g
  distinct : dir a d ≠ dir b c
  onA : power o r a = 0
  onB : power o r b = 0
  onC : power o r c = 0
  onD : power o r d = 0
  inside : power o r e ≠ 0
  lineA : conj a = dir a d * a
  lineD : conj d = dir a d * d
  lineB : conj b = dir b c * b
  lineC : conj c = dir b c * c
  tangent : dir e g * dir a b = dir a e * dir e d
  first : dir a d * dir a e = dir a g * dir a b
  second : dir b c * dir a e * dir g d = dir g c * dir a d * dir b e

/-- Collinearity of the origin with E and G. -/
public theorem solution {a b c d e g o r : ℂ} (f : Figure a b c d e g o r) :
    e * conj g = g * conj e := by
  have h₁ : dir a g * dir e d = dir a d * dir g e := by
    rw [swap g e]
    apply mul_left_cancel₀ (dir_ne f.ab)
    linear_combination -dir a d * f.tangent - dir e d * f.first
  have ad := ((test f.ad f.ag f.ed f.eg.symm f.onA f.onD f.lineA f.lineD).mp h₁).symm
  have h₂ := (test f.ad f.ae f.gd f.eg f.onA f.onD f.lineA f.lineD).mpr ad
  have h₃ : dir b e * dir g c = dir b c * dir e g := by
    apply mul_left_cancel₀ (dir_ne f.ad)
    linear_combination dir b c * h₂ - f.second
  have bc := (test f.bc f.be f.gc f.eg f.onB f.onC f.lineB f.lineC).mp h₃
  apply mul_left_cancel₀ (mul_ne_zero f.inside (sub_ne_zero.mpr f.distinct))
  linear_combination (conj e - dir a d * e) * bc - (conj e - dir b c * e) * ad

end Bariz.Turkey.GTST2018.P1
