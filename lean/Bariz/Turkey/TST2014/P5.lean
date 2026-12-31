module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2014, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580326p3426184)

## Restatement

A circle with center $P$ meets each side of triangle $ABC$ in two
distinct points, denoted by $A_1,A_2$ on $BC$, $B_1,B_2$ on $CA$ and
$C_1,C_2$ on $AB$. Let $A',B',C'$ be the circumcenters of $PA_1A_2$,
$PB_1B_2$, $PC_1C_2$, respectively. Assuming the indicated lines are
defined, prove that $AA',BB',CC'$ are concurrent or all parallel.

## Solution

Put $P$ at the origin, and let $2k$ be the squared radius of the circle.
For $X=A_1,A_2$, we have $|X-A'|^2=|A'|^2$, hence $A'\cdot X=k$.
This linear equation therefore holds on the whole line $BC$.
In particular $A'\cdot B=A'\cdot C=k$, and similarly for $B',C'$.

Set $f_A(X)=A'\cdot X-k$ and $p=A'\cdot B'-k$, $q=B'\cdot C'-k$,
$r=C'\cdot A'-k$. Define $f_B,f_C$ cyclically. The equation of $AA'$ is
$$
r f_B(X)=p f_C(X).
$$
Indeed, both sides vanish at $A$ and equal $rp$ at $A'$. Also $p,r$
cannot both vanish, since then $A'$ would be the intersection $A$ of
$CA,AB$. The equations for the three lines are thus
$$
r f_B(X)=p f_C(X),\qquad p f_C(X)=q f_A(X),\qquad q f_A(X)=r f_B(X).
$$
The intersection of any two distinct nonparallel lines therefore lies
on the third. If no two meet in a unique point, they are all parallel.

For an example of the parallel case, take the unit circle and
$$
A=(1,1/10),\quad B=(39/80,-2),\quad C=(840/1639,3280/1639).
$$
All three vertices lie outside the circle, while
$(9A+B)/10$, $(B+C)/2$ and $(C+19A)/20$ lie inside.
Thus each side cuts the circle twice. For each pair of vertices $U,V$,
direct substitution gives
$U_xV_x-U_yV_y/16=1/2$, so $U'=(U_x,-U_y/16)$ for each vertex $U$.
The three lines are vertical. $\square$
-/

namespace Bariz.Turkey.TST2014.P5

public abbrev Point := ℝ × ℝ

@[expose] public def dot (A B : Point) := A.1 * B.1 + A.2 * B.2
@[expose] public def det (A B : Point) := A.1 * B.2 - A.2 * B.1

@[expose] public def along (A B : Point) (t : ℝ) : Point :=
  (A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2))

/-- X lies on the circle centered at the origin and on the circle
through the origin centered at U. -/
@[expose] public def Hit (k : ℝ) (U X : Point) : Prop :=
  dot X X = 2 * k ∧ dot (X - U) (X - U) = dot U U

/-- Two distinct points of the line BC give the circumcenter U. -/
@[expose] public def Chord (k : ℝ) (B C U : Point) : Prop :=
  ∃ s t : ℝ, s ≠ t ∧ Hit k U (along B C s) ∧ Hit k U (along B C t)

variable {k : ℝ} {A B C U V W X : Point}

private lemma polarPoint (h : Hit k U X) : dot U X = k := by
  obtain ⟨h₁, h₂⟩ := h
  dsimp [dot] at *
  linear_combination (h₁ - h₂) / 2

private lemma polar (h : Chord k B C U) : dot U B = k ∧ dot U C = k := by
  obtain ⟨s, t, ne, h₁, h₂⟩ := h
  have a := polarPoint h₁
  have b := polarPoint h₂
  dsimp [dot, along] at a b ⊢
  constructor <;> apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  · linear_combination s * b - t * a
  · linear_combination (1 - t) * a - (1 - s) * b

private lemma independent (hk : 0 < k) (tri : det (B - A) (C - A) ≠ 0)
    (uB : dot U B = k) (uC : dot U C = k) (vC : dot V C = k)
    (vA : dot V A = k) : det U V ≠ 0 := by
  intro h
  have uA : dot U A = k := by
    apply mul_left_cancel₀ hk.ne'
    unfold dot det at *
    linear_combination (A.1 * C.2 - A.2 * C.1) * h -
      (U.1 * A.1 + U.2 * A.2) * vC + (V.1 * A.1 + V.2 * A.2) * uC + k * vA
  apply tri
  apply mul_left_cancel₀ hk.ne'
  dsimp [dot, det] at *
  linear_combination (B.1 * C.2 - B.2 * C.1) * -uA +
    (C.1 * A.2 - C.2 * A.1) * -uB + (A.1 * B.2 - A.2 * B.1) * -uC

/-- t=1 tests whether X lies on AU. For t=0 we test a parallel direction. -/
private def test (A U X : Point) (t : ℝ) :=
  det (X.1 - t * A.1, X.2 - t * A.2) (U - A)

private lemma equation (X : Point) (t : ℝ) (hV : dot V A = k) (hW : dot W A = k) :
    det V W * test A U X t =
      (dot V X - t * k) * (dot W U - k) - (dot W X - t * k) * (dot V U - k) := by
  have e : det V W * test A U X t =
      (dot V X - t * dot V A) * (dot W U - dot W A) -
        (dot W X - t * dot W A) * (dot V U - dot V A) := by
    dsimp [dot, det, test]
    ring
  rw [hV, hW] at e
  exact e

private lemma third (hU : Chord k B C U) (hV : Chord k C A V) (hW : Chord k A B W)
    (uv : det U V ≠ 0) {t : ℝ} (h₁ : test A U X t = 0) (h₂ : test B V X t = 0) :
    test C W X t = 0 := by
  obtain ⟨uB, uC⟩ := polar hU
  obtain ⟨vC, vA⟩ := polar hV
  obtain ⟨wA, wB⟩ := polar hW
  have a := equation (U := U) X t vA wA
  have b := equation (U := V) X t wB uB
  have c := equation (U := W) X t uC vC
  rw [h₁, mul_zero] at a
  rw [h₂, mul_zero] at b
  apply mul_left_cancel₀ uv
  unfold dot at a b c
  linear_combination a + b + c

/-- U,V,W denote A′,B′,C′. The first alternative gives an actual common
point and the second a common nonzero direction. -/
public theorem solution (hk : 0 < k) (tri : det (B - A) (C - A) ≠ 0) (hA : U ≠ A)
    (hU : Chord k B C U) (hV : Chord k C A V) (hW : Chord k A B W) :
    (∃ X : Point, det (X - A) (U - A) = 0 ∧ det (X - B) (V - B) = 0 ∧
      det (X - C) (W - C) = 0) ∨
    (∃ D : Point, D ≠ 0 ∧ det D (U - A) = 0 ∧ det D (V - B) = 0 ∧ det D (W - C) = 0) := by
  have uv := independent hk tri (polar hU).1 (polar hU).2 (polar hV).1 (polar hV).2
  by_cases h : det (U - A) (V - B) = 0
  · have ha : det (U - A) (U - A) = 0 := by unfold det; ring
    right
    refine ⟨U - A, sub_ne_zero.mpr hA, ha, h, ?_⟩
    have hc := third hU hV hW uv (X := U - A) (t := 0)
    simp only [test, zero_mul, sub_zero] at hc
    exact hc ha h
  · let s := -det (A - B) (V - B) / det (U - A) (V - B)
    let X := along A U s
    have ha : det (X - A) (U - A) = 0 := by dsimp [X, along, det]; ring
    have hb : det (X - B) (V - B) = 0 := by
      have e : s * det (U - A) (V - B) = -det (A - B) (V - B) := div_mul_cancel₀ _ h
      dsimp [X, along, det] at *
      linear_combination e
    left
    refine ⟨X, ha, hb, ?_⟩
    have hc := third hU hV hW uv (X := X) (t := 1)
    simp only [test, one_mul] at hc
    exact hc ha hb

/-- Here both intersections must lie strictly inside the side. -/
@[expose] public def CutsSide (B C U : Point) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
    Hit (1 / 2) U (along B C s) ∧ Hit (1 / 2) U (along B C t)

private lemma cuts {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hB : 1 < dot B B) (hC : 1 < dot C C)
    (inside : dot (along B C r) (along B C r) < 1)
    (b : dot U B = 1 / 2) (c : dot U C = 1 / 2) : CutsSide B C U := by
  let f (s : ℝ) := dot (along B C s) (along B C s)
  have cont : Continuous f := by unfold f dot along; dsimp; continuity
  have zero : 1 < f 0 := by simpa [f, along, dot] using hB
  have one : 1 < f 1 := by simpa [f, along, dot] using hC
  obtain ⟨s, ⟨hs, hsr⟩, h₁⟩ := intermediate_value_Ioo' hr.le cont.continuousOn
    (show (1 : ℝ) ∈ Set.Ioo (f r) (f 0) from ⟨inside, zero⟩)
  obtain ⟨t, ⟨hrt, ht⟩, h₂⟩ := intermediate_value_Ioo hr'.le cont.continuousOn
    (show (1 : ℝ) ∈ Set.Ioo (f r) (f 1) from ⟨inside, one⟩)
  have hit (z : ℝ) (hz : f z = 1) : Hit (1 / 2) U (along B C z) := by
    constructor
    · change f z = _
      rw [hz]
      norm_num
    · dsimp [f, dot, along] at b c hz ⊢
      linear_combination hz - 2 * ((1 - z) * b + z * c)
  exact ⟨s, t, hs, hsr.trans hrt, ht, hit s h₁, hit t h₂⟩

/-- The parallel alternative is necessary even when all six intersections
are interior points of the sides. -/
public theorem parallelExample :
    ∃ A B C U V W : Point, det (B - A) (C - A) ≠ 0 ∧ U ≠ A ∧ V ≠ B ∧ W ≠ C ∧
      CutsSide B C U ∧ CutsSide C A V ∧ CutsSide A B W ∧
      ¬∃ X : Point, det (X - A) (U - A) = 0 ∧ det (X - B) (V - B) = 0 ∧
        det (X - C) (W - C) = 0 := by
  let A : Point := (1, 1 / 10)
  let B : Point := (39 / 80, -2)
  let C : Point := (840 / 1639, 3280 / 1639)
  let center (X : Point) : Point := (X.1, -X.2 / 16)
  refine ⟨A, B, C, center A, center B, center C, ?_, ?_, ?_, ?_,
    cuts (r := 1 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    cuts (r := 19 / 20) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    cuts (r := 1 / 10) ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · norm_num [det, A, B, C]
  · exact fun h => (by norm_num [A, center] : (center A).2 ≠ A.2) (congrArg Prod.snd h)
  · exact fun h => (by norm_num [B, center] : (center B).2 ≠ B.2) (congrArg Prod.snd h)
  · exact fun h => (by norm_num [C, center] : (center C).2 ≠ C.2) (congrArg Prod.snd h)
  all_goals norm_num [det, dot, along, center, A, B, C]
  intro X h₁ h₂
  linarith

end Bariz.Turkey.TST2014.P5
