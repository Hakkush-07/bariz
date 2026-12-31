module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2024, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3373538p31408041)

## Restatement

Three noncollinear points $A,B,C$ are marked in the plane. In each move,
Ege may mark the reflection of a marked point about another marked point
or the intersection of two nonparallel lines determined by four distinct
marked points. Given four distinct marked points $X,Y,Z,T$ that do not
form a parallelogram, Ege may also mark the center of the spiral similarity
taking $X$ to $Z$ and $Y$ to $T$.

Can Ege always mark the circumcenter of triangle $ABC$ in finitely many
moves? What about the incenter?

Proposed by Deniz Can Karaçelebi

## Solution

**Answer.** Yes for the circumcenter and no for the incenter.

**a)** Since all moves are preserved by similarities, take $A=0$, $B=1$ and
$C=z=u+iv$, where $v\ne0$.

We may draw a parallel to $XY$ through $P$. Indeed, reflecting $P$ about $X$
and then about $Y$ gives $P+2(Y-X)$. If two lines we want to intersect
share a marked endpoint, their intersection is already marked.

We may also mark the midpoint of $0$ and $a$, where $a$ is either $1$ or $z$.
Denote the other one by $b$. Reflecting $-a$ about $b$ gives $a+2b$. The
parallel to $0(a+2b)$ through $-b$ meets $0a$ at $a/2$.

Now use the spiral similarity taking $(0,z)$ to $(-z,1)$. The four points
are distinct and do not form a parallelogram. Its center is
$$
\frac{z(-z)-0\cdot 1}{z-0-(1+z)}=z^2.
$$
Since $z^2=2uz-|z|^2$, the horizontal through $z^2$ meets $0z$ at $2uz$.
The parallel to the line joining $1$ and $z$ through $2uz$ meets the real
axis at $2u$. Thus we have the two directions
$$
2z-2u=2iv,\qquad 2z^2-2uz=2ivz.
$$
Drawing the corresponding parallels through $1/2$ and $z/2$ gives the
perpendicular bisectors of $AB$ and $AC$, as desired.

**b)** Start with $0,1,i$. Every marked point has rational coordinates.
This is clear for reflections and intersections. For the spiral similarity
taking $(x,y)$ to $(s,t)$, the center is
$$
\frac{ys-xt}{y-x-(t-s)},
$$
so the same holds. But the incenter of this triangle is $(1+i)/(2+\sqrt2)$,
a contradiction. $\square$

## Formalization

Use complex coordinates in a frame with origin $A$ and unit vector $AB$.
The inductive definition of marked points permits only finite constructions.
The incenter is given by the usual side-length weighted average of the vertices.
-/

namespace Bariz.Turkey.Revenge2024.P2

noncomputable section

@[expose] public def cross (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

@[expose] public def Distinct (x y s t : ℂ) : Prop :=
  x ≠ y ∧ x ≠ s ∧ x ≠ t ∧ y ≠ s ∧ y ≠ t ∧ s ≠ t

/-- The permitted moves in the coordinates A = 0, B = 1, C = z. -/
public inductive Marked (z : ℂ) : ℂ → Prop
  | origin : Marked z 0
  | unit : Marked z 1
  | vertex : Marked z z
  | reflect {x y} : Marked z x → Marked z y → Marked z (2 * y - x)
  | spiral {x y s t} : Marked z x → Marked z y → Marked z s → Marked z t →
      Distinct x y s t → x + y ≠ s + t → x + s ≠ y + t → x + t ≠ y + s →
      Marked z ((y * s - x * t) / (y - x - (t - s)))
  | intersect {x y s t p} : Marked z x → Marked z y → Marked z s → Marked z t →
      Distinct x y s t → cross (y - x) (t - s) ≠ 0 →
      cross (p - x) (y - x) = 0 → cross (p - s) (t - s) = 0 → Marked z p

variable {x y s t p z : ℂ}

private lemma coordinate {u v : ℂ} (d : cross u v ≠ 0)
    (h : cross (p - x) u = 0) (k : cross (p - s) v = 0) :
    p = x + (↑(cross (s - x) v / cross u v) : ℂ) * u := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> field_simp
  · simp only [cross, Complex.sub_re, Complex.sub_im] at *
    linear_combination -v.re * h + u.re * k
  · simp only [cross, Complex.sub_re, Complex.sub_im] at *
    linear_combination -v.im * h + u.im * k

private lemma meet (mx : Marked z x) (my : Marked z y) (ms : Marked z s) (mt : Marked z t)
    (d : cross (y - x) (t - s) ≠ 0)
    (h : cross (p - x) (y - x) = 0) (k : cross (p - s) (t - s) = 0) : Marked z p := by
  have unique (r : ℂ) (a : cross (r - x) (y - x) = 0) (b : cross (r - s) (t - s) = 0) :
      p = r := (coordinate d h k).trans (coordinate d a b).symm
  have start (a b : ℂ) : cross (a - a) (b - a) = 0 := by simp [cross]
  have finish (a b : ℂ) : cross (b - a) (b - a) = 0 := by unfold cross; ring
  by_cases xs : x = s
  · rw [unique x (start x y) (by rw [xs]; exact start s t)]
    exact mx
  by_cases xt : x = t
  · rw [unique x (start x y) (by rw [xt]; exact finish s t)]
    exact mx
  by_cases ys : y = s
  · rw [unique y (finish x y) (by rw [ys]; exact start s t)]
    exact my
  by_cases yt : y = t
  · rw [unique y (finish x y) (by rw [yt]; exact finish s t)]
    exact my
  have xy : x ≠ y := by rintro rfl; simp [cross] at d
  have st : s ≠ t := by rintro rfl; simp [cross] at d
  exact .intersect mx my ms mt ⟨xy, xs, xt, ys, yt, st⟩ d h k

private lemma shift (mx : Marked z x) (ms : Marked z s) (mt : Marked z t) :
    Marked z (x + 2 * (t - s)) := by
  rw [show x + 2 * (t - s) = 2 * t - (2 * s - x) by ring]
  exact .reflect (.reflect mx ms) mt

private lemma parallels {a b c e : ℂ}
    (mx : Marked z x) (ma : Marked z a) (mb : Marked z b)
    (my : Marked z y) (mc : Marked z c) (me : Marked z e)
    (d : cross (b - a) (e - c) ≠ 0)
    (h : cross (p - x) (b - a) = 0) (k : cross (p - y) (e - c) = 0) : Marked z p := by
  apply meet mx (shift mx ma mb) my (shift my mc me)
  · rw [add_sub_cancel_left, add_sub_cancel_left,
      show ∀ u v, cross (2 * u) (2 * v) = 4 * cross u v by
        intro u v; simp [cross]; ring]
    exact mul_ne_zero (by norm_num) d
  · rw [add_sub_cancel_left]
    simp [cross] at h ⊢
    linarith
  · rw [add_sub_cancel_left]
    simp [cross] at k ⊢
    linarith

private lemma negative (mx : Marked z x) : Marked z (-x) := by
  simpa using Marked.reflect mx .origin

private lemma double (mx : Marked z x) : Marked z (2 * x) := by
  simpa using Marked.reflect .origin mx

private lemma midpoint (mx : Marked z x) (my : Marked z y) (d : cross x y ≠ 0) :
    Marked z (x / 2) := by
  apply parallels .origin .origin mx (negative my) .origin (.reflect (negative mx) my)
  · rw [sub_zero, sub_zero, sub_neg_eq_add,
      show cross x (2 * y + x) = 2 * cross x y by simp [cross]; ring]
    exact mul_ne_zero (by norm_num) d
  · simp [cross]
    ring
  · simp [cross]
    ring

private lemma square (hz : z.im ≠ 0) : Marked z (z ^ 2) := by
  have distinct : Distinct 0 z (-z) 1 := by
    unfold Distinct
    refine ⟨?_, ?_, zero_ne_one, ?_, ?_, ?_⟩ <;> intro he <;>
      have eq := congrArg Complex.im he <;> simp at eq <;> apply hz <;> linarith
  rw [show z ^ 2 = (z * -z - 0 * 1) / (z - 0 - (1 - -z)) by
    rw [show z - 0 - (1 - -z) = -1 by ring, div_neg, div_one]
    ring]
  apply Marked.spiral .origin .vertex (negative .vertex) .unit distinct
  · intro he
    have eq := congrArg Complex.im he
    simp at eq
    apply hz
    linarith
  · intro he
    have eq := congrArg Complex.im he
    simp at eq
    apply hz
    linarith
  · simp

private lemma projections (hz : z.im ≠ 0) :
    Marked z (2 * z.re * z) ∧ Marked z (2 * (z.re : ℂ)) := by
  have h : Marked z (2 * z.re * z) := by
    apply parallels (square hz) .origin .unit .origin .origin .vertex
    · simpa [cross] using hz
    · simp [cross, sq]
      ring
    · simp [cross]
      ring
  refine ⟨h, ?_⟩
  apply parallels h .unit .vertex .origin .origin .unit
  · simp [cross, hz]
  · simp [cross]
    ring
  · simp [cross]

private lemma circumcenter (hz : z.im ≠ 0) :
    ∃ o, Marked z o ∧ ‖o‖ = ‖o - 1‖ ∧ ‖o‖ = ‖o - z‖ := by
  obtain ⟨h, k⟩ := projections hz
  let o : ℂ := ⟨1 / 2, (z.re ^ 2 + z.im ^ 2 - z.re) / (2 * z.im)⟩
  have eq : 2 * z.im * o.im = z.re ^ 2 + z.im ^ 2 - z.re :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hz)
  have half : o.re = 1 / 2 := rfl
  refine ⟨o, ?_, ?_, ?_⟩
  · have d : cross 1 z ≠ 0 := by simpa [cross] using hz
    have d' : cross z 1 ≠ 0 := by simp [cross, hz]
    apply parallels (midpoint .unit .vertex d) k (double .vertex)
      (midpoint .vertex .unit d') h (double (square hz))
    · rw [show cross (2 * z - 2 * (z.re : ℂ)) (2 * z ^ 2 - 2 * z.re * z) =
          4 * z.im ^ 3 by simp [cross, sq]; ring]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hz)
    · simp [cross, half]
    · simp [cross, sq, half]
      linear_combination z.im * eq
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, half]
    ring
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, half]
    linarith

/-- Rational coordinates are preserved by every move. -/
private def rationals := (algebraMap ℚ ℝ).fieldRange

private def RationalPoint (x : ℂ) : Prop := x.re ∈ rationals ∧ x.im ∈ rationals

private lemma RationalPoint.sub (a : RationalPoint x) (b : RationalPoint y) :
    RationalPoint (x - y) :=
  ⟨rationals.sub_mem a.1 b.1, rationals.sub_mem a.2 b.2⟩

private lemma RationalPoint.mul (a : RationalPoint x) (b : RationalPoint y) :
    RationalPoint (x * y) := by
  rw [RationalPoint, Complex.mul_re, Complex.mul_im]
  exact ⟨rationals.sub_mem (rationals.mul_mem a.1 b.1) (rationals.mul_mem a.2 b.2),
   rationals.add_mem (rationals.mul_mem a.1 b.2) (rationals.mul_mem a.2 b.1)⟩

private lemma RationalPoint.div (a : RationalPoint x) (b : RationalPoint y) :
    RationalPoint (x / y) := by
  have n : Complex.normSq y ∈ rationals := rationals.add_mem
    (rationals.mul_mem b.1 b.1) (rationals.mul_mem b.2 b.2)
  rw [div_eq_mul_inv]
  apply a.mul
  rw [RationalPoint, Complex.inv_re, Complex.inv_im]
  exact ⟨rationals.div_mem b.1 n, rationals.div_mem (rationals.neg_mem b.2) n⟩

private lemma rat_cross (a : RationalPoint x) (b : RationalPoint y) :
    cross x y ∈ rationals := rationals.sub_mem (rationals.mul_mem a.1 b.2)
      (rationals.mul_mem a.2 b.1)

private lemma invariant (m : Marked Complex.I p) : RationalPoint p := by
  induction m with
  | origin => simp [RationalPoint]
  | unit => simp [RationalPoint]
  | vertex => simp [RationalPoint]
  | reflect _ _ a b =>
    have two : RationalPoint 2 := by simp [RationalPoint]
    exact (two.mul b).sub a
  | spiral _ _ _ _ _ _ _ _ a b c d =>
    exact ((b.mul c).sub (a.mul d)).div ((b.sub a).sub (d.sub c))
  | intersect _ _ _ _ _ det h k a b c d =>
    rw [coordinate det h k]
    have r := rationals.div_mem (rat_cross (c.sub a) (d.sub c))
      (rat_cross (b.sub a) (d.sub c))
    have cast {v : ℝ} (hv : v ∈ rationals) : RationalPoint (v : ℂ) :=
      ⟨hv, rationals.zero_mem⟩
    have w := (cast r).mul (b.sub a)
    exact ⟨rationals.add_mem a.1 w.1, rationals.add_mem a.2 w.2⟩

@[expose] public def incenter (z : ℂ) : ℂ :=
  (↑‖z‖ + z) / ↑(1 + ‖z‖ + ‖1 - z‖)

private lemma impossible : ¬ Marked Complex.I (incenter Complex.I) := by
  intro m
  have h := (invariant m).1
  have norm : ‖1 - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply]
  rw [incenter, norm, Complex.norm_I, one_add_one_eq_two] at h
  have e : ((1 : ℂ) + Complex.I) / ↑((2 : ℝ) + Real.sqrt 2) =
      (1 + Complex.I) * ↑((2 + Real.sqrt 2)⁻¹) := by
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [Complex.ofReal_one, e] at h
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, one_mul] at h
  have h' := rationals.inv_mem h
  rw [inv_inv] at h'
  have irr := rationals.sub_mem h' (show (2 : ℝ) ∈ rationals by simp)
  rw [add_sub_cancel_left] at irr
  exact irrational_sqrt_two irr

public theorem solution :
    (∀ z : ℂ, z.im ≠ 0 → ∃ o, Marked z o ∧ ‖o‖ = ‖o - 1‖ ∧ ‖o‖ = ‖o - z‖) ∧
      ¬ (∀ z : ℂ, z.im ≠ 0 → Marked z (incenter z)) :=
  ⟨fun _ hz => circumcenter hz, fun h => impossible (h Complex.I (by simp))⟩

end

end Bariz.Turkey.Revenge2024.P2
