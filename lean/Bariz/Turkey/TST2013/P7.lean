module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2013, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527838p2999859)

## Restatement

The diagonals of a convex quadrilateral $ABCD$ meet at $E$, and
$\angle EDC=\angle DEC=\angle BAD$. A point $F$ on $BC$ satisfies
$$
\angle BAF+\angle EBF=\angle BFE.
$$
Prove that $A,B,F,D$ are concyclic.

## Solution

Set $E=(0,0)$, $A=(-a,0)$, $C=(1,0)$, $D=(u,v)$ and $B=(-tu,-tv)$,
where $a,t,v>0$. Since $CD=CE$, we have $u^2+v^2=2u$. Comparing
cotangents of $\angle BAD$ and $\angle DEC$ gives
$$
a^2=2ut(a+1).
$$
It follows that $CD$ is tangent to the circle through $A,B,D$.
Indeed, the equation of the circle tangent to $CD$ at $D$ through $B$
in coordinates relative to $C$ is
$$
X^2+Y^2+2(1+tu)X+qY+1=0,\qquad qv=2(1+tu)(1-u)-2.
$$
Substitution of $A$ gives exactly the identity above.

Let $F'$ be the second intersection of $BC$ with this circle. Since
$BC^2=1+2tu(1+t)>1$ and $CF'\cdot CB=CD^2=1$, it lies inside segment $BC$.
Also $CE^2=CF'\cdot CB$, so $CE$ is tangent to $(EBF')$. By the
tangent and chord theorem,
$$
\angle F'EC=\angle EBF'=\angle DBF'=\angle CDF'.
$$
Thus $C,D,E,F'$ are concyclic. It follows that
$\angle BAF'=\angle BDF'=\angle ECF'$. By the exterior angle theorem,
$\angle BF'E=\angle BAF'+\angle EBF'$.
As $F$ moves from $B$ to $C$, the angle $\angle BAF$ strictly increases,
$\angle EBF$ stays fixed, and $\angle BFE$ strictly decreases.
Thus $F=F'$, as required. $\square$

## Formalization

We prove uniqueness by comparing the cotangents at $F$ and $F'$.
The conclusion gives a circle equation in coordinates relative to $C$.
-/

namespace Bariz.Turkey.TST2013.P7

/-- A circle whose power at the origin C is one. -/
@[expose] public def OnCircle (p q x y : ℝ) : Prop :=
  x ^ 2 + y ^ 2 + p * x + q * y + 1 = 0

/-- Scale all three cotangents by tv. The unknown A is the scaled
cotangent at the first vertex, and B,D are those at B and F. -/
private lemma unique {a t u v w K A B D : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hu : 0 < u) (hw : 0 ≤ w) (hw' : w < 1)
    (iso : u ^ 2 + v ^ 2 = 2 * u) (bad : a ^ 2 = 2 * u * t * (a + 1))
    (length : K = 1 + 2 * u * t * (1 + t))
    (first : (1 - w) * (1 + a) * A =
      (1 - w) * (1 + a) * (a - t * u) + w * (K - 1))
    (second : B = t * u * (1 + 2 * t))
    (third : D = 1 + t * u - w * K)
    (sum : A * B - (t * v) ^ 2 = D * (A + B)) :
    w * K = 1 := by
  have hA : (1 - w) * (1 + a) * (A - (1 + t * u)) = w * K - 1 := by
    linear_combination first + (1 - w) * bad
  have pos : 0 < A + B := by
    have h : 0 ≤ w * (K - 1) := mul_nonneg hw (by rw [length, add_sub_cancel_left]; positivity)
    have grow : 0 ≤ A - (a - t * u) := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos (sub_pos.mpr hw') (by positivity : 0 < 1 + a))
      linarith
    rw [second]
    nlinarith [mul_pos hu (sq_pos_of_pos ht)]
  have test : (1 + t * u) * B - (t * v) ^ 2 = t * u * (1 + t * u + B) := by
    linear_combination second - t ^ 2 * iso
  have positive : 0 < (B - t * u) + (1 - w) * (1 + a) * (A + B) := by
    apply add_pos
    · rw [second]
      nlinarith [mul_pos hu (sq_pos_of_pos ht)]
    · exact mul_pos (mul_pos (sub_pos.mpr hw') (by positivity)) pos
  apply mul_left_cancel₀ positive.ne'
  linear_combination (1 - w) * (1 + a) * (sum - test + (A + B) * third) -
    (B - t * u) * hA

/-- F=C+w(B-C), so C is the origin for the four arguments of OnCircle. -/
public theorem solution {a t u v w A B D : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hv : 0 < v) (hw : 0 ≤ w) (hw' : w < 1)
    (iso : (u - 1) ^ 2 + v ^ 2 = 1)
    (angle : (a - t * u) * (a + u) - t * v ^ 2 = a * (1 + t) * u)
    (first : (1 - w) * (1 + a) * A =
      (a - t * u) * (1 + a - w * (1 + t * u)) + w * (t * v) ^ 2)
    (second : B = t * (u * (1 + t * u) + t * v ^ 2))
    (third : D = 1 + t * u - w * ((1 + t * u) ^ 2 + (t * v) ^ 2))
    (sum : A * B - (t * v) ^ 2 = D * (A + B)) :
    ∃ p q, OnCircle p q (-a - 1) 0 ∧ OnCircle p q (-t * u - 1) (-t * v) ∧
      OnCircle p q (w * (-t * u - 1)) (w * (-t * v)) ∧ OnCircle p q (u - 1) v := by
  have h : u ^ 2 + v ^ 2 = 2 * u := by linear_combination iso
  have hu : 0 < u := by nlinarith [sq_pos_of_pos hv]
  have bad : a ^ 2 = 2 * u * t * (a + 1) := by linear_combination angle + t * h
  let K := (1 + t * u) ^ 2 + (t * v) ^ 2
  have length : K = 1 + 2 * u * t * (1 + t) := by
    unfold K
    linear_combination t ^ 2 * h
  have root : w * K = 1 := by
    apply unique ha ht hu hw hw' h bad length _ _ third sum
    · unfold K
      linear_combination first + w * bad
    · linear_combination second + t ^ 2 * h
  let p := 2 * (1 + t * u)
  let q := (p * (1 - u) - 2) / v
  have qv : q * v = p * (1 - u) - 2 := div_mul_cancel₀ _ hv.ne'
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩ <;> unfold OnCircle
  · unfold p
    linear_combination bad
  · unfold p at qv ⊢
    linear_combination t ^ 2 * h - t * qv
  · unfold p at qv ⊢
    unfold K at root
    linear_combination (w - 1) * root + w * t ^ 2 * h - w * t * qv
  · linear_combination iso + qv

end Bariz.Turkey.TST2013.P7
