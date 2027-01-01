module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2008, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h243039p1336862)

## Restatement

A line $\ell$ is disjoint from a circle $\Gamma$. Four distinct points
$P,Q,R,S$ on $\Gamma$ satisfy $PQ\cap RS=\{A\}$ and $PS\cap QR=\{B\}$
with $A,B$ on $\ell$. Find the intersection of all circles with diameter
$AB$ obtained in this way.

## Solution

Let $H$ be the projection of the center of $\Gamma$ onto $\ell$. The two
points sought lie on the perpendicular through $H$, at distance equal to
the tangent length from $H$ to $\Gamma$, one on each side of $\ell$.

Take $H$ as origin, $\ell$ as the horizontal axis and the tangent length
as unit. The equation of $\Gamma$ is $x^2+y^2-2hy+1=0$, with $h>1$.
Consider the change of coordinates
$$
(u,v)=\left(\frac xy,\frac1y-h\right).
$$
This maps $\Gamma$ bijectively onto $u^2+v^2=h^2-1$, with inverse
$(x,y)=(u/(v+h),1/(v+h))$. A chord through $(a,0)$ now has
direction $(a,1)$, since $(x-a)/y=u-a(v+h)$.

Consequently our four points become the vertices of an inscribed
parallelogram, hence a rectangle. Writing $A=(a,0)$ and $B=(b,0)$,
we get $ab=-1$. The circle with diameter $AB$ has equation
$x^2+y^2-(a+b)x-1=0$, so all such circles contain $(0,\pm1)$.

To see that there are no other common points, take two squares on the
new circle. Starting at the positive horizontal axis and turning by
successive right angles gives $(a,b)=(-1,1)$. Starting in direction
$(3,4)$ instead gives $(7,-1/7)$. Subtracting the two equations forces
$x=0$, as required. $\square$
-/

namespace Bariz.Turkey.MO2008.P5

public abbrev Point := ℝ × ℝ

@[expose] public def On (h : ℝ) (P : Point) : Prop :=
  P.1 ^ 2 + P.2 ^ 2 = h ^ 2 - 1

/-- A secant through (a,0) in the new coordinates. -/
@[expose] public def Chord (a : ℝ) (P Q : Point) : Prop :=
  P.2 ≠ Q.2 ∧ P.1 - Q.1 = a * (P.2 - Q.2)

@[expose] public def Pair (h a b : ℝ) : Prop :=
  a ≠ b ∧ ∃ P Q R S, On h P ∧ On h Q ∧ On h R ∧ On h S ∧
    Chord a P Q ∧ Chord a S R ∧ Chord b P S ∧ Chord b Q R

/-- No point of the transformed circle is lost on inverting the map. -/
public theorem inverse {h : ℝ} {P : Point} (hh : 1 < h) (hp : On h P) :
    let x := P.1 / (P.2 + h)
    let y := 1 / (P.2 + h)
    x ^ 2 + y ^ 2 - 2 * h * y + 1 = 0 ∧ x / y = P.1 ∧ 1 / y - h = P.2 := by
  unfold On at hp
  have pos : 0 < P.2 + h := by nlinarith [sq_nonneg P.1]
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination hp
  · ring

private lemma middle {h a : ℝ} {P Q : Point}
    (hp : On h P) (hq : On h Q) (c : Chord a P Q) :
    a * (P.1 + Q.1) + P.2 + Q.2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr c.1)
  unfold On at *
  linear_combination hp - hq - (P.1 + Q.1) * c.2

private lemma perpendicular {h a b : ℝ} (H : Pair h a b) : a * b = -1 := by
  obtain ⟨ne, P, Q, R, S, p, q, r, s, pq, sr, ps, qr⟩ := H
  have ht : P.2 - S.2 = Q.2 - R.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination -pq.2 + sr.2 + ps.2 - qr.2
  have eq := middle p q pq
  have eq' := middle s r sr
  apply mul_right_cancel₀ (show 2 * (P.2 - S.2) ≠ 0 from
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr ps.1))
  linear_combination eq - eq' - a * (ps.2 + qr.2) + (a * b + 1) * ht

public theorem solution {h x y : ℝ} (hh : 1 < h) :
    (∀ a b, Pair h a b → (x - a) * (x - b) + y ^ 2 = 0) ↔
      x = 0 ∧ (y = 1 ∨ y = -1) := by
  constructor
  · intro H
    let t := Real.sqrt (h ^ 2 - 1)
    have pos : 0 < h ^ 2 - 1 := by nlinarith
    have ht : 0 < t := Real.sqrt_pos.mpr pos
    have sq : t ^ 2 = h ^ 2 - 1 := Real.sq_sqrt pos.le
    have first : Pair h (-1) 1 := by
      refine ⟨by norm_num, (t, 0), (0, t), (-t, 0), (0, -t), ?_⟩
      simp only [On, Chord, and_assoc]
      repeat' constructor
      all_goals linarith
    have second : Pair h 7 (-1 / 7) := by
      refine ⟨by norm_num, (3 * t / 5, 4 * t / 5), (-4 * t / 5, 3 * t / 5),
        (-3 * t / 5, -4 * t / 5), (4 * t / 5, -3 * t / 5), ?_⟩
      simp only [On, Chord, and_assoc]
      repeat' constructor
      all_goals linarith
    have one := H _ _ first
    have two := H _ _ second
    have hx : x = 0 := by linarith
    refine ⟨hx, eq_or_eq_neg_of_sq_eq_sq _ _ ?_⟩
    rw [hx] at one
    linarith
  · rintro ⟨rfl, h⟩ a b c
    rcases h with rfl | rfl <;> linear_combination perpendicular c

end Bariz.Turkey.MO2008.P5
