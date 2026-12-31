module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2017, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1580655p9752208)

## Restatement

Let $ABCD$ be a convex quadrilateral with neither pair of opposite sides
parallel, and let $X=AB\cap CD$. Draw circles of radius $r_1$ centered
at $A,B$ and circles of radius $r_2$ centered at $C,D$. The circles centered
at $A,D$ meet at $P,Q$, and those centered at $B,C$ meet at $R,S$.
Prove that $P,Q,R,S$ are concyclic if
$$
XA\cdot XB+r_1^2=XC\cdot XD+r_2^2.
$$

## Solution

Let $T$ be the intersection of the perpendicular bisectors of $AB$ and
$CD$. By the power of $X$ with respect to the circle centered at $T$
through $A,B$, we have $XA\cdot XB=XT^2-TA^2$. Similarly
$XC\cdot XD=XT^2-TC^2$. Thus
$$
TA^2-r_1^2=TB^2-r_1^2=TC^2-r_2^2=TD^2-r_2^2.
$$
Hence $T$ lies on both radical axes $PQ$ and $RS$. They are distinct
since $AD$ and $BC$ are not parallel. The directed products
$\overline{TP}\cdot\overline{TQ}$ and $\overline{TR}\cdot\overline{TS}$
are both equal to the common power above, proving the claim. $\square$

## Formalization

Use the two unit vectors along $XA,XC$ as a basis, and write $a,b,c,d$
for the distances from $X$ to the corresponding vertices. Write $x,y$
for the projections of a variable point onto these directions and $q$ for
its squared distance to $X$. Put $K=ab+r_1^2=cd+r_2^2$. The circle about
$A$ has equation $q-K=a(2x-a-b)$, and the other circles have similar
equations. Combining them in pairs gives a common circle
$$
(ac-bd)(q-K)=ab(c-d)(2x-a-b)+cd(a-b)(2y-c-d).
$$
The coefficient $ac-bd$ is nonzero precisely because $AD$ and $BC$
are not parallel.
-/

namespace Bariz.Turkey.MO2017.P2

/-- Coordinates in the two unit directions from X. -/
public structure Point where
  u : ℝ
  v : ℝ

/-- The cosine of the angle between the two directions is t. -/
@[expose] public noncomputable def Point.q (z : Point) (t : ℝ) : ℝ :=
  z.u ^ 2 + z.v ^ 2 + 2 * t * z.u * z.v

@[expose] public noncomputable def Point.x (z : Point) (t : ℝ) : ℝ := z.u + t * z.v

@[expose] public noncomputable def Point.y (z : Point) (t : ℝ) : ℝ := z.v + t * z.u

/-- The two squared distance conditions for a common point of two circles. -/
@[expose] public def Meets (t a d r s : ℝ) (z : Point) : Prop :=
  z.q t - 2 * a * z.x t + a ^ 2 = r ^ 2 ∧ z.q t - 2 * d * z.y t + d ^ 2 = s ^ 2

public theorem solution {t a b c d r s : ℝ} {P Q R S : Point}
    (hne : a * c - b * d ≠ 0) (he : a * b + r ^ 2 = c * d + s ^ 2)
    (hp : Meets t a d r s P) (hq : Meets t a d r s Q)
    (hr : Meets t b c r s R) (hs : Meets t b c r s S) :
    ∃ U V K : ℝ, ∀ z : Point, z = P ∨ z = Q ∨ z = R ∨ z = S →
      z.q t = U * z.x t + V * z.y t + K := by
  let n := a * c - b * d
  let u := a * b * (c - d)
  let v := c * d * (a - b)
  refine ⟨2 * u / n, 2 * v / n, a * b + r ^ 2 - (u * (a + b) + v * (c + d)) / n, ?_⟩
  intro z hz
  have hz' : Meets t a d r s z ∨ Meets t b c r s z := by
    rcases hz with rfl | rfl | rfl | rfl
    · exact .inl hp
    · exact .inl hq
    · exact .inr hr
    · exact .inr hs
  have hn : n ≠ 0 := hne
  field_simp
  dsimp [n, u, v]
  rcases hz' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · linear_combination b * (c - d) * h₁ + c * (a - b) * (h₂ - he)
  · linear_combination a * (c - d) * h₁ + d * (a - b) * (h₂ - he)

end Bariz.Turkey.MO2017.P2
