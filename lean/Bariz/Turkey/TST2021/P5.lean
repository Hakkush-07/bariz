module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2021, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570900p22068828)

## Restatement

In a scalene triangle $ABC$, the perpendicular bisector of $BC$ meets
$(ABC)$ at $M,N$. Let $K,L$ be the midpoints of $AM,AN$, respectively.
The circles $(ABK),(ABL)$ meet $AC$ again at $D,E$, respectively,
and $(ACK),(ACL)$ meet $AB$ again at $F,G$, respectively. Prove that
$DF,EG,MN$ are concurrent.

## Solution

We show that $D,F$ are the feet of the perpendiculars from $N$ to
$AC,AB$. Then $DF$ is the Simson line of $N$, so it passes through the
midpoint of $BC$. Similarly $EG$ is the Simson line of $M$ and passes
through the same midpoint.

Take $A$ as origin and unit vectors along $AB,AC$ as basis. Write
$B=(b,0)$, $C=(0,c)$ and let $q=\cos A$. Put $M=(u,v)$, $D=(0,d)$,
$F=(f,0)$. Since $M$ is a midpoint of an arc $BC$, $AM$ is an
angle bisector, so $u^2=v^2$. The circumcircle has equation
$$
x^2+2qxy+y^2=bx+cy.
$$
The circles $(ABK),(ACK)$ have the same form with $(b,c)$ replaced by
$(b,d),(f,c)$, respectively. Substituting $M$ into the first equation
and $K=(u/2,v/2)$ into the other two gives
$$
2dv=cv-bu,\qquad 2fu=bu-cv.
$$
Since $u^2=v^2$, we have $2u(u+qv)=AM^2=bu+cv$. Thus $f=b-u-qv$,
which is the projection of $N$ onto $AB$, since $M,N$ are antipodes.
Similarly $d=c-v-qu$.

In fact, we can see the Simson line directly. The two equations give
$2df=bd+cf$, precisely the condition that $D,F,(b/2,c/2)$ be
collinear. $\square$
-/

namespace Bariz.Turkey.TST2021.P5

/-- In unit oblique coordinates Q is the squared distance to A.
The circle through A with intercepts p,r has equation Q = px + ry. -/
@[expose] public noncomputable def Q (q x y : ℝ) := x ^ 2 + 2 * q * x * y + y ^ 2

/-- (u,v) is a point on the circumcircle equidistant from B,C.
Its midpoint with A lies on both of the other circles. -/
public structure Arc (b c q u v d f : ℝ) : Prop where
  distinct : u ≠ 0 ∨ v ≠ 0
  circle : Q q u v = b * u + c * v
  bisector : Q q (u - b) v = Q q u (v - c)
  first : Q q (u / 2) (v / 2) = b * (u / 2) + d * (v / 2)
  second : Q q (u / 2) (v / 2) = f * (u / 2) + c * (v / 2)

variable {b c q u v d f : ℝ}

/-- Projections from the antipode and their Simson line. -/
private lemma simson (bc : 0 < Q q b (-c)) (h : Arc b c q u v d f) :
    f = b - u - q * v ∧ d = c - v - q * u ∧ 2 * d * f = b * d + c * f := by
  obtain ⟨ne, circ, bis, first, second⟩ := h
  unfold Q at *
  have eq : u ^ 2 = v ^ 2 := by
    apply mul_left_cancel₀ bc.ne'
    linear_combination -(b * u + c * v) * bis - (b ^ 2 - c ^ 2) * circ
  have hu : u ≠ 0 := by
    rintro rfl
    exact (ne.resolve_left (not_not.mpr rfl)) (sq_eq_zero_iff.mp (by simpa using eq.symm))
  have hv : v ≠ 0 := by
    rintro rfl
    simp at eq
    simp [eq] at ne
  have h₁ : 2 * d * v = c * v - b * u := by linear_combination circ - 4 * first
  have h₂ : 2 * f * u = b * u - c * v := by linear_combination circ - 4 * second
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ (show 2 * u ≠ 0 by positivity)
    linear_combination h₂ + circ + eq
  · apply mul_right_cancel₀ (show 2 * v ≠ 0 by positivity)
    linear_combination h₁ + circ - eq
  · apply mul_right_cancel₀ (mul_ne_zero hu hv)
    linear_combination f * u * h₁ - (b * u / 2) * h₁ - (b * u / 2) * h₂

/-- The common point has coordinates (b/2,c/2). The three equations
place it on the perpendicular bisector and both Simson lines. -/
public theorem solution {s t e g : ℝ} (bc : 0 < Q q b (-c))
    (m : Arc b c q u v d f) (n : Arc b c q s t e g) :
    ∃ x y : ℝ, Q q (x - b) y = Q q x (y - c) ∧
      d * x + f * y = d * f ∧ e * x + g * y = e * g := by
  refine ⟨b / 2, c / 2, ?_, ?_, ?_⟩
  · unfold Q
    ring
  · linear_combination -((simson bc m).2.2) / 2
  · linear_combination -((simson bc n).2.2) / 2

end Bariz.Turkey.TST2021.P5
