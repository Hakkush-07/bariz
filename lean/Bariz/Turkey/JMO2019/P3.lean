module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2019, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974296p13695132)

## Restatement

In a triangle $ABC$ with $AB\ne AC$, the incircle with center $I$
touches $BC,CA,AB$ at $D,E,F$, respectively. Let $AI$ intersect
$DE,DF$ at $P,Q$, respectively. Prove that the circumcenter of $DPQ$
is the midpoint of $BC$.

## Solution

Take $D=(0,0)$, $I=(0,1)$, $B=(-b,0)$ and $C=(c,0)$.
The triangles $IDC,IEC$ are congruent. Thus $DE$ is perpendicular
to $IC$, and similarly $DF$ is perpendicular to $IB$. So $DE,DF$
have equations $y=cx$ and $y=-bx$, respectively.

Intersecting with the incircle $x^2+y^2=2y$ gives
$$
E=\left(\frac{2c}{1+c^2},\frac{2c^2}{1+c^2}\right),\qquad
F=\left(\frac{-2b}{1+b^2},\frac{2b^2}{1+b^2}\right).
$$
Hence $EF$ has equation $(b-c)x+(1+bc)y=2bc$.
Since $AI\perp EF$, we get
$$
AI\colon (b-c)(y-1)=(1+bc)x.
$$
Putting $y=cx$ or $y=-bx$ gives $(1+c^2)x=c-b$ or $(1+b^2)x=c-b$,
respectively. Thus both $P,Q$ lie on
$$
x^2+y^2=(c-b)x,
$$
the circle through $D$ centered at the midpoint of $BC$. $\square$
-/

namespace Bariz.Turkey.JMO2019.P3

/-- The abscissas of E,F are u,v. The other two points
P=(p,cp) and Q=(q,−bq) are on the perpendicular to EF through I. -/
public structure Figure (b c u v p q : ℝ) : Prop where
  lengths : 0 < b ∧ 0 < c ∧ b ≠ c
  contactE : (1 + c ^ 2) * u = 2 * c
  contactF : (1 + b ^ 2) * v = -2 * b
  onAI_P : (u - v) * p + (c * u + b * v) * (c * p - 1) = 0
  onAI_Q : (u - v) * q + (c * u + b * v) * (-b * q - 1) = 0

public theorem solution {b c u v p q : ℝ} (h : Figure b c u v p q) :
    p ≠ 0 ∧ q ≠ 0 ∧ c * p * q ≠ -b * q * p ∧
      (p - (c - b) / 2) ^ 2 + (c * p) ^ 2 = ((c - b) / 2) ^ 2 ∧
      (q - (c - b) / 2) ^ 2 + (-b * q) ^ 2 = ((c - b) / 2) ^ 2 := by
  obtain ⟨hb, hc, ne⟩ := h.lengths
  have dir : (b - c) * (u - v) + (1 + b * c) * (c * u + b * v) = 0 := by
    linear_combination b * h.contactE + c * h.contactF
  have nz : u - v ≠ 0 := by
    have hu : 0 < u := pos_of_mul_pos_right (h.contactE.symm ▸ by positivity)
      (by positivity : 0 ≤ 1 + c ^ 2)
    have hv : v < 0 := neg_of_mul_neg_right (by rw [h.contactF]; linarith)
      (by positivity : 0 ≤ 1 + b ^ 2)
    linarith
  have hp : (1 + c ^ 2) * p = c - b := by
    apply mul_left_cancel₀ nz
    linear_combination (1 + b * c) * h.onAI_P - (c * p - 1) * dir
  have hq : (1 + b ^ 2) * q = c - b := by
    apply mul_left_cancel₀ nz
    linear_combination (1 + b * c) * h.onAI_Q - (-b * q - 1) * dir
  have pn := right_ne_zero_of_mul (hp.trans_ne (sub_ne_zero.mpr ne.symm))
  have qn := right_ne_zero_of_mul (hq.trans_ne (sub_ne_zero.mpr ne.symm))
  refine ⟨pn, qn, ?_, ?_, ?_⟩
  · intro eq
    have nz' := mul_ne_zero (mul_ne_zero (add_pos hb hc).ne' pn) qn
    exact nz' (by linear_combination eq)
  · linear_combination p * hp
  · linear_combination q * hq

end Bariz.Turkey.JMO2019.P3
