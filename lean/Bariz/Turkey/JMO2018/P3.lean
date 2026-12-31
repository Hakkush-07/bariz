module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2018, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1770338p11614370)

## Restatement

Let $O$ be the circumcenter of an acute triangle $ABC$. A line perpendicular
to $AO$ meets sides $AB,AC$ at $D,E$, respectively. Choose a point $K$ on
$BC$ with $K\notin AO$. Let $L$ be the second intersection of $AK$ with
$(ADE)$, and let $M$ be the reflection of $A$ in $DE$.
Prove that $K,L,M,O$ lie on a common circle.

## Solution

Let $P=AO\cap DE$ and let $Q$ be the antipode of $A$ on $(ABC)$.
Since $\angle ABQ=90^\circ$, we have $\triangle APD\sim\triangle ABQ$.
Thus
$$
AD\cdot AB=AP\cdot AQ=AM\cdot AO.
$$
Similarly $AE\cdot AC=AP\cdot AQ$. Hence the inversion about $A$ with
power $AM\cdot AO$ takes $D,E$ to $B,C$ and $(ADE)$ to $BC$. In particular,
it interchanges $L$ and $K$. Now $AK\cdot AL=AM\cdot AO$, as desired.
$\square$

## Formalization

Take $A=(0,0)$ and $O=(1,0)$. Write $DE$ as $X=d$ and the circle
$(ADE)$ as $X^2+Y^2=uX+vY$. The equation of the inverse line $BC$ is
$uX+vY=2d$. We then exhibit a common circle for $K,L,M,O$.
-/

namespace Bariz.Turkey.JMO2018.P3

/-- B=(b,c), C=(f,g), D=tB, E=sC, K=(x,y) and L=lK. -/
public structure Figure (u v d b c f g t s r x y l : ℝ) : Prop where
  onB : b ^ 2 + c ^ 2 = 2 * b
  onC : f ^ 2 + g ^ 2 = 2 * f
  onDE : t * b = d ∧ s * f = d
  nonzero : t ≠ 0 ∧ s ≠ 0 ∧ l ≠ 0
  onD : (t * b) ^ 2 + (t * c) ^ 2 = u * (t * b) + v * (t * c)
  onE : (s * f) ^ 2 + (s * g) ^ 2 = u * (s * f) + v * (s * g)
  onBC : x = (1 - r) * b + r * f ∧ y = (1 - r) * c + r * g
  offAO : y ≠ 0
  onL : (l * x) ^ 2 + (l * y) ^ 2 = u * (l * x) + v * (l * y)

@[expose] public def Circle (d w x y : ℝ) : Prop :=
  x ^ 2 + y ^ 2 - (1 + 2 * d) * x + 2 * d = w * y

private lemma inverse {u v b c t d : ℝ}
    (point : b ^ 2 + c ^ 2 = 2 * b) (nz : t ≠ 0) (line : t * b = d)
    (on : (t * b) ^ 2 + (t * c) ^ 2 = u * (t * b) + v * (t * c)) :
    u * b + v * c = 2 * d := by
  apply mul_left_cancel₀ nz
  linear_combination t ^ 2 * point + 2 * t * line - on

public theorem solution {u v d b c f g t s r x y l : ℝ}
    (h : Figure u v d b c f g t s r x y l) :
    ∃ w, Circle d w x y ∧ Circle d w (l * x) (l * y) ∧
      Circle d w (2 * d) 0 ∧ Circle d w 1 0 := by
  obtain ⟨ht, hs, hl⟩ := h.nonzero
  have hb := inverse h.onB ht h.onDE.1 h.onD
  have hc := inverse h.onC hs h.onDE.2 h.onE
  have line : u * x + v * y = 2 * d := by
    rw [h.onBC.1, h.onBC.2]
    linear_combination (1 - r) * hb + r * hc
  have power : l * (x ^ 2 + y ^ 2) = 2 * d := by
    apply mul_left_cancel₀ hl
    linear_combination h.onL + l * line
  let w := (x ^ 2 + y ^ 2 - (1 + 2 * d) * x + 2 * d) / y
  have hk : Circle d w x y := (div_mul_cancel₀ _ h.offAO).symm
  refine ⟨w, hk, ?_, ?_, ?_⟩
  · unfold Circle at *
    linear_combination l * hk + (l - 1) * power
  · unfold Circle
    ring
  · unfold Circle
    ring

end Bariz.Turkey.JMO2018.P3
