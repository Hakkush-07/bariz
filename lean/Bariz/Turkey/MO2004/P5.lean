module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2004, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h381952p2115258)

## Restatement

The $A$-excircle of triangle $ABC$ touches lines $BC,CA,AB$ at
$A_1,B_1,C_1$, respectively. Define $A_2,B_2,C_2$ and $A_3,B_3,C_3$
similarly for the $B$- and $C$-excircles. Find the maximum possible
value of the sum of the perimeters of $A_1B_1C_1$, $A_2B_2C_2$,
$A_3B_3C_3$ divided by the circumradius of $ABC$.

## Solution

Let $a,b,c$ be the side lengths and $s$ the semiperimeter.
The two points of contact of the $A$-excircle on rays $AB,AC$ are
at distance $s$ from $A$, so $B_1C_1=2s\sin(A/2)$. For the other
two excircles the angles at $A$ between the tangents to the contact
points are supplementary to $A$, so
$$
B_2C_2+B_3C_3=2(s-c)\cos(A/2)+2(s-b)\cos(A/2)=2a\cos(A/2).
$$
As $a=2R\sin A$, summing cyclically and dividing by $R$ gives
$$
2\left(\sum\sin A\right)\left(\sum\sin\frac A2\right)
+2\sum\left(\sin\frac{3A}2+\sin\frac A2\right).
$$
By concavity, $\sum\sin A\le3\sqrt3/2$ and $\sum\sin(A/2)\le3/2$.
Each $\sin(3A/2)$ is at most $1$, so the expression is at most
$9+9\sqrt3/2$. All bounds are attained in the equilateral triangle.
$\square$
-/

namespace Bariz.Turkey.MO2004.P5

open Real

private lemma tangent {a x : ℝ} (ha : a ∈ Set.Icc 0 π) (hx : x ∈ Set.Icc 0 π) :
    sin x ≤ sin a + cos a * (x - a) := by
  rcases lt_trichotomy a x with h | h | h
  · obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun t _ => hasDerivAt_sin t)
    have le := cos_le_cos_of_nonneg_of_le_pi ha.1 (hu.2.le.trans hx.2) hu.1.le
    rw [e, div_le_iff₀ (sub_pos.mpr h)] at le
    linarith
  · rw [h]
    simp
  · obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun t _ => hasDerivAt_sin t)
    have le := cos_le_cos_of_nonneg_of_le_pi (hx.1.trans hu.1.le) ha.2 hu.2.le
    rw [e, le_div_iff₀ (sub_pos.mpr h)] at le
    linarith

private lemma three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (sum : x + y + z ≤ π) :
    sin x + sin y + sin z ≤ 3 * sin ((x + y + z) / 3) := by
  have a : (x + y + z) / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith⟩
  have tx := tangent a (x := x) ⟨hx.le, by linarith⟩
  have ty := tangent a (x := y) ⟨hy.le, by linarith⟩
  have tz := tangent a (x := z) ⟨hz.le, by linarith⟩
  linarith only [tx, ty, tz]

/-- The three lengths joining contact points on the two lines through a vertex,
in units of the circumradius. -/
@[expose] public noncomputable def terms (A b c s : ℝ) :=
  2 * s * sin (A / 2) + 2 * (s - c) * cos (A / 2) + 2 * (s - b) * cos (A / 2)

@[expose] public noncomputable def ratio (A B C : ℝ) :=
  let s := sin A + sin B + sin C
  terms A (2 * sin B) (2 * sin C) s + terms B (2 * sin C) (2 * sin A) s +
    terms C (2 * sin A) (2 * sin B) s

private lemma side (A : ℝ) :
    4 * sin A * cos (A / 2) ≤ 2 + 2 * sin (A / 2) := by
  have eq : sin (A / 2) = sin A * cos (A / 2) - cos A * sin (A / 2) := by
    rw [← sin_sub, show A - A / 2 = A / 2 by ring]
  have h := sin_le_one (A + A / 2)
  rw [sin_add] at h
  linarith only [eq, h]

private lemma upper {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (sum : A + B + C = π) : ratio A B C ≤ 9 + 9 * √3 / 2 := by
  have s := three ha hb hc sum.le
  rw [sum, sin_pi_div_three] at s
  have t := three (half_pos ha) (half_pos hb) (half_pos hc) (by linarith)
  rw [show (A / 2 + B / 2 + C / 2) / 3 = π / 6 by linarith, sin_pi_div_six] at t
  have h (x : ℝ) (hx : 0 < x) (lt : x < π) :=
    sin_pos_of_pos_of_lt_pi (half_pos hx) (show x / 2 < π by linarith)
  have pos := add_pos (add_pos (h A ha (by linarith)) (h B hb (by linarith))) (h C hc (by linarith))
  have mul := mul_le_mul s t pos.le (by positivity)
  dsimp [ratio, terms]
  linarith only [mul, t, side A, side B, side C]

public theorem solution : IsGreatest
    {r | ∃ A B C, 0 < A ∧ 0 < B ∧ 0 < C ∧ A + B + C = π ∧ r = ratio A B C}
    (9 + 9 * √3 / 2) := by
  constructor
  · refine ⟨π / 3, π / 3, π / 3, by positivity, by positivity, by positivity, by ring, ?_⟩
    dsimp [ratio, terms]
    rw [show π / 3 / 2 = π / 6 by ring, sin_pi_div_three, sin_pi_div_six, cos_pi_div_six]
    linear_combination -3 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  · rintro _ ⟨A, B, C, ha, hb, hc, sum, rfl⟩
    exact upper ha hb hc sum

end Bariz.Turkey.MO2004.P5
