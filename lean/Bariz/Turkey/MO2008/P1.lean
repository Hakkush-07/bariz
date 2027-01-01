module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2008, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h242908p1336369)

## Restatement

Let $O,H$ be the circumcenter and orthocenter of an acute triangle
$ABC$. Let $A_1,B_1,C_1$ be the midpoints of $BC,CA,AB$, respectively.
Rays $HA_1,HB_1,HC_1$ meet the circumcircle at $A_0,B_0,C_0$,
respectively. Prove that $O,H$ and the orthocenter $H_0$ of triangle
$A_0B_0C_0$ are collinear.

## Solution

Take $O$ as origin. We have $H=A+B+C$ since
$(B+C)\cdot(B-C)=0$, and similarly for the other altitudes.
Hence $2A_1=B+C=H-A$, so $A_1$ is the midpoint of the segment
joining $H$ to the antipode $-A$ of $A$. Since $H$ lies inside
the circle, $A_0=-A$. Similarly $B_0=-B$ and $C_0=-C$.
Thus $H_0=A_0+B_0+C_0=-H$, giving the result. $\square$
-/

namespace Bariz.Turkey.MO2008.P1

public abbrev Point := ℝ × ℝ

@[expose] public def sq (X : Point) := X.1 ^ 2 + X.2 ^ 2

/-- The ray from H through (H−A)/2 has direction −A−H. -/
@[expose] public def Hit (H A X : Point) : Prop :=
  sq A = 1 ∧ sq X = 1 ∧ ∃ t : ℝ, 0 < t ∧
    X = (H.1 - t * (A.1 + H.1), H.2 - t * (A.2 + H.2))

private lemma antipode {H A X : Point} (inside : sq H < 1) (hit : Hit H A X) :
    X = -A := by
  obtain ⟨a, x, t, ht, rfl⟩ := hit
  have pos : 0 < 1 - sq H + t * sq (A + H) := by
    have hn : 0 ≤ sq (A + H) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr inside) (mul_nonneg ht.le hn)
  have eq : t = 1 := by
    apply mul_right_cancel₀ pos.ne'
    simp only [sq, Prod.fst_add, Prod.snd_add] at a x ⊢
    linear_combination x - t * a
  rw [eq]
  ext <;> simp

public theorem solution {A B C H A₀ B₀ C₀ : Point} (ortho : H = A + B + C)
    (inside : sq H < 1) (a : Hit H A A₀) (b : Hit H B B₀) (c : Hit H C C₀) :
    A₀ + B₀ + C₀ = -H := by
  rw [antipode inside a, antipode inside b, antipode inside c, ortho]
  ext <;> simp <;> ring

end Bariz.Turkey.MO2008.P1
