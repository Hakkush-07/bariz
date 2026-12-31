module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2018, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615884p10101617)

## Restatement

Let $ABC$ be an acute scalene triangle and $D$ the midpoint of $BC$.
Choose $E$ on $AC$ and $F$ on $AB$ so that $(CDE)$ and $(AEF)$
meet again at a point $P$ on segment $AD$. The internal bisector
of $\angle EPF$ meets $EF$ at $Q$. Prove that the tangent to $(AQP)$
at $A$ is perpendicular to $BC$.

## Solution

By the power of $A$ in $(CDE)$, we have $AE\cdot AC=AP\cdot AD$.
Moreover, $\angle AFE=\angle APE=\angle ACD$, so $B,C,E,F$ are
concyclic. Consequently
$$
AF\cdot AB=AE\cdot AC=AP\cdot AD.
$$
Thus $\triangle AEP\sim\triangle ADC$ and $\triangle AFP\sim\triangle ADB$.
Since $DB=DC$, the angle bisector theorem gives
$$
\frac{EQ}{QF}=\frac{PE}{PF}=\frac{AE}{AF}.
$$
In particular $AQ$ also bisects $\angle BAC$.

Take $A$ as the origin and let $u,v$ be unit vectors along $AB,AC$.
Write $b=AB$, $c=AC$ and $k=AP\cdot AD$. Then
$$
P=\frac{k}{AD^2}\frac{bu+cv}{2},\qquad
Q=\frac{k}{b+c}(u+v).
$$
Put $O=\frac{k}{b^2-c^2}(bu-cv)$. Directly,
$$
2O\cdot P=\frac{k^2}{AD^2}=AP^2,\qquad
2O\cdot Q=\frac{2k^2(1+u\cdot v)}{(b+c)^2}=AQ^2.
$$
Hence $O$ is the center of $(AQP)$. Since $AO\parallel BC$, the
tangent at $A$ is perpendicular to $BC$. $\square$
-/

namespace Bariz.Turkey.TST2018.P4

/-- In the unit basis along AB, AC we have P = tD, Q = (x,y), h = AD²,
w = cos A, e = AE, f = AF, p = PE and r = PF. The circle through A,E,F
has equation |(X,Y)|² = fX + eY. -/
public structure Figure (b c e f t h w p r x y : ℝ) : Prop where
  hb : 0 < b
  hc : 0 < c
  scalene : b ≠ c
  he : 0 < e
  hf : 0 < f
  ht : 0 < t
  hh : 0 < h
  hp : 0 < p
  hr : 0 < r
  cde : t * h = e * c
  aef : 2 * t ^ 2 * h = t * (f * b + e * c)
  pe : p ^ 2 = t ^ 2 * h + e ^ 2 - t * e * (b * w + c)
  pf : r ^ 2 = t ^ 2 * h + f ^ 2 - t * f * (c * w + b)
  bisectorX : (p + r) * x = p * f
  bisectorY : (p + r) * y = r * e

/-- There is a center O = λ(B−C) with 2O·P = AP² and 2O·Q = AQ². -/
public theorem solution {b c e f t h w p r x y : ℝ} (fig : Figure b c e f t h w p r x y) :
    ∃ l : ℝ, l * t * (b ^ 2 - c ^ 2) = t ^ 2 * h ∧
      2 * l * ((b - c * w) * x + (b * w - c) * y) = x ^ 2 + y ^ 2 + 2 * w * x * y := by
  have hf : t * h = f * b := by
    apply mul_left_cancel₀ fig.ht.ne'
    linear_combination fig.aef - t * fig.cde
  have pe : h * p ^ 2 = e ^ 2 * (h - b * c * w) := by
    linear_combination h * fig.pe + (t * h - e * b * w) * fig.cde
  have pf : h * r ^ 2 = f ^ 2 * (h - b * c * w) := by
    linear_combination h * fig.pf + (t * h - f * c * w) * hf
  have ratio : p * f = r * e := by
    apply mul_left_cancel₀ (mul_ne_zero fig.hh.ne'
      (add_pos (mul_pos fig.hp fig.hf) (mul_pos fig.hr fig.he)).ne')
    linear_combination f ^ 2 * pe - e ^ 2 * pf
  have hpr := (add_pos fig.hp fig.hr).ne'
  have xy : x = y := by
    apply mul_left_cancel₀ hpr
    linear_combination fig.bisectorX - fig.bisectorY + ratio
  have q : x * (b + c) = t * h := by
    apply mul_left_cancel₀ hpr
    linear_combination b * fig.bisectorX + c * fig.bisectorY + c * (p + r) * xy -
      p * hf - r * fig.cde
  let l := x / (b - c)
  have hl : l * (b - c) = x := div_mul_cancel₀ _ (sub_ne_zero.mpr fig.scalene)
  refine ⟨l, ?_, ?_⟩
  · linear_combination t * (b + c) * hl + t * q
  · rw [← xy]
    linear_combination 2 * (1 + w) * x * hl

end Bariz.Turkey.TST2018.P4
