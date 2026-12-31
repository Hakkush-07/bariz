module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2021, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2751581p24027819)

## Restatement

In an acute triangle $ABC$, the internal angle bisectors from $B,C$
meet $AC,AB$ at $D,E$, respectively. Let $P,Q$ be the projections of
$D$ onto $BC,BA$, and $R,S$ the projections of $E$ onto $CA,CB$.
Put $X=AP\cap CQ$, $Y=AS\cap BR$ and $Z=BX\cap CY$.
Prove that $AZ\perp BC$.

## Solution

The sides containing $D,E$ in the archived statement are mislabelled.
Each bisector meets the side opposite its vertex.

We claim that $BX$ is the altitude from $B$. Take $BC=1$, $BA=b$ and
$\cos B=d$. Write $P=(0,p)$, $Q=(p,0)$ in the basis of unit vectors
along $BA,BC$, with origin $B$. These two distances are equal since $BD$
bisects the angle. The angle bisector theorem gives
$D=(b/(1+b),b/(1+b))$, so
$$
p=\frac{b(1+d)}{1+b}.
$$
If $X=(x,y)$, the equations of $AP$ and $CQ$ give
$$
px+by=bp,\qquad x+py=p.
$$
Subtracting $b$ times the second from the first and substituting for $p$,
we get
$$
(d-b)x+(1-bd)y=0.
$$
The left side is exactly $\overrightarrow{BX}\cdot\overrightarrow{AC}$.
Thus $BX\perp AC$, and similarly $CY\perp AB$. Hence $Z$ is the
orthocenter, as desired. $\square$
-/

namespace Bariz.Turkey.MO2021.P4

/-- From B=(0,0) towards C=(1,0), the unit vector towards A is (d,h).
In the basis of these two unit directions D=(t,t), P=(0,p), Q=(p,0)
and X=(x,y). The point Z=(u,v) in Cartesian coordinates is on BX. -/
@[expose] public def Configuration (b d h u v : ℝ) : Prop :=
  ∃ t p x y k : ℝ, 0 < b ∧ d ^ 2 + h ^ 2 = 1 ∧
    (1 + b) * t = b ∧ p = t * (1 + d) ∧
    p * x + b * y = b * p ∧ x + p * y = p ∧
    u = k * (d * x + y) ∧ v = k * h * x

private lemma altitude {b d h u v : ℝ} (f : Configuration b d h u v) :
    u * (1 - b * d) = v * (b * h) := by
  obtain ⟨t, p, x, y, k, hb, unit, bis, proj, ap, cq, rfl, rfl⟩ := f
  have hp : (1 + b) * p = b * (1 + d) := by
    rw [proj, ← mul_assoc, bis]
  have perpendicular : (d - b) * x + (1 - b * d) * y = 0 := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination (1 + b) * (ap - b * cq) - (x - b * y) * hp
  linear_combination k * perpendicular - k * b * x * unit

/-- The two configurations use opposite horizontal axes.
The conclusion says Z has the abscissa of A and is distinct from A. -/
public theorem solution {a b d e h j u v : ℝ}
    (fromB : Configuration b d h u v) (fromC : Configuration a e j (1 - u) v)
    (ax : b * d + a * e = 1) (ay : b * h = a * j) (acuteA : d < b) :
    u = b * d ∧ v ≠ b * h := by
  have left := altitude fromB
  have right := altitude fromC
  have eq : u = b * d := by
    rw [← ay, show a * e = 1 - b * d by linarith] at right
    linear_combination left - right
  refine ⟨eq, ?_⟩
  intro bad
  obtain ⟨_, _, _, _, _, hb, unit, _⟩ := fromB
  rw [eq, bad] at left
  have impossible : b * (b - d) = 0 := by
    linear_combination -left - b ^ 2 * unit
  exact (mul_pos hb (sub_pos.mpr acuteA)).ne' impossible

end Bariz.Turkey.MO2021.P4
