module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2018, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1708272p11004667)

## Restatement

Let $H$ be the orthocenter of an acute triangle $ABC$. The circumcircle
of $ABC$ and the circle with diameter $AH$ meet again at $E\ne A$.
Let $M$ be the midpoint of the minor arc $BC$ of $(ABC)$ and $N$ the
midpoint of the major arc $BC$ of $(BHC)$. Prove that $E,H,M,N$ are
concyclic.

## Solution

Let $O$ be the midpoint of $BC$ and $A'$ the antipode of $A$ on $(ABC)$.
As $BH\parallel CA'$ and $CH\parallel BA'$, the midpoint of $HA'$ is
also $O$. Since $AE$ is perpendicular to both $EH$ and $EA'$, the points
$E,H,O,A'$ are collinear. Taking powers at $O$ in $(ABC)$ gives
$$
OE\cdot OH=OE\cdot OA'=OB^2.
$$
Here $E$ lies on the ray $OH$ since $A'$ is on the opposite ray.

Reflection in $BC$ takes $(ABC)$ to $(BHC)$, as it takes $A'$ to a
point symmetric to $H$ about the perpendicular bisector of $BC$. Hence it
takes the other endpoint of the diameter through $M$ to $N$. Taking powers
once more gives $OM\cdot ON=OB^2$. Since $M,N$ lie on the same ray from
$O$, this proves the desired cyclicity. $\square$

## Formalization

Set $B=(-1,0)$, $C=(1,0)$, $A=(a,b)$ and $H=(a,h)$. Then $a^2+bh=1$
by the altitude from $B$. The two circumcircles have equations
$x^2+y^2=1\pm(b-h)y$. Both chosen arc midpoints lie below $BC$.
-/

namespace Bariz.Turkey.JTST2018.P3

/-- The point E is (x,y), while M and N are (0,m) and (0,n). -/
public structure Figure (a b h x y m n : ℝ) : Prop where
  altitude : a ^ 2 + b * h = 1
  above : 0 < h
  second : x ≠ a ∨ y ≠ b
  circumcircle : x ^ 2 + y ^ 2 = 1 + (b - h) * y
  diameter : (x - a) ^ 2 + (y - b) * (y - h) = 0
  minor : m ^ 2 = 1 + (b - h) * m
  major : n ^ 2 = 1 - (b - h) * n
  belowM : m < 0
  belowN : n < 0

/-- The desired circle has equation X² + Y² + 1 = uX + vY. -/
public theorem solution {a b h x y m n : ℝ} (f : Figure a b h x y m n) :
    ∃ u v : ℝ, x ^ 2 + y ^ 2 + 1 = u * x + v * y ∧
      a ^ 2 + h ^ 2 + 1 = u * a + v * h ∧ m ^ 2 + 1 = v * m ∧ n ^ 2 + 1 = v * n := by
  have hy : y ≠ b := by
    intro e
    have hx : (x - a) ^ 2 = 0 := by simpa [e] using f.diameter
    exact f.second.elim (fun h' => h' (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))) (· e)
  have dot : a * x + h * y = 1 := by
    linear_combination (f.circumcircle + f.altitude - f.diameter) / 2
  have ha : a ≠ 0 := by
    intro e
    apply hy
    apply mul_left_cancel₀ f.above.ne'
    linear_combination dot - f.altitude + (a - x) * e
  have line : h * x = a * y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy)
    linear_combination (x + a) * dot - x * f.altitude - a * f.circumcircle
  have mn : m * n = 1 := by
    apply mul_left_cancel₀ (show m + n ≠ 0 by linarith [f.belowM, f.belowN])
    linear_combination n * f.minor + m * f.major
  let u := (a ^ 2 + h ^ 2 + 1 - (m + n) * h) / a
  have hu : u * a = a ^ 2 + h ^ 2 + 1 - (m + n) * h := div_mul_cancel₀ _ ha
  refine ⟨u, m + n, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ ha
    linear_combination (x - a) * dot + (m + n - y - h) * line - x * hu
  · linear_combination -hu
  · linear_combination -mn
  · linear_combination -mn

end Bariz.Turkey.JTST2018.P3
