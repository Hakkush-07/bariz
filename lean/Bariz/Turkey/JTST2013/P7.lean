module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2013, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536628p3082215)

## Restatement

In a convex quadrilateral $ABCD$ the diagonals meet at $E$, with
$BE=\sqrt2\,ED$ and $\angle BEC=45^\circ$. Let $F$ be the foot of the
perpendicular from $A$ to $BC$. The circumcircle of $BFD$ meets
segment $DC$ again at $P$. Find $\angle APD$.

## Solution

**Answer.** $22.5^\circ$.

Choose coordinates $E=(0,0)$, $B=(1,1)$, $A=(-a,0)$, $C=(c,0)$ and
$D=(-d,-d)$, with $a,c,d>0$. Thus $2d^2=1$. Write
$\overrightarrow{CF}=t\overrightarrow{CB}$ and
$\overrightarrow{CP}=s\overrightarrow{CD}$, where $s<1$.

Using power at $C$ and then projecting $CA$ onto $CB$, we get
$$
s\,CD^2=t\,CB^2
=\overrightarrow{CA}\cdot\overrightarrow{CB}=(a+c)(c-1).
$$
Since $\overrightarrow{PA}=\overrightarrow{CA}-s\overrightarrow{CD}$, we have
$$
\begin{aligned}
\overrightarrow{PA}\cdot\overrightarrow{CD}
&=(a+c)(c+d)-s\,CD^2=(a+c)(1+d),\\
\det(\overrightarrow{PA},\overrightarrow{CD})&=(a+c)d.
\end{aligned}
$$
Now $PD$ points in the direction of $CD$. The positive dot product shows that
$\angle APD$ is acute, and its tangent is $d/(1+d)=\sqrt2-1$. This gives
$\angle APD=22.5^\circ$. $\square$
-/

namespace Bariz.Turkey.JTST2013.P7

open Real

public abbrev Point := ℝ × ℝ

/-- For an acute angle we can read its measure from the tangent. -/
@[expose] public def Angle (u v : Point) (θ : ℝ) : Prop :=
  let dot := u.1 * v.1 + u.2 * v.2
  0 < dot ∧ arctan (|u.1 * v.2 - u.2 * v.1| / dot) = θ

/-- Restricting a circle equation to a line through C gives this quadratic.
With the first intersection at parameter 1, the second gives the power. -/
private lemma power {l m k t : ℝ} (ne : t ≠ 1) (first : l + m + k = 0)
    (second : l * t ^ 2 + m * t + k = 0) : t * l = k := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination second - t * first

private lemma eighth {d : ℝ} (hd : 0 < d) (len : 2 * d ^ 2 = 1) :
    arctan (d / (1 + d)) = π / 8 := by
  let t := d / (1 + d)
  have h : t * t < 1 := by
    unfold t
    field_simp
    linarith
  have e : t + t = 1 - t * t := by
    unfold t
    field_simp
    linarith
  have double := arctan_add h
  rw [div_eq_one_iff_eq (by linarith : 1 - t * t ≠ 0) |>.mpr e, arctan_one] at double
  change arctan t = _
  linarith

/-- The linear coefficients along CB and CD are u and v. The constant k
is the same since both lines start at C. -/
public theorem solution {a c d t s u v k : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (len : 2 * d ^ 2 = 1)
    (hf : t ≠ 1) (hp : s < 1)
    (foot : (-(a + c) - t * (1 - c)) * (1 - c) - t = 0)
    (atB : ((1 - c) ^ 2 + 1) + u + k = 0)
    (atF : ((1 - c) ^ 2 + 1) * t ^ 2 + u * t + k = 0)
    (atD : ((c + d) ^ 2 + d ^ 2) + v + k = 0)
    (atP : ((c + d) ^ 2 + d ^ 2) * s ^ 2 + v * s + k = 0) :
    Angle (-(a + c) + s * (c + d), s * d) (-(c + d), -d) (π / 8) := by
  have dot : (-(a + c) + s * (c + d)) * -(c + d) + s * d * -d =
      (a + c) * (1 + d) := by
    linear_combination foot + power hf atB atF - power hp.ne atD atP
  have det : (-(a + c) + s * (c + d)) * -d - s * d * -(c + d) = (a + c) * d := by
    ring
  dsimp [Angle]
  rw [dot, det, abs_of_pos (by positivity), mul_div_mul_left _ _ (by positivity : a + c ≠ 0)]
  exact ⟨by positivity, eighth hd len⟩

end Bariz.Turkey.JTST2013.P7
