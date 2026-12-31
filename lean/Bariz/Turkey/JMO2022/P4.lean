module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2022, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983564p26754326)

## Restatement

Let $ABCD$ be a parallelogram and let $P$ lie on the open arc $BC$ of
$(ABC)$ not containing $A$. Take $Q$ on the ray $AC$ beyond $C$ such that
$\angle PBC=\angle CDQ$. Prove that $(APQ)$ is tangent to $AB$.

## Solution

The notation for $AC$ is incomplete in the archived statement. The angle
condition alone can give two choices on the ray. For example, in the unit square
$A=(0,0)$, $B=(1,0)$, $C=(1,1)$, $D=(0,1)$, take
$P=(6/5,3/5)$. Both $Q=(3/4,3/4)$ and $Q=(3/2,3/2)$ give the required
angle, whose tangent is $1/3$. The circle through $A,P$ tangent to $AB$
at $A$ has equation $x^2+y^2=3y$, so only the latter point works.
This is why we take $Q$ beyond $C$.

By cyclicity, $\angle PAQ=\angle PBC=\angle CDQ$. Also
$\angle ABP=\angle QDA$ since $AB\parallel CD$ and $BC\parallel AD$,
and $\angle APB=\angle ACB=\angle QAD$. Thus
$\triangle ABP\sim\triangle QDA$, whence
$$
\frac{PA}{AQ}=\frac{AB}{DQ}=\frac{CD}{DQ}.
$$
It follows that $\triangle PAQ\sim\triangle CDQ$. Therefore
$\angle AQP=\angle DQC=\angle DQA=\angle BAP$, which proves the
tangency. $\square$
-/

namespace Bariz.Turkey.JMO2022.P4

/-- A=(0,0), B=(1,0), D=(d,h), C=(d+1,h), P=(p,q), Q=tC.
The common circumcircle has equation x²+y²=x+vy. The angle condition
uses the cotangents, with both determinants positive on this branch. -/
public structure Figure (d h p q t v : ℝ) : Prop where
  height : 0 < h
  arc : 0 < (p - 1) * h - q * d
  ray : 1 < t
  onC : (d + 1) ^ 2 + h ^ 2 = d + 1 + v * h
  onP : p ^ 2 + q ^ 2 = p + v * q
  angle : ((p - 1) * d + q * h) / ((p - 1) * h - q * d) =
    (t * (d + 1) - d) / ((t - 1) * h)

/-- A circle tangent to AB at A has equation x²+y²=sy. -/
public theorem solution {d h p q t v : ℝ} (f : Figure d h p q t v) :
    ∃ s : ℝ, 0 < s ∧ p ^ 2 + q ^ 2 = s * q ∧
      (t * (d + 1)) ^ 2 + (t * h) ^ 2 = s * (t * h) := by
  have hh := f.height
  have ht := sub_pos.mpr f.ray
  have cot := (div_eq_div_iff f.arc.ne' (mul_pos ht hh).ne').mp f.angle
  have cyclic : ((p - 1) * d + q * h) * (p * h - (d + 1) * q) =
      ((d + 1) * p + h * q) * ((p - 1) * h - q * d) := by
    linear_combination q * f.onC - h * f.onP
  have pac : ((d + 1) * p + h * q) * ((t - 1) * h) =
      (t * (d + 1) - d) * (p * h - (d + 1) * q) := by
    apply mul_left_cancel₀ f.arc.ne'
    linear_combination (p * h - (d + 1) * q) * cot - (t - 1) * h * cyclic
  have link : h * (p ^ 2 + q ^ 2) = t * ((d + 1) ^ 2 + h ^ 2) * q := by
    linear_combination h * f.onP - q * f.onC - pac
  have pos : 0 < t := by linarith
  refine ⟨t * ((d + 1) ^ 2 + h ^ 2) / h, by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hh.ne']
    linear_combination link
  · rw [div_mul_eq_mul_div, eq_div_iff hh.ne']
    ring

end Bariz.Turkey.JMO2022.P4
