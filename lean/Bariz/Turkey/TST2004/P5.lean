module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2004, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h490133p2748278)

## Restatement

Let $ABC$ be an acute triangle with circumcenter $O$ and let $D$ be a
point on the open minor arc $AC$ of its circumcircle. Points $P,Q$ on
$AB,BC$, respectively, satisfy $\angle ADP=\angle OBC$ and
$\angle CDQ=\angle OBA$. Prove that $\angle DPQ=\angle DOC$.

## Solution

Set $\theta=\angle DBC$ and $\phi=\angle ABD$. We have
$\angle DOC=2\theta$, $\theta+\phi=B$ and
$$
\angle ADP=90^\circ-A,\qquad \angle CDQ=90^\circ-C.
$$
Since $\angle DAP=A+\theta$ and $\angle DCQ=C+\phi$, we get
$\angle APD=90^\circ-\theta$ and $\angle DQC=90^\circ-\phi$.
By the sine rule, with $R$ the circumradius of $ABC$,
$$
PD\cos\theta=2R\sin\phi\sin(A+\theta),\qquad
QD\cos\phi=2R\sin\theta\sin(C+\phi).
$$
As $A+\theta$ and $C+\phi$ are supplementary, we obtain
$PD\sin 2\theta=QD\sin 2\phi$.

Finally $\angle PDQ=180^\circ-2B$. Thus
$\angle DPQ,\angle DQP$ sum to $2B$ and their sines are in the ratio
$\sin 2\theta:\sin 2\phi$. These conditions determine the two angles
uniquely by the sine rule and SAS similarity, giving
$\angle DPQ=2\theta=\angle DOC$. $\square$
-/

namespace Bariz.Turkey.TST2004.P5

open Real

private lemma unique_angles {α β u v : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hu : 0 < u) (hv : 0 < v) (lt : α + β < π) (sum : α + β = u + v)
    (ratio : sin α * sin v = sin β * sin u) : α = u := by
  have prod : sin (α + β) * sin (α - u) = 0 := by
    have aux : sin α * sin (α + β - u) = sin (α + β - α) * sin u := by
      rwa [show α + β - u = v by linarith, show α + β - α = β by ring]
    rw [sin_sub, sin_sub] at aux
    rw [sin_sub]
    linear_combination aux
  have zero := (mul_eq_zero.mp prod).resolve_left
    (sin_pos_of_pos_of_lt_pi (add_pos ha hb) lt).ne'
  rcases lt_trichotomy α u with h | h | h
  · have pos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith)
    rw [← neg_sub α u, sin_neg, zero] at pos
    linarith
  · exact h
  · exact ((sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith)).ne' zero).elim

public theorem solution {θ φ A C R p q α β : ℝ}
    (ht : 0 < θ) (hf : 0 < φ) (acute : θ + φ < π / 2) (tri : A + θ + φ + C = π)
    (pd : p * cos θ = 2 * R * sin φ * sin (A + θ))
    (qd : q * cos φ = 2 * R * sin θ * sin (C + φ))
    (hq : 0 < q) (ha : 0 < α) (hb : 0 < β) (sum : α + β = 2 * (θ + φ))
    (sine : p * sin α = q * sin β) : α = 2 * θ := by
  rw [show C + φ = π - (A + θ) by linarith, sin_pi_sub] at qd
  have eq : p * sin (2 * θ) = q * sin (2 * φ) := by
    rw [sin_two_mul, sin_two_mul]
    linear_combination 2 * sin θ * pd - 2 * sin φ * qd
  apply unique_angles (v := 2 * φ) ha hb (by positivity) (by positivity)
    (by linarith) (by linarith)
  apply mul_left_cancel₀ hq.ne'
  linear_combination sin (2 * θ) * sine - sin α * eq

end Bariz.Turkey.TST2004.P5
