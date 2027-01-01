module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1999, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h486991p2728782)

## Restatement

A cyclic quadrilateral has area $A_C$ and perimeter $P_C$.
The tangents at its vertices form a quadrilateral circumscribed
about the same circle, of area $A_T$ and perimeter $P_T$.
Prove that
$$
\frac{A_C}{A_T}\ge\left(\frac{P_C}{P_T}\right)^2.
$$

## Solution

Scale the circle to radius $1$. Let $\theta_i$ be half the central
angles of the four consecutive arcs. Since the tangents bound a
quadrilateral containing the circle, $0<\theta_i<\pi/2$. Put
$s_i=\sin\theta_i$, $c_i=\cos\theta_i$ and $t_i=\tan\theta_i$.
Each chord has length $2s_i$ and distance $c_i$ from the center,
while each of the two tangent segments over this arc has length $t_i$.
Consequently
$$
A_C=\sum s_ic_i,\quad P_C=2\sum s_i,\quad
A_T=\sum t_i,\quad P_T=2\sum t_i.
$$
By Cauchy–Schwarz,
$(\sum t_ic_i)^2\le(\sum t_i)(\sum t_ic_i^2)$.
Since $s_i=t_ic_i$, this is exactly the claim. $\square$
-/

namespace Bariz.Turkey.TST1999.P4

open Finset

public theorem solution {s c t : Fin 4 → ℝ} (ht : ∀ i, 0 < t i)
    (tan : ∀ i, t i * c i = s i) :
    ((2 * ∑ i, s i) / (2 * ∑ i, t i)) ^ 2 ≤ (∑ i, s i * c i) / (∑ i, t i) := by
  let S := ∑ i, s i
  let T := ∑ i, t i
  have pos : 0 < T := sum_pos (fun i _ => ht i) univ_nonempty
  have h : 0 ≤ ∑ i, (T ^ 2 * (s i * c i) - 2 * T * S * s i + S ^ 2 * t i) := by
    apply sum_nonneg
    intro i _
    rw [← tan i]
    exact (mul_nonneg (ht i).le (sq_nonneg (T * c i - S))).trans_eq (by ring)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  change (2 * S / (2 * T)) ^ 2 ≤ _ / T
  have cs : S ^ 2 ≤ (∑ i, s i * c i) * T := by
    apply le_of_mul_le_mul_left _ pos
    change 0 ≤ T ^ 2 * (∑ i, s i * c i) - 2 * T * S * S + S ^ 2 * T at h
    linarith
  field_simp
  linarith

end Bariz.Turkey.TST1999.P4
