module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2022, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802959p24699167)

## Restatement

Let $ABC$ be an acute triangle with circumcenter $O$. Choose $P$ on
the line $BC$ outside the segment $BC$. Reflect the second intersection
of $AP$ with $(ABC)$ across $OP$ to obtain $K$. If $M=AK\cap OP$,
prove that $\angle OMB+\angle OMC=180^\circ$.

## Solution

Take the circumcircle to be the unit circle centered at the origin and
$P=(p,0)$ with $p>1$. Write $A=(a,b)$ and denote the second intersection
of $AP$ with the circle by $(c,d)$. Then $K=(c,-d)$. Putting $M=(m,0)$,
the two collinearities give
$$
p(d-b)=ad-bc,\qquad m(d+b)=ad+bc.
$$
Multiplying and using $a^2+b^2=c^2+d^2=1$ gives $pm=1$.
Here neither factor $d-b,d+b$ vanishes, since the two secants have
unique intersections with $OP$.

Let $B=(u,v)$ and $C=(s,t)$. We may take $v,t>0$, since $P$ lies
outside the chord and $BC$ is not a diameter. Again
$$
p(t-v)=ut-sv,\qquad (ut-sv)(ut+sv)=t^2-v^2.
$$
Cancelling $t-v\ne0$ gives $ut+sv=m(t+v)$. Thus
$$
t(u-m)=-v(s-m),
$$
so the vectors $t\overrightarrow{MB}$ and $v\overrightarrow{MC}$ are
reflections in the vertical through $M$. Hence the angles they make
with $MO$ are supplementary. $\square$
-/

namespace Bariz.Turkey.GTST2022.P1

open InnerProductGeometry

/-- The x-axis is OP. The secants through P meet the unit circle
at (a,b), (c,d) and at (u,v), (s,t). K=(c,−d) and M=(m,0). -/
public structure Figure (p m a b c d u v s t : ℝ) : Prop where
  outside : 1 < p
  circle : a ^ 2 + b ^ 2 = 1 ∧ c ^ 2 + d ^ 2 = 1 ∧
    u ^ 2 + v ^ 2 = 1 ∧ s ^ 2 + t ^ 2 = 1
  heights : 0 < v ∧ 0 < t
  unique : d - b ≠ 0 ∧ d + b ≠ 0 ∧ t - v ≠ 0
  onAP : p * (d - b) = a * d - b * c
  onAK : m * (d + b) = a * d + b * c
  onBC : p * (t - v) = u * t - s * v

private lemma product {a b c d : ℝ} (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) :
    (a * d - b * c) * (a * d + b * c) = (d - b) * (d + b) := by
  linear_combination d ^ 2 * ha - b ^ 2 * hc

public theorem solution {p m a b c d u v s t : ℝ} (f : Figure p m a b c d u v s t) :
    EuclideanGeometry.angle 0 (m : ℂ) (⟨u, v⟩ : ℂ) +
      EuclideanGeometry.angle 0 (m : ℂ) (⟨s, t⟩ : ℂ) = Real.pi := by
  obtain ⟨ha, hc, hb, ht⟩ := f.circle
  obtain ⟨i, j, k⟩ := f.unique
  have inv : p * m = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero i j)
    rw [mul_mul_mul_comm, f.onAP, f.onAK, product ha hc, one_mul]
  have pm : 0 < m := pos_of_mul_pos_right (by rw [inv]; norm_num) (by linarith [f.outside] : 0 ≤ p)
  have e : t * (u - m) = -(v * (s - m)) := by
    have r : p * (u * t + s * v) = t + v := by
      apply mul_left_cancel₀ k
      rw [← mul_assoc, mul_comm _ p, f.onBC, mul_comm s v, product hb ht]
    linear_combination m * r - (u * t + s * v) * inv
  let z := t * (u - m)
  have left : t • ((⟨u, v⟩ : ℂ) - m) = (⟨z, t * v⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul, z]
  have right : v • ((⟨s, t⟩ : ℂ) - m) = (⟨-z, t * v⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul, z, e, mul_comm v t]
  have origin : (0 : ℂ) - m = m • (-1 : ℂ) := by simp
  simp only [EuclideanGeometry.angle, vsub_eq_sub, origin, angle_smul_left_of_pos _ _ pm]
  rw [← angle_smul_right_of_pos _ ((⟨u, v⟩ : ℂ) - m) f.heights.2,
    ← angle_smul_right_of_pos _ ((⟨s, t⟩ : ℂ) - m) f.heights.1, left, right]
  have mirror : angle (-1 : ℂ) (⟨z, t * v⟩ : ℂ) = angle (1 : ℂ) (⟨-z, t * v⟩ : ℂ) := by
    have len : ‖(⟨z, t * v⟩ : ℂ)‖ = ‖(⟨-z, t * v⟩ : ℂ)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [angle, angle, len]
    simp [Complex.inner]
  rw [mirror, angle_neg_left, add_sub_cancel]

end Bariz.Turkey.GTST2022.P1
