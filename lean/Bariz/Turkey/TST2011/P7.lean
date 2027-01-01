module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2011, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419818p2370455)

## Restatement

Let $K$ be an interior point of an acute triangle $ABC$. The points
$A,R,B,P,C,Q$ lie in this order on its circumcircle $\Gamma$.
The circle through $K$ tangent to $\Gamma$ at $A$ meets $AP$ again
at $A_1$. Define $B_1,C_1$ similarly using $BQ,CR$. Prove that
$$
\min\left\{\frac{PA_1}{AA_1},\frac{QB_1}{BB_1},\frac{RC_1}{CC_1}\right\}\le1.
$$

## Solution

Take the circumcircle to be the unit circle centered at the origin.
Since $K$ lies in $ABC$, the number $K\cdot K$ is a weighted average
of $A\cdot K,B\cdot K,C\cdot K$. Suppose $A\cdot K\le K\cdot K$.

The circle through $K$ tangent at $A$ is the image of $\Gamma$ under
a homothety centered at $A$, with ratio $t>0$. Its center is $(1-t)A$
and its radius is $t$. Hence
$$
2t(1-A\cdot K)=1-2A\cdot K+K\cdot K\ge1-A\cdot K>0.
$$
Thus $t\ge1/2$. Since the homothety takes $P$ to $A_1$, we get
$PA_1/AA_1=|1-t|/t\le1$, as required. $\square$
-/

namespace Bariz.Turkey.TST2011.P7

public abbrev Point := ℝ × ℝ

@[expose] public def dot (X Y : Point) : ℝ := X.1 * Y.1 + X.2 * Y.2

@[expose] public def Tangent (K A : Point) (t : ℝ) : Prop :=
  dot A A = 1 ∧ 0 < t ∧
  (K.1 - (1 - t) * A.1) ^ 2 + (K.2 - (1 - t) * A.2) ^ 2 = t ^ 2

private lemma ratio {K A : Point} {t : ℝ} (h : Tangent K A t)
    (inside : dot K K < 1) (small : dot A K ≤ dot K K) : |1 - t| / t ≤ 1 := by
  obtain ⟨unit, ht, circle⟩ := h
  have eq : (2 * t - 1) * (1 - dot A K) = dot K K - dot A K := by
    unfold dot at *
    linear_combination (1 - t) ^ 2 * unit - circle
  have ge : 0 ≤ 2 * t - 1 :=
    nonneg_of_mul_nonneg_left (eq.symm ▸ sub_nonneg.mpr small) (sub_pos.mpr (small.trans_lt inside))
  rw [div_le_iff₀ ht, one_mul, abs_le]
  constructor <;> linarith

public theorem solution {A B C K : Point} {a b c x y z : ℝ}
    (inside : dot K K < 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (sum : x + y + z = 1)
    (kx : K.1 = x * A.1 + y * B.1 + z * C.1) (ky : K.2 = x * A.2 + y * B.2 + z * C.2)
    (ta : Tangent K A a) (tb : Tangent K B b) (tc : Tangent K C c) :
    min (|1 - a| / a) (min (|1 - b| / b) (|1 - c| / c)) ≤ 1 := by
  rw [min_le_iff, min_le_iff]
  by_cases ha : dot A K ≤ dot K K
  · exact .inl (ratio ta inside ha)
  by_cases hb : dot B K ≤ dot K K
  · exact .inr (.inl (ratio tb inside hb))
  refine .inr (.inr (ratio tc inside ?_))
  by_contra! hc
  have avg : dot K K = x * dot A K + y * dot B K + z * dot C K := by
    unfold dot
    linear_combination K.1 * kx + K.2 * ky
  have one := congrArg (· * dot K K) sum
  linarith only [one, avg, mul_lt_mul_of_pos_left (lt_of_not_ge ha) hx,
    mul_lt_mul_of_pos_left (lt_of_not_ge hb) hy, mul_lt_mul_of_pos_left hc hz]

end Bariz.Turkey.TST2011.P7
