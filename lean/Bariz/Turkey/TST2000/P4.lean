module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2000, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396242p2203317)

## Restatement

Show that every triangular prism of infinite length admits a plane
section that is an equilateral triangle.

## Solution

Take a section perpendicular to the parallel edges, with vertices
$A,B,C$. Label them so $BC=c$ is the longest side and put $AB=a$,
$AC=b$. Shift $B,C$ along their respective edges by distances
$$
x(t)=\sqrt{c^2-a^2+t^2},\qquad y(t)=\sqrt{c^2-b^2+t^2}.
$$
For $t=\pm c$ both distances belong to $[c,2c]$. Hence the continuous
function $x(t)-y(t)-t$ is nonnegative at $-c$ and nonpositive at $c$.
Choose a zero by the intermediate value theorem. The new squared
side lengths are then
$$
a^2+x^2=b^2+y^2=c^2+(x-y)^2=c^2+t^2.
$$
The three lifted vertices determine a plane since their projections
are noncollinear. It meets each edge once and cuts out the desired
equilateral triangle. $\square$
-/

namespace Bariz.Turkey.TST2000.P4

open Real

private noncomputable def lift (a c t : ℝ) := √(c ^ 2 - a ^ 2 + t ^ 2)

private lemma square {a c : ℝ} (ha : 0 < a) (h : a ≤ c) (t : ℝ) :
    lift a c t ^ 2 = c ^ 2 - a ^ 2 + t ^ 2 := by
  unfold lift
  exact sq_sqrt (add_nonneg (sub_nonneg.mpr (by gcongr)) (sq_nonneg t))

private lemma ends {a c t : ℝ} (ha : 0 < a) (h : a ≤ c) (e : t ^ 2 = c ^ 2) :
    c ≤ lift a c t ∧ lift a c t ≤ 2 * c := by
  have hc := ha.trans_le h
  have pos : 0 ≤ lift a c t := sqrt_nonneg _
  have sq := square ha h t
  constructor <;> nlinarith

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (ac : a ≤ c) (bc : b ≤ c) :
    ∃ x y : ℝ, a ^ 2 + x ^ 2 = b ^ 2 + y ^ 2 ∧ b ^ 2 + y ^ 2 = c ^ 2 + (x - y) ^ 2 := by
  have lo : -c ≤ c := by linarith
  have cont (u : ℝ) : Continuous (lift u c) :=
    (continuous_const.add (continuous_id.pow 2)).sqrt
  obtain ⟨t, _, eq⟩ := intermediate_value_Icc' lo
    (f := fun t => lift a c t - lift b c t - t)
    (((cont a).sub (cont b)).sub continuous_id).continuousOn
    (show 0 ∈ Set.Icc _ _ from
      ⟨by linarith [(ends ha ac (t := c) rfl).2, (ends hb bc (t := c) rfl).1],
       by linarith [(ends ha ac (neg_sq c)).1, (ends hb bc (neg_sq c)).2]⟩)
  have diff : lift a c t - lift b c t = t := sub_eq_zero.mp eq
  refine ⟨lift a c t, lift b c t, ?_, ?_⟩
  · linarith [square ha ac t, square hb bc t]
  · rw [diff, square hb bc]
    ring

end Bariz.Turkey.TST2000.P4
