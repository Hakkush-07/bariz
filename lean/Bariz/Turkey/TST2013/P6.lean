module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2013, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527851p3000065)

## Restatement

Let $x,y,z\in[-2,2]$ satisfy $x^2+y^2+z^2+xyz=4$. Find the least real
number $K$ for which
$$
\frac{z(xz+yz+y)}{xy+y^2+z^2+1}\le K
$$
always holds.

## Solution

**Answer.** $1$.

First, four times the denominator is $(x+2y)^2+4z^2+4-x^2$. This is
positive, since equality would require $x^2=4$, $z=0$ and $x+2y=0$,
contrary to the hypothesis.

Set $p=4-x^2$, $q=4-z^2$ and $r=2y+xz$. Then $p,q\ge0$ and
$$
pq-r^2=4(4-x^2-y^2-z^2-xyz)=0.
$$
Hence $p+qz^2\ge2rz$ by AM–GM. Completing the square, we get
$$
4\big(xy+y^2+z^2+1-z(xz+yz+y)\big)
=(x+2y-z^2)^2+p+qz^2-2rz\ge0.
$$
Finally, take $x=(1+\sqrt5)/2$ and $y=z=1-x$. Using $x^2=x+1$
we check that the constraint holds and the fraction equals $1$. $\square$
-/

namespace Bariz.Turkey.TST2013.P6

private lemma amgm {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p * q = r ^ 2) (z : ℝ) :
    2 * r * z ≤ p + q * z ^ 2 := by
  rcases hp.eq_or_lt with zero | pos
  · rw [← zero, zero_mul] at h
    have hr : r = 0 := by nlinarith
    rw [hr, mul_zero, zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ pos
  linarith only [sq_nonneg (p - r * z), congrArg (fun x => x * z ^ 2) h]

private lemma denominator {x y z : ℝ} (hx : x ^ 2 ≤ 4)
    (h : x ^ 2 + y ^ 2 + z ^ 2 + x * y * z = 4) :
    0 < x * y + y ^ 2 + z ^ 2 + 1 := by
  by_contra! neg
  have s := sq_nonneg (x + 2 * y)
  have hz : z = 0 := by nlinarith
  rw [hz] at h neg
  nlinarith [sq_nonneg y]

private lemma upper {x y z : ℝ} (hx : -2 ≤ x ∧ x ≤ 2) (hz : -2 ≤ z ∧ z ≤ 2)
    (h : x ^ 2 + y ^ 2 + z ^ 2 + x * y * z = 4) :
    z * (x * z + y * z + y) / (x * y + y ^ 2 + z ^ 2 + 1) ≤ 1 := by
  have px : 0 ≤ 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have pz : 0 ≤ 4 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have prod : (4 - x ^ 2) * (4 - z ^ 2) = (2 * y + x * z) ^ 2 := by linear_combination -4 * h
  rw [div_le_one (denominator (by linarith) h)]
  linarith only [amgm px pz prod z, sq_nonneg (x + 2 * y - z ^ 2)]

@[expose] public def Works (K : ℝ) : Prop :=
  ∀ x y z : ℝ, (-2 ≤ x ∧ x ≤ 2) → (-2 ≤ y ∧ y ≤ 2) → (-2 ≤ z ∧ z ≤ 2) →
    x ^ 2 + y ^ 2 + z ^ 2 + x * y * z = 4 →
      z * (x * z + y * z + y) / (x * y + y ^ 2 + z ^ 2 + 1) ≤ K

public theorem solution : IsLeast {K | Works K} 1 := by
  refine ⟨fun _ _ _ hx _ hz h => upper hx hz h, ?_⟩
  intro K hK
  let t := (1 + Real.sqrt 5) / 2
  have ht : t ^ 2 = t + 1 := by
    unfold t
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have a : -2 ≤ t ∧ t ≤ 2 := by constructor <;> nlinarith
  have b : -2 ≤ 1 - t ∧ 1 - t ≤ 2 := by constructor <;> nlinarith
  have h : t ^ 2 + (1 - t) ^ 2 + (1 - t) ^ 2 + t * (1 - t) * (1 - t) = 4 := by
    linear_combination (t + 2) * ht
  have bound := hK t (1 - t) (1 - t) a b b h
  refine le_trans ?_ bound
  rw [le_div_iff₀ (denominator (by nlinarith [a.1, a.2]) h)]
  linarith only [ht]

end Bariz.Turkey.TST2013.P6
