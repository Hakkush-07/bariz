module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2022, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802966p24699199)

## Restatement

Let $x,y,z$ be positive real numbers satisfying $xyz=1$ and
$$
\frac yz(y-x^2)+\frac zx(z-y^2)+\frac xy(x-z^2)=0.
$$
Find the minimum possible ratio of the sum of the largest and smallest
of $x,y,z$ to their median.

## Solution

Using $xyz=1$, the left hand side of the second equation factors as
$$
\left(\frac{x^2}y-1\right)\left(\frac{y^2}z-1\right)
\left(\frac{z^2}x-1\right).
$$
Cyclically relabelling if necessary, take $y^2=z$. Thus
$(x,y,z)=(1/t^3,t,t^2)$ for some $t>0$. Whether $t\le1$ or $t\ge1$,
the median is $t$. By AM–GM the desired ratio is
$$
t+\frac1{t^4}=\frac t4+\frac t4+\frac t4+\frac t4+\frac1{t^4}
\ge\frac54\sqrt[5]4.
$$
Equality holds for $t=\sqrt[5]4$, giving the minimum. $\square$
-/

namespace Bariz.Turkey.GTST2022.P6

@[expose] public noncomputable def ratio (x y z : ℝ) :=
  let s := min x (min y z) + max x (max y z)
  s / (x + y + z - s)

@[expose] public def Valid (x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x * y * z = 1 ∧
    y / z * (y - x ^ 2) + z / x * (z - y ^ 2) + x / y * (x - z ^ 2) = 0

private lemma cyclic (x y z : ℝ) : ratio x y z = ratio y z x := by
  have lo : min x (min y z) = min y (min z x) := by
    rw [min_comm x, min_assoc]
  have hi : max x (max y z) = max y (max z x) := by
    rw [max_comm x, max_assoc]
  unfold ratio
  rw [lo, hi, show x + y + z = y + z + x by ring]

private lemma factor {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (prod : x * y * z = 1) :
    y / z * (y - x ^ 2) + z / x * (z - y ^ 2) + x / y * (x - z ^ 2) = 0 ↔
      x ^ 2 = y ∨ y ^ 2 = z ∨ z ^ 2 = x := by
  have eq : (x ^ 2 / y - 1) * ((y ^ 2 / z - 1) * (z ^ 2 / x - 1)) =
      y / z * (y - x ^ 2) + z / x * (z - y ^ 2) + x / y * (x - z ^ 2) +
        (x * y * z - 1) := by
    field_simp
    ring
  rw [prod, sub_self, add_zero] at eq
  rw [← eq, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
    div_eq_one_iff_eq hy.ne', div_eq_one_iff_eq hz.ne', div_eq_one_iff_eq hx.ne']

private lemma median {x y z : ℝ} (hy : 0 < y) (prod : x * y * z = 1) (sq : y ^ 2 = z) :
    ratio x y z = y + 1 / y ^ 4 := by
  subst z
  have ex : x = 1 / y ^ 3 := by
    rw [eq_div_iff (by positivity)]
    linarith
  have edge : min x (min y (y ^ 2)) + max x (max y (y ^ 2)) = x + y ^ 2 := by
    rcases le_total y 1 with h | h
    · have a : y ^ 2 ≤ y := by nlinarith
      have b : y ≤ x := by
        rw [ex, le_div_iff₀ (by positivity), ← pow_succ']
        exact pow_le_one₀ hy.le h
      rw [min_eq_right a, min_eq_right (a.trans b), max_eq_left a, max_eq_left b, add_comm]
    · have a : y ≤ y ^ 2 := by nlinarith
      have b : x ≤ y := by
        rw [ex, div_le_iff₀ (by positivity), ← pow_succ']
        exact one_le_pow₀ h
      rw [min_eq_left a, min_eq_left b, max_eq_right a, max_eq_right (b.trans a)]
  unfold ratio
  rw [edge]
  change (x + y ^ 2) / (x + y + y ^ 2 - (x + y ^ 2)) = _
  rw [show x + y + y ^ 2 - (x + y ^ 2) = y by ring, ex]
  field_simp
  ring

private lemma reduce {x y z : ℝ} (h : Valid x y z) :
    ∃ t : ℝ, 0 < t ∧ ratio x y z = t + 1 / t ^ 4 := by
  obtain ⟨hx, hy, hz, prod, eq⟩ := h
  rcases (factor hx hy hz prod).mp eq with e | e | e
  · exact ⟨x, hx, (cyclic z x y).symm.trans (median hx (by linarith) e)⟩
  · exact ⟨y, hy, median hy prod e⟩
  · exact ⟨z, hz, (cyclic x y z).trans (median hz (by linarith) e)⟩

/-- The five-term AM–GM step after clearing denominators. -/
private lemma lower {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (h : q ^ 5 = 4) :
    5 * q / 4 ≤ t + 1 / t ^ 4 := by
  have nonneg : 0 ≤ (t - q) ^ 2 * (4 * t ^ 3 + 3 * q * t ^ 2 + 2 * q ^ 2 * t + q ^ 3) := by
    positivity
  field_simp
  linarith

public theorem minimum {q : ℝ} (hq : 0 < q) (h : q ^ 5 = 4) :
    IsLeast {s | ∃ x y z : ℝ, Valid x y z ∧ ratio x y z = s} (5 * q / 4) := by
  constructor
  · have prod : 1 / q ^ 3 * q * q ^ 2 = 1 := by field_simp
    refine ⟨1 / q ^ 3, q, q ^ 2, ⟨by positivity, hq, by positivity, prod, ?_⟩, ?_⟩
    · exact (factor (by positivity) hq (by positivity) prod).mpr (Or.inr (Or.inl rfl))
    · rw [median hq prod rfl]
      field_simp
      linarith
  · rintro _ ⟨x, y, z, valid, rfl⟩
    obtain ⟨t, ht, eq⟩ := reduce valid
    rw [eq]
    exact lower ht hq h

public theorem solution :
    IsLeast {s | ∃ x y z : ℝ, Valid x y z ∧ ratio x y z = s}
      (5 * (4 : ℝ) ^ (1 / 5 : ℝ) / 4) := by
  apply minimum (by positivity)
  simpa using Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 4) (by decide : 5 ≠ 0)

end Bariz.Turkey.GTST2022.P6
