module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2015, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1284753p6769639)

## Restatement

Let $a\ge b\ge0$ be real numbers. Find the area of the region
$$
K=\{(x,y)\in\mathbb R^2:x\ge y\ge0,\ x^n+y^n\le a^n+b^n
\text{ for every positive integer }n\}.
$$

## Solution

**Answer.** $\dfrac{a^2+2ab-b^2}{4}$.

Taking $n=1$ gives $x+y\le a+b$. We also have $x\le a$, since otherwise
$x^n>2a^n\ge a^n+b^n$ for all sufficiently large $n$.

Conversely suppose $0\le y\le x\le a$ and $x+y\le a+b$. If $y\le b$,
the power inequalities are clear. Otherwise $a-x\ge y-b>0$ and
$a\ge x\ge y\ge b$. Thus
$$
a^n-x^n=(a-x)\sum_{i=0}^{n-1}a^ix^{n-1-i}
\ge (y-b)\sum_{i=0}^{n-1}y^ib^{n-1-i}=y^n-b^n.
$$

So we take the triangle bounded by $y=0$, $y=x$ and $x+y=a+b$, and cut off
the part to the right of $x=a$. The latter is a right triangle with both
legs of length $b$. The required area is
$$
\frac{(a+b)^2}4-\frac{b^2}2=\frac{a^2+2ab-b^2}4.
$$
$\square$
-/

namespace Bariz.Turkey.GTST2015.P5

open MeasureTheory Set

@[expose] public def region (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ n : ℕ, 0 < n → p.1 ^ n + p.2 ^ n ≤ a ^ n + b ^ n}

variable {a b x y : ℝ}

private lemma first_bound (hb : 0 ≤ b) (ba : b ≤ a) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n + y ^ n ≤ a ^ n + b ^ n) : x ≤ a := by
  by_contra! gt
  have hx := lt_of_le_of_lt (hb.trans ba) gt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show a / x < 1 by rwa [div_lt_one hx])
  have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn)
  rw [div_pow, div_lt_iff₀ (pow_pos hx _)] at hn
  linarith [h n pos, pow_le_pow_left₀ hb ba n, pow_nonneg hy n]

private lemma powers (hb : 0 ≤ b) (hy : 0 ≤ y) (yx : y ≤ x) (xa : x ≤ a)
    (sum : x + y ≤ a + b) (n : ℕ) : x ^ n + y ^ n ≤ a ^ n + b ^ n := by
  have hx := hy.trans yx
  rcases le_total y b with yb | by'
  · exact add_le_add (pow_le_pow_left₀ hx xa n) (pow_le_pow_left₀ hy yb n)
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul (pow_le_pow_left₀ hb (by'.trans (yx.trans xa)) n)
      (show y - b ≤ a - x by linarith) (sub_nonneg.mpr by')
      (pow_nonneg (hx.trans xa) n)
    have h₂ := mul_le_mul_of_nonneg_right yx
      (sub_nonneg.mpr (pow_le_pow_left₀ hb by' n))
    simp only [pow_succ]
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_right ih hx]

private noncomputable def top (a b x : ℝ) := min x (a + b - x)

private lemma description (hb : 0 ≤ b) (ba : b ≤ a) :
    region a b = {p | p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc 0 (top a b p.1)} := by
  ext ⟨x, y⟩
  change (y ≤ x ∧ 0 ≤ y ∧ ∀ n : ℕ, 0 < n → x ^ n + y ^ n ≤ a ^ n + b ^ n) ↔
    x ∈ Icc 0 a ∧ y ∈ Icc 0 (min x (a + b - x))
  constructor
  · rintro ⟨yx, hy, h⟩
    refine ⟨⟨hy.trans yx, first_bound hb ba hy h⟩, hy, le_min yx ?_⟩
    have e := h 1 one_pos
    simp only [pow_one] at e
    linarith
  · rintro ⟨⟨_, xa⟩, hy, e⟩
    obtain ⟨yx, f⟩ := le_min_iff.mp e
    exact ⟨yx, hy, fun n _ => powers hb hy yx xa (by linarith) n⟩

private lemma continuous_top (a b : ℝ) : Continuous (top a b) :=
  continuous_id.min (continuous_const.sub continuous_id)

private lemma sections (hb : 0 ≤ b) (ba : b ≤ a) :
    volume (region a b) = ENNReal.ofReal (∫ x in Icc 0 a, top a b x) := by
  rw [description hb ba]
  have meas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc 0 (top a b p.1)} := by
    simp only [mem_Icc, ofPred_and]
    exact ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)).inter
      ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((continuous_top a b).measurable.comp measurable_fst)))
  have nn : 0 ≤ᵐ[volume.restrict (Icc 0 a)] top a b := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact Filter.Eventually.of_forall fun x hx =>
      le_min hx.1 (sub_nonneg.mpr (by linarith [hx.2]))
  rw [Measure.volume_eq_prod, Measure.prod_apply meas,
    ofReal_integral_eq_lintegral_ofReal (continuous_top a b).integrableOn_Icc nn,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc 0 a
  · rw [Set.indicator_of_mem hx]
    simp only [Set.preimage, mem_ofPred_eq, hx, true_and]
    change volume (Icc 0 (top a b x)) = _
    rw [Real.volume_Icc, sub_zero]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.preimage, mem_ofPred_eq, hx, false_and]
    exact measure_empty

private lemma integral (hb : 0 ≤ b) (ba : b ≤ a) :
    (∫ x in Icc 0 a, top a b x) = (a ^ 2 + 2 * a * b - b ^ 2) / 4 := by
  let m := (a + b) / 2
  have l : 0 ≤ m := by unfold m; linarith
  have r : m ≤ a := by unfold m; linarith
  have left : (∫ x in (0 : ℝ)..m, top a b x) = ∫ x in (0 : ℝ)..m, x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le l]
    intro x hx
    exact min_eq_left (by linarith [show x ≤ (a + b) / 2 from hx.2])
  have right : (∫ x in m..a, top a b x) = ∫ x in m..a, a + b - x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le r]
    intro x hx
    exact min_eq_right (by linarith [show (a + b) / 2 ≤ x from hx.1])
  have c := continuous_top a b
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hb.trans ba),
    ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 m)
      (c.intervalIntegrable m a), left, right, integral_id,
    intervalIntegral.integral_sub (f := fun _ => a + b) (g := fun x => x)
      (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    integral_id]
  unfold m
  ring

public theorem solution (hb : 0 ≤ b) (ba : b ≤ a) :
    volume (region a b) = ENNReal.ofReal ((a ^ 2 + 2 * a * b - b ^ 2) / 4) := by
  rw [sections hb ba, integral hb ba]

end Bariz.Turkey.GTST2015.P5
