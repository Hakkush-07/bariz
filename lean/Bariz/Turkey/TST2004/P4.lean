module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2004, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h490132p2748277)

## Restatement

Let $\alpha$ be a real number with $\sin\alpha=3/5$ and let
$x=5^{2003}\sin(2004\alpha)$. Find all possible values of $x-\lfloor x\rfloor$.

## Solution

Put $a_n=5^n\sin(n\alpha)$. Then $a_0=0$, $a_1=3$, and the addition
formulas give
$$a_{n+2}=10\cos\alpha\cdot a_{n+1}-25a_n.$$
Since $\cos\alpha=\pm4/5$, we see that all $a_n$ are integers and
$$
5x=a_{2004}\equiv3(\pm8)^{2003}\equiv\pm1\pmod5.
$$
Thus the answers are $1/5$ and $4/5$. Both occur, since replacing
$\alpha$ by $\pi-\alpha$ changes the sign of its cosine and preserves
its sine. $\square$
-/

namespace Bariz.Turkey.TST2004.P4

open Real

private noncomputable def a (α : ℝ) (n : ℕ) := 5 ^ n * sin (n * α)

private lemma step (α : ℝ) (n : ℕ) :
    a α (n + 2) = 10 * cos α * a α (n + 1) - 25 * a α n := by
  have e : sin (((n : ℝ) + 2) * α) =
      2 * cos α * sin ((n + 1 : ℝ) * α) - sin (n * α) := by
    rw [show ((n : ℝ) + 2) * α = (n + 1 : ℝ) * α + α by ring,
      show (n : ℝ) * α = (n + 1 : ℝ) * α - α by ring, sin_add, sin_sub]
    ring
  unfold a
  rw [Nat.cast_add, Nat.cast_ofNat, e, Nat.cast_add, Nat.cast_one, pow_add, pow_succ]
  ring

private lemma recurrence {α : ℝ} (hs : sin α = 3 / 5) {c : ℤ} (hc : 10 * cos α = c)
    (n : ℕ) : ∃ u v : ℤ, a α n = u ∧ a α (n + 1) = v ∧ 5 ∣ v - 3 * c ^ n := by
  induction n with
  | zero => exact ⟨0, 3, by simp [a], by simp [a, hs]; ring, by simp⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, k, hk⟩ := ih
    refine ⟨v, c * v - 25 * u, hv, ?_, c * k - 5 * u, ?_⟩
    · rw [step, hu, hv, hc]
      push_cast
      ring
    · rw [pow_succ]
      linarith only [congrArg (c * ·) hk]

private lemma value {α : ℝ} (hs : sin α = 3 / 5) {c r : ℤ} (hc : 10 * cos α = c)
    (hr : 5 ∣ 3 * c ^ 2003 - r) (hr₀ : 0 ≤ r) (hr₅ : r < 5) :
    Int.fract (5 ^ 2003 * sin (2004 * α)) = (r : ℝ) / 5 := by
  obtain ⟨_, v, _, hv, d⟩ := recurrence hs hc 2003
  have he : 5 ∣ v - r := by
    rw [← sub_add_sub_cancel v (3 * c ^ 2003) r]
    exact dvd_add d hr
  obtain ⟨k, hk⟩ := he
  unfold a at hv
  rw [pow_succ, show (↑(2003 + 1 : ℕ) : ℝ) = 2004 by norm_num,
    mul_comm _ (5 : ℝ), mul_assoc] at hv
  refine Int.fract_eq_iff.mpr ⟨div_nonneg (by exact_mod_cast hr₀) (by norm_num),
    (div_lt_one (by norm_num)).mpr (by exact_mod_cast hr₅), k, ?_⟩
  have ek : (v : ℝ) - r = 5 * k := by exact_mod_cast hk
  rw [← hv] at ek
  generalize 5 ^ 2003 * sin (2004 * α) = x at ek ⊢
  linarith

public theorem solution (y : ℝ) :
    (∃ α : ℝ, sin α = 3 / 5 ∧
      let x := 5 ^ 2003 * sin (2004 * α)
      x - ⌊x⌋ = y) ↔ y = 1 / 5 ∨ y = 4 / 5 := by
  have pos (α : ℝ) (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
      Int.fract (5 ^ 2003 * sin (2004 * α)) = 1 / 5 := by
    simpa only [Int.cast_one] using value hs (c := 8) (r := 1)
      (by rw [hc]; norm_num) (by decide +kernel) (by decide) (by decide)
  have neg (α : ℝ) (hs : sin α = 3 / 5) (hc : cos α = -(4 / 5)) :
      Int.fract (5 ^ 2003 * sin (2004 * α)) = 4 / 5 := by
    simpa only [Int.cast_ofNat] using value hs (c := -8) (r := 4)
      (by rw [hc]; norm_num) (by decide +kernel) (by decide) (by decide)
  constructor
  · rintro ⟨α, hs, rfl⟩
    have h := sin_sq_add_cos_sq α
    rw [hs] at h
    have eq : (cos α - 4 / 5) * (cos α + 4 / 5) = 0 := by nlinarith
    rcases mul_eq_zero.mp eq with p | m
    · exact .inl (pos α hs (by linarith))
    · exact .inr (neg α hs (by linarith))
  · let α := arcsin (3 / 5)
    have hs : sin α = 3 / 5 := sin_arcsin (by norm_num) (by norm_num)
    have hc : cos α = 4 / 5 := by
      rw [show cos α = _ from cos_arcsin (3 / 5)]
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rintro (rfl | rfl)
    · exact ⟨α, hs, pos α hs hc⟩
    · have s : sin (π - α) = 3 / 5 := (sin_pi_sub _).trans hs
      exact ⟨π - α, s, neg _ s (by rw [cos_pi_sub, hc])⟩

end Bariz.Turkey.TST2004.P4
