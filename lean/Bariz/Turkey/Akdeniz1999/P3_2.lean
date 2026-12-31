module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1999, High School 3, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192238p5819964)

## Restatement

Find all pairs of real numbers $(x,y)$ satisfying
$$
x^7+y^7=x^4+y^4.
$$

## Solution

**Answer.** The origin and the pairs
$$
(x,y)=(ts,(1-t)s),\qquad
s=\sqrt[3]{\frac{t^4+(1-t)^4}{t^7+(1-t)^7}},\qquad t\in\mathbb R.
$$

Indeed, if $x+y=0$, then $x^4+y^4=0$ and $x=y=0$.
Otherwise put $s=x+y$ and $t=x/s$. Substituting and canceling $s^4$ gives
$$
s^3\big(t^7+(1-t)^7\big)=t^4+(1-t)^4.
$$
Since $t>-(1-t)$, the coefficient of $s^3$ is positive.
This determines $s$ uniquely, and conversely the resulting pair works for
every real $t$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P3_2

@[expose] public noncomputable def scale (t : ℝ) :=
  ((t ^ 4 + (1 - t) ^ 4) / (t ^ 7 + (1 - t) ^ 7)) ^ ((3 : ℝ)⁻¹)

private lemma positive (t : ℝ) : 0 < t ^ 7 + (1 - t) ^ 7 := by
  have odd : Odd (7 : ℕ) := ⟨3, rfl⟩
  have e : (-(1 - t)) ^ 7 < t ^ 7 := odd.strictMono_pow (by linarith : -(1 - t) < t)
  rw [odd.neg_pow] at e
  linarith

private lemma cube (t : ℝ) :
    scale t ^ 3 * (t ^ 7 + (1 - t) ^ 7) = t ^ 4 + (1 - t) ^ 4 := by
  have hp := positive t
  have nonneg : 0 ≤ (t ^ 4 + (1 - t) ^ 4) / (t ^ 7 + (1 - t) ^ 7) := by positivity
  have e := Real.rpow_inv_natCast_pow nonneg (show (3 : ℕ) ≠ 0 by decide)
  simp only [Nat.cast_ofNat] at e
  unfold scale
  rw [e, div_mul_cancel₀ _ hp.ne']

private lemma substitute (t s : ℝ) :
    (t * s) ^ 7 + ((1 - t) * s) ^ 7 = (t * s) ^ 4 + ((1 - t) * s) ^ 4 ↔
    s ^ 4 * (s ^ 3 * (t ^ 7 + (1 - t) ^ 7)) = s ^ 4 * (t ^ 4 + (1 - t) ^ 4) := by
  rw [show (t * s) ^ 7 + ((1 - t) * s) ^ 7 =
        s ^ 4 * (s ^ 3 * (t ^ 7 + (1 - t) ^ 7)) by ring,
      show (t * s) ^ 4 + ((1 - t) * s) ^ 4 = s ^ 4 * (t ^ 4 + (1 - t) ^ 4) by ring]

public theorem solution (x y : ℝ) :
    x ^ 7 + y ^ 7 = x ^ 4 + y ^ 4 ↔
      (x = 0 ∧ y = 0) ∨ ∃ t : ℝ, x = t * scale t ∧ y = (1 - t) * scale t := by
  constructor
  · intro h
    by_cases zero : x + y = 0
    · have hy : y = -x := by linarith
      rw [hy] at h
      have hx : x = 0 := by
        by_contra ne
        linarith [show 0 < x ^ 4 by positivity]
      exact Or.inl ⟨hx, by linarith⟩
    let t := x / (x + y)
    have ex : t * (x + y) = x := div_mul_cancel₀ _ zero
    have ey : (1 - t) * (x + y) = y := by linarith
    have eq := (substitute t (x + y)).mp (by rw [ex, ey, h])
    have same : x + y = scale t := by
      have odd : Odd (3 : ℕ) := ⟨1, rfl⟩
      apply odd.strictMono_pow.injective
      apply mul_right_cancel₀ (positive t).ne'
      exact (mul_left_cancel₀ (pow_ne_zero 4 zero) eq).trans (cube t).symm
    exact Or.inr ⟨t, by rw [← same, ex], by rw [← same, ey]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
    · norm_num
    · exact (substitute t _).mpr (by rw [cube])

end Bariz.Turkey.Akdeniz1999.P3_2
