module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1998, High Schools 1 and 2, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191689p5815361)

## Restatement

Given $100$ points on a circle of radius $1$ cm, prove that there is
another point on the circle whose sum of distances to the given points
is greater than $100$ cm.

## Solution

The archived question omits the word “sum”. The discussion makes the
intended meaning clear, since any single distance is at most $2$ cm.

Choose a diameter $XY$ whose endpoints are different from all the given
points. For each given point $P$, the strict triangle inequality gives
$$
XP+YP>XY=2.
$$
Summing, the two sums of distances from $X$ and $Y$ add up to more than
$200$. Hence at least one of them exceeds $100$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P1_2_2

open Finset

/-- Vary a diameter by the rational parametrization of the unit circle. -/
private lemma diameter {n : ℕ} (p : Fin n → ℂ) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ (∀ i, x ≠ p i) ∧ (∀ i, -x ≠ p i) := by
  let slope (z : ℂ) := z.im / (1 + z.re)
  obtain ⟨t, ht⟩ := ((Set.finite_range (fun i => slope (p i))).union
    (Set.finite_range (fun i => slope (-p i)))).exists_notMem
  let x : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩
  have pos : 0 < 1 + t ^ 2 := by positivity
  have e : slope x = t := by
    have d : 1 + x.re = 2 / (1 + t ^ 2) := by
      dsimp [x]
      field_simp
      ring
    unfold slope
    rw [d]
    dsimp [x]
    field_simp
  refine ⟨x, ?_, fun i h => ht (.inl ⟨i, (congrArg slope h.symm).trans e⟩), fun i h => ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [x]
    field_simp
    ring
  · apply ht
    right
    exact ⟨i, by change slope (-p i) = t; rw [← h, neg_neg, e]⟩

private lemma strict {x p : ℂ} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) (a : x ≠ p) (b : -x ≠ p) :
    2 < ‖x - p‖ + ‖-x - p‖ := by
  have sq (z : ℂ) (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  have e : ‖x - p‖ ^ 2 + ‖-x - p‖ ^ 2 = 4 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im]
    linarith [sq x hx, sq p hp]
  have u := norm_pos_iff.mpr (sub_ne_zero.mpr a)
  have v := norm_pos_iff.mpr (sub_ne_zero.mpr b)
  nlinarith [mul_pos u v]

lemma sum_distances {n : ℕ} (hn : 0 < n) (p : Fin n → ℂ) (on : ∀ i, ‖p i‖ = 1) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ (∀ i, x ≠ p i) ∧ (n : ℝ) < ∑ i, ‖x - p i‖ := by
  obtain ⟨x, hx, a, b⟩ := diameter p
  have big : ∑ _i : Fin n, (2 : ℝ) < ∑ i, (‖x - p i‖ + ‖-x - p i‖) :=
    sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ => strict hx (on i) (a i) (b i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at big
  by_cases h : (n : ℝ) < ∑ i, ‖x - p i‖
  · exact ⟨x, hx, a, h⟩
  · exact ⟨-x, by rwa [norm_neg], b, by linarith⟩

public theorem solution (p : Fin 100 → ℂ) (on : ∀ i, ‖p i‖ = 1) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ (∀ i, x ≠ p i) ∧ 100 < ∑ i, ‖x - p i‖ := by
  simpa using sum_distances (by decide : 0 < 100) p on

end Bariz.Turkey.Akdeniz1998.P1_2_2
