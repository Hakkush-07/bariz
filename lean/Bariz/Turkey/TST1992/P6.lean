module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1992, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396511p2204951)

## Restatement

A disk of radius $4$ contains $251$ distinct points.
Prove that there is a disk of radius $1$ containing at least
$11$ of these points.

## Solution

Draw an open unit disk about each of the $251$ points. The sum of
their areas, counting overlaps, is $251\pi$. All of them lie in
the disk of radius $5$ concentric with the original one. If every
point were covered at most ten times, that sum would be at most
$10\cdot25\pi=250\pi$, a contradiction. Center a unit disk at
a point covered at least eleven times. By symmetry of distance it
contains the centers of those disks. $\square$
-/

namespace Bariz.Turkey.TST1992.P6

open MeasureTheory Metric Real

private noncomputable def disk (o : EuclideanSpace ℝ (Fin 2)) (r h : ℝ) :=
  (ball o r).indicator (fun _ => h)

private lemma finite (o : EuclideanSpace ℝ (Fin 2)) (r h : ℝ) : Integrable (disk o r h) := by
  rw [disk, integrable_indicator_iff measurableSet_ball]
  exact integrableOn_const measure_ball_lt_top.ne

private lemma area (o : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (h : ℝ) :
    (∫ x, disk o r h x) = r ^ 2 * π * h := by
  unfold disk
  rw [integral_indicator_const h measurableSet_ball, measureReal_def,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]

public theorem solution (o : EuclideanSpace ℝ (Fin 2)) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (size : S.card = 251) (inside : ∀ p ∈ S, dist p o ≤ 4) :
    ∃ x, 11 ≤ (S.filter fun p => dist x p < 1).card := by
  by_contra! small
  have bound : (fun x => ∑ p ∈ S, disk p 1 1 x) ≤ disk o 5 10 := by
    intro x
    change _ ≤ (ball o 5).indicator (fun _ => (10 : ℝ)) x
    by_cases near : x ∈ ball o 5
    · rw [Set.indicator_of_mem near]
      have hn : (S.filter fun p => dist x p < 1).card ≤ 10 := Nat.le_of_lt_succ (small x)
      simp only [disk, Set.indicator, mem_ball, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact_mod_cast hn
    · rw [Set.indicator_of_notMem near]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      apply Set.indicator_of_notMem
      intro h
      apply near
      rw [mem_ball] at h ⊢
      linarith only [dist_triangle x p o, inside p hp, h]
  have integrable : ∀ p ∈ S, Integrable (disk p 1 1) := fun p _ => finite p 1 1
  have total := integral_mono (integrable_finsetSum S integrable) (finite o 5 10) bound
  rw [integral_finsetSum S integrable, area o (by norm_num)] at total
  simp only [area _ (show (0 : ℝ) ≤ 1 by norm_num), Finset.sum_const,
    nsmul_eq_mul, size] at total
  norm_num at total
  linarith [pi_pos]

end Bariz.Turkey.TST1992.P6
