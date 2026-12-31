module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1998, High School 3, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191717p5815510)

## Restatement

There are $1998$ polygons inside a unit square. Their areas add up to
$1997.5$. Prove that some point belongs to every polygon.

## Solution

The parts of the square missed by the individual polygons have total
area $1998-1997.5=1/2$. Their union therefore has area at most $1/2$.
The remaining part, of area at least $1/2$, lies in every polygon.
$\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P3_2

open MeasureTheory Set

/-- A quantitative bound for any finite family of measurable subsets. -/
lemma overlap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (fin : μ s ≠ ⊤) {n : ℕ} (p : Fin n → Set X)
    (sub : ∀ i, p i ⊆ s) (meas : ∀ i, MeasurableSet (p i)) :
    μ.real s - (n * μ.real s - ∑ i, μ.real (p i)) ≤ μ.real (s ∩ ⋂ i, p i) := by
  have h := measureReal_iUnion_fintype_le (μ := μ) (fun i => s \ p i)
  have eq : (⋃ i, s \ p i) = s \ ⋂ i, p i := by
    ext x
    simp
  rw [eq, show (∑ i, μ.real (s \ p i)) = n * μ.real s - ∑ i, μ.real (p i) by
    simp_rw [fun i => measureReal_sdiff (sub i) (meas i) fin]
    rw [Finset.sum_sub_distrib]
    simp] at h
  have part := measureReal_sdiff_add_inter (μ := μ) (s := s) (MeasurableSet.iInter meas) fin
  linarith

public abbrev Plane := Fin 2 → ℝ

@[expose] public def square : Set Plane := Icc 0 1

public theorem solution (p : Fin 1998 → Set Plane)
    (sub : ∀ i, p i ⊆ square) (meas : ∀ i, MeasurableSet (p i))
    (area : ∑ i, volume.real (p i) = 1997.5) : ∃ x ∈ square, ∀ i, x ∈ p i := by
  have one : volume square = 1 := by simp [square, Real.volume_Icc_pi]
  have h := overlap (μ := volume) (s := square) (by simp [one]) p sub meas
  rw [area, show volume.real square = 1 by simp [Measure.real, one]] at h
  by_contra no
  have empty : square ∩ ⋂ i, p i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => no ⟨x, hx.1, mem_iInter.mp hx.2⟩
  rw [empty, measureReal_empty] at h
  norm_num at h

end Bariz.Turkey.Akdeniz1998.P3_2
