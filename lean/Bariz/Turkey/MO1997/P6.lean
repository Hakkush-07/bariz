module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1997, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433831p2451078)

## Restatement

Let $D_1,\ldots,D_n$ be rectangular boxes in space with edges
parallel to the coordinate axes and side lengths $x_i,y_i,z_i$.
Whenever at least one of $x_i<x_j$, $y_i<y_j$, $z_i<z_j$ holds,
we have $x_i\le x_j$, $y_i\le y_j$ and $z_i<z_j$. If their union
has volume $1997$, prove that some pairwise disjoint subfamily has
union of volume at least $73$.

## Solution

Select a box of maximum height $z_i$ and discard every box meeting
it. Repeat until no boxes remain. The selected boxes are pairwise
disjoint. At each step the selected box is at least as long as
every remaining box in each coordinate, by the ordering hypothesis.

Triple each side of the selected box about its center. Each discarded
box is contained in this enlargement. Indeed, its projection on each
axis meets the selected interval and extends at most one selected
interval length beyond either end.

The enlarged boxes therefore cover the original union. Their volumes
sum to $27$ times the volume of the selected union, by disjointness.
The latter volume is at least $1997/27>73$. $\square$
-/

namespace Bariz.Turkey.MO1997.P6

open MeasureTheory Set

public abbrev Space := Fin 3 → ℝ

public structure Box where
  lo : Space
  hi : Space
  valid : lo ≤ hi

@[expose] public noncomputable def width (b : Box) (k : Fin 3) := b.hi k - b.lo k

@[expose] public def region (b : Box) := Icc b.lo b.hi

private noncomputable def triple (b : Box) :=
  Icc (fun k => b.lo k - width b k) (fun k => b.hi k + width b k)

private lemma cover {a b : Box} (size : ∀ k, width a k ≤ width b k)
    (touch : ¬Disjoint (region b) (region a)) : region a ⊆ triple b := by
  obtain ⟨z, hz, hza⟩ := not_disjoint_iff.mp touch
  intro x hx
  constructor <;> intro k <;> dsimp [width] <;>
    have h := size k <;> unfold width at h <;>
    linarith only [h, hz.1 k, hz.2 k, hza.1 k, hza.2 k, hx.1 k, hx.2 k]

private lemma scale (b : Box) : volume (triple b) = 27 * volume (region b) := by
  unfold triple region
  rw [Real.volume_Icc_pi, Real.volume_Icc_pi]
  have h (k : Fin 3) : b.hi k + width b k - (b.lo k - width b k) =
      3 * (b.hi k - b.lo k) := by unfold width; ring
  simp_rw [h, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma select {n : ℕ} (D : Fin n → Box)
    (order : ∀ i j, (∃ k, width (D i) k < width (D j) k) → width (D i) 2 < width (D j) 2)
    (s : Finset (Fin n)) :
    ∃ t : Finset (Fin n), t ⊆ s ∧ (t : Set (Fin n)).PairwiseDisjoint (region ∘ D) ∧
      (⋃ i ∈ s, region (D i)) ⊆ ⋃ i ∈ t, triple (D i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, largest⟩ := s.exists_max_image (fun j => width (D j) 2) hs
    let rest := s.filter fun j => Disjoint (region (D i)) (region (D j))
    have smaller : rest ⊂ s := by
      refine Finset.filter_ssubset.mpr ⟨i, hi, ?_⟩
      exact not_disjoint_iff.mpr ⟨(D i).lo, left_mem_Icc.mpr (D i).valid,
        left_mem_Icc.mpr (D i).valid⟩
    obtain ⟨t, ht, hd, hc⟩ := ih rest smaller
    refine ⟨insert i t, Finset.insert_subset hi (ht.trans smaller.1), ?_, ?_⟩
    · rw [Finset.coe_insert, pairwiseDisjoint_insert]
      exact ⟨hd, fun j hj _ => (Finset.mem_filter.mp (ht hj)).2⟩
    · intro x hx
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp hx
      by_cases dis : Disjoint (region (D i)) (region (D j))
      · have sub : x ∈ ⋃ k ∈ t, triple (D k) :=
          hc (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, dis⟩, h⟩)
        obtain ⟨k, hk, h'⟩ := mem_iUnion₂.mp sub
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hk, h'⟩
      · have size (k : Fin 3) : width (D j) k ≤ width (D i) k :=
          le_of_not_gt fun lt => (largest j hj).not_gt (order i j ⟨k, lt⟩)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, cover size dis h⟩

public theorem solution {n : ℕ} (D : Fin n → Box)
    (order : ∀ i j, (∃ k, width (D i) k < width (D j) k) → width (D i) 2 < width (D j) 2)
    (total : volume (⋃ i, region (D i)) = 1997) :
    ∃ t : Finset (Fin n), (t : Set (Fin n)).PairwiseDisjoint (region ∘ D) ∧
      73 ≤ volume (⋃ i ∈ t, region (D i)) := by
  obtain ⟨t, _, hd, hc⟩ := select D order Finset.univ
  refine ⟨t, hd, ?_⟩
  have add := measure_biUnion_finset (μ := volume) (f := fun i => region (D i)) hd
    (fun _ _ => measurableSet_Icc)
  have bound : 1997 ≤ 27 * volume (⋃ i ∈ t, region (D i)) := by
    calc
      1997 = volume (⋃ i ∈ Finset.univ, region (D i)) := by simp [total]
      _ ≤ volume (⋃ i ∈ t, triple (D i)) := measure_mono hc
      _ ≤ ∑ i ∈ t, volume (triple (D i)) := measure_biUnion_finset_le t _
      _ = _ := by simp_rw [scale, add, Finset.mul_sum]
  by_contra! h
  have lt := ENNReal.mul_lt_mul_right (a := 27) (by norm_num) (by simp) h
  exact (by norm_num : ¬(1997 : ENNReal) < 27 * 73) (bound.trans_lt lt)

end Bariz.Turkey.MO1997.P6
