module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max

/-!
# Turkey Mathematical Olympiad 1996, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421469p2381057)

## Restatement

Suppose $n$ integers on the real line are colored. Determine all positive
integers $k$ for which we can cover them by pairwise disjoint closed
intervals so that each interval contains exactly $k$ times as many
integers as colored integers.

## Solution

Every positive integer $k$ works.

Start at the smallest colored integer $x$. Take the largest positive
integer $t$ for which
$$
[x,x+kt-1]
$$
contains at least $t$ colored integers. Such a $t$ exists since $1$
works and $t\le n$. The interval contains exactly $t$ colored integers,
since otherwise $t+1$ would also work.

Keep this interval and repeat with the remaining colored integers.
Each new interval lies strictly to the right of all the previous ones.
After at most $n$ steps we are done. $\square$
-/

namespace Bariz.Turkey.MO1996.P3

open Finset

-- We represent a closed interval with integer endpoints by its integer points.
private def block (x : ℤ) (k t : ℕ) := Icc x (x + ↑(k * t) - 1)

private lemma first (C : Finset ℤ) (k : ℕ) (hk : 0 < k) (x : ℤ) (hx : x ∈ C) :
    ∃ t, x ∈ block x k t ∧ #(block x k t) = k * #(C ∩ block x k t) := by
  have one : x ∈ block x k 1 := by
    rw [block, mem_Icc, mul_one]
    omega
  let S := (range (#C + 1)).filter (fun t => t ≤ #(C ∩ block x k t))
  have good : 1 ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (Nat.succ_lt_succ (card_pos.mpr ⟨_, hx⟩)),
      card_pos.mpr ⟨_, mem_inter.mpr ⟨hx, one⟩⟩⟩
  let t := S.max' ⟨_, good⟩
  have pos : 1 ≤ t := le_max' _ _ good
  have same : #(C ∩ block x k t) = t := by
    refine le_antisymm ?_ (mem_filter.mp (show t ∈ S from max'_mem _ _)).2
    by_contra! more
    have inc : block x k t ⊆ block x k (t + 1) := by
      intro z hz
      simp only [block, mem_Icc] at hz ⊢
      have : k * t ≤ k * (t + 1) := Nat.mul_le_mul_left k (Nat.le_succ t)
      omega
    have bound := card_le_card (inter_subset_left (s₁ := C) (s₂ := block x k t))
    have next : t + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),
      more.trans_le (card_le_card (inter_subset_inter_left inc))⟩
    exact (Nat.not_succ_le_self t) (le_max' _ _ next)
  refine ⟨t, ?_, ?_⟩
  · have := Nat.mul_pos hk pos
    rw [block, mem_Icc]
    omega
  · rw [same, block, Int.card_Icc]
    omega

public theorem solution (C : Finset ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ K : Finset (Finset ℤ), (∀ x ∈ C, ∃ I ∈ K, x ∈ I) ∧
      (∀ I ∈ K, ∃ a ∈ C, ∃ b, I = Icc a b) ∧
      (∀ I ∈ K, #I = k * #(C ∩ I)) ∧
      ∀ I ∈ K, ∀ J ∈ K, I ≠ J → Disjoint I J := by
  induction C using strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp⟩
    let x := C.min' ne
    have hx : x ∈ C := min'_mem _ _
    obtain ⟨t, mem, size⟩ := first C k hk x hx
    let I := block x k t
    have lt : C \ I ⊂ C := ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub hx)).2 mem⟩
    obtain ⟨K, cover, form, eq, dis⟩ := ih _ lt
    have right (J) (hJ : J ∈ K) : Disjoint I J := by
      obtain ⟨a, ha, b, rfl⟩ := form J hJ
      obtain ⟨ac, out⟩ := mem_sdiff.mp ha
      have base : x ≤ a := min'_le _ _ ac
      refine disjoint_left.mpr fun y hy m => out (mem_Icc.mpr ⟨base, ?_⟩)
      exact (mem_Icc.mp m).1.trans (mem_Icc.mp hy).2
    refine ⟨insert I K, ?_, ?_, ?_, ?_⟩
    · intro a ha
      by_cases m : a ∈ I
      · exact ⟨I, mem_insert_self .., m⟩
      obtain ⟨J, j, e⟩ := cover a (mem_sdiff.mpr ⟨ha, m⟩)
      exact ⟨J, mem_insert_of_mem j, e⟩
    · intro J hJ
      rcases mem_insert.mp hJ with rfl | j
      · exact ⟨x, hx, _, rfl⟩
      obtain ⟨a, ha, b, e⟩ := form J j
      exact ⟨a, (mem_sdiff.mp ha).1, b, e⟩
    · intro J hJ
      rcases mem_insert.mp hJ with rfl | j
      · exact size
      have same : (C \ I) ∩ J = C ∩ J := by
        ext a
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun m =>
          disjoint_left.mp (right _ j) m h.2⟩, h.2⟩⟩
      rw [eq J j, same]
    · intro J hj L hl diff
      rcases mem_insert.mp hj with rfl | j <;> rcases mem_insert.mp hl with rfl | l
      · exact (diff rfl).elim
      · exact right _ l
      · exact (right _ j).symm
      · exact dis _ j _ l diff

end Bariz.Turkey.MO1996.P3
