module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey Junior Mathematical Olympiad 2014, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614165p3654329)

## Restatement

There are $2014$ balls in $106$ colours, with $19$ balls of each colour.
Find the least positive integer $n$ such that, in every arrangement of the
balls around a circle, some $n$ consecutive balls contain at least $53$
different colours.

## Solution

**Answer.** $971$.

Start anywhere and look at the first $970$ balls. They contain at least $52$
colours, since $51\cdot19=969$. If they contain more, we are done.
Otherwise continue until the first ball of a new colour. The $970$ balls
immediately preceding it contain at least $52$ colours and none has this new
colour. Including the new ball gives $53$ colours in $971$ consecutive places.

Conversely, place all balls of each colour together. To meet $53$ blocks,
we must take the $51$ intermediate blocks in full and at least one ball
from each end. This requires at least $51\cdot19+2=971$ balls.

The same proof gives $rm+2$ for a target of $r+2$ colours when each
colour occurs $m$ times and there are at least $r+2$ colours. $\square$
-/

namespace Bariz.Turkey.JMO2014.P3

open Finset

@[expose] public def Balanced {d : ℕ} (m : ℕ) (f : ℕ → Fin d) : Prop :=
  ∀ c, ((range (d * m)).filter fun i => f i = c).card = m

@[expose] public def Window {d : ℕ} (m : ℕ) (f : ℕ → Fin d) (s n : ℕ) :=
  (range n).image fun t => f ((s + t) % (d * m))

@[expose] public def Enough (d m target n : ℕ) : Prop :=
  ∀ f : ℕ → Fin d, Balanced m f → ∃ s < d * m, target ≤ (Window m f s n).card

variable {d m r : ℕ}

private lemma many {f : ℕ → Fin d} (hf : Balanced m f) {T : Finset ℕ}
    (sub : T ⊆ range (d * m)) : T.card ≤ (T.image f).card * m := by
  have eq : T.filter (fun i => f i ∈ T.image f) = T :=
    filter_eq_self.mpr fun i hi => mem_image_of_mem f hi
  have count := sum_card_fiberwise_eq_card_filter T (T.image f) f
  rw [eq] at count
  rw [← count]
  calc
    _ ≤ ∑ _c ∈ T.image f, m := by
      apply sum_le_sum
      intro c _
      rw [← hf c]
      exact card_le_card (filter_subset_filter _ sub)
    _ = _ := by simp

private lemma sufficient (hm : 0 < m) (hr : r + 2 ≤ d) :
    Enough d m (r + 2) (r * m + 2) := by
  have len : r * m + 1 < d * m := by
    have h := Nat.mul_le_mul_right m hr
    rw [Nat.add_mul] at h
    omega
  let L := r * m + 1
  intro f hf
  let A := (range L).image f
  by_cases h : r + 2 ≤ A.card
  · refine ⟨0, by omega, h.trans (card_le_card ?_)⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    have lt := mem_range.mp hi
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), by
      simp [Nat.mod_eq_of_lt (show i < d * m by omega)]⟩
  have ex : ((range (d * m)).filter fun i => f i ∉ A).Nonempty := by
    by_contra empty
    have incl : (range (d * m)).image f ⊆ A := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      by_contra miss
      exact empty ⟨i, mem_filter.mpr ⟨hi, miss⟩⟩
    have count := many hf (Subset.refl (range (d * m)))
    rw [card_range] at count
    have := card_le_card incl
    have : d ≤ ((range (d * m)).image f).card := Nat.le_of_mul_le_mul_right count hm
    omega
  let i := min' _ ex
  obtain ⟨hi, miss⟩ := mem_filter.mp (min'_mem _ ex)
  change i ∈ range (d * m) at hi
  change f i ∉ A at miss
  have lt := mem_range.mp hi
  have lo : L ≤ i := le_of_not_gt fun e => miss (mem_image_of_mem f (mem_range.mpr e))
  let T := Ico (i - L) i
  have sub : T ⊆ range (d * m) := fun j hj => mem_range.mpr ((mem_Ico.mp hj).2.trans lt)
  have card : r + 1 ≤ (T.image f).card := by
    have count := many hf sub
    have size : T.card = L := by rw [Nat.card_Ico]; omega
    exact Nat.lt_of_mul_lt_mul_right (by omega : r * m < (T.image f).card * m)
  have new : f i ∉ T.image f := by
    intro he
    obtain ⟨j, hj, eq⟩ := mem_image.mp he
    have min : i ≤ j := min'_le _ j (mem_filter.mpr ⟨sub hj, eq.symm ▸ miss⟩)
    exact (mem_Ico.mp hj).2.not_ge min
  have mem (j : ℕ) (a : i - L ≤ j) (b : j ≤ i) : f j ∈ Window m f (i - L) (r * m + 2) :=
    mem_image.mpr ⟨j - (i - L), mem_range.mpr (by omega), by
      rw [Nat.add_sub_of_le a, Nat.mod_eq_of_lt (by omega)]⟩
  have inc : insert (f i) (T.image f) ⊆ Window m f (i - L) (r * m + 2) := by
    refine insert_subset (mem i (by omega) le_rfl) ?_
    intro c hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    exact mem j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le
  exact ⟨i - L, by omega, le_trans (by rw [card_insert_of_notMem new]; omega)
    (card_le_card inc)⟩

private lemma sharp (hm : 0 < m) (hr : r + 2 ≤ d) {n : ℕ}
    (hn : n < r * m + 2) : ¬Enough d m (r + 2) n := by
  have hd : 0 < d := by omega
  let blocks (i : ℕ) : Fin d := ⟨i / m % d, Nat.mod_lt _ hd⟩
  have hb : Balanced m blocks := by
    intro c
    have eq : (range (d * m)).filter (fun i => blocks i = c) =
        Ico (c.val * m) ((c.val + 1) * m) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico, blocks, Fin.ext_iff,
        ← Nat.div_lt_iff_lt_mul hm, ← Nat.le_div_iff_mul_le hm]
      constructor
      · rintro ⟨lt, h⟩
        rw [Nat.mod_eq_of_lt lt] at h
        omega
      · rintro ⟨le, lt⟩
        have e : i / m = c.val := by omega
        rw [e, Nat.mod_eq_of_lt c.isLt]
        exact ⟨c.isLt, rfl⟩
    rw [eq, Nat.card_Ico, Nat.add_mul, one_mul]
    omega
  intro h
  obtain ⟨s, _, hs⟩ := h blocks hb
  let g (k : ℕ) : Fin d := ⟨(s / m + k) % d, Nat.mod_lt _ hd⟩
  have sub : Window m blocks s n ⊆ (range (r + 1)).image g := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    have len := mem_range.mp ht
    have le : s / m ≤ (s + t) / m := Nat.div_le_div_right (by omega)
    have bound : (s + t) / m < s / m + 1 + r := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.add_mul, Nat.mul_comm (s / m + 1)]
      have := Nat.lt_mul_div_succ s hm
      omega
    refine mem_image.mpr ⟨(s + t) / m - s / m, mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    simp only [g, blocks, Nat.add_sub_of_le le, Nat.mod_mul_left_div_self, Nat.mod_mod]
  have bound := (card_le_card sub).trans card_image_le
  rw [card_range] at bound
  omega

/-- For r + 2 colours the intermediate r blocks have length m each. -/
public theorem minimum (hm : 0 < m) (hr : r + 2 ≤ d) :
    Enough d m (r + 2) (r * m + 2) ∧ ∀ n, Enough d m (r + 2) n → r * m + 2 ≤ n :=
  ⟨sufficient hm hr, fun _ h => le_of_not_gt fun lt => sharp hm hr lt h⟩

public theorem solution :
    Enough 106 19 53 971 ∧ ∀ n, Enough 106 19 53 n → 971 ≤ n :=
  minimum (m := 19) (r := 51) (d := 106) (by decide) (by decide)

end Bariz.Turkey.JMO2014.P3
