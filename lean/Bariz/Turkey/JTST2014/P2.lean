module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Turkey JBMO Team Selection Test 2014, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594594p3526774)

## Restatement

There are three balls of each number from $1$ to $m$. We distribute these $3m$ balls
among eight boxes so that any two boxes have a number in common. What is the least
possible value of $m$?

## Solution

**Answer.** $11$.

Fix a box. Each number in it can occur in at most two of the other seven boxes.
So our box must contain at least four distinct numbers. Counting pairs of a box
and a number in it gives $8\cdot4\le 3m$, hence $m\ge11$.

For equality, write $A$ and $B$ for $10$ and $11$. Fill the eight boxes as follows,
with each symbol denoting one ball.
$$
1234,\quad 1579,\quad 1689,\quad 258A,\quad
267B,\quad 358B,\quad 367A,\quad 49AB4.
$$
Every symbol occurs three times, and every pair of boxes shares a symbol. $\square$
-/

namespace Bariz.Turkey.JTST2014.P2

open Finset

/-- The three copies of label i go to boxes f i 0, f i 1 and f i 2. -/
@[expose] public def Feasible (m : ℕ) : Prop :=
  ∃ f : Fin m → Fin 3 → Fin 8, ∀ x y : Fin 8, x ≠ y →
    ∃ i, x ∈ univ.image (f i) ∧ y ∈ univ.image (f i)

private lemma lower {m : ℕ} (h : Feasible m) : 11 ≤ m := by
  obtain ⟨f, shared⟩ := h
  let S (i : Fin m) := univ.image (f i)
  have three (i) : (S i).card ≤ 3 := by
    simpa using (card_image_le (s := univ) (f := f i))
  let r (x : Fin 8) (i : Fin m) := x ∈ S i
  have bound : (univ : Finset (Fin 8)).card * 4 ≤ (univ : Finset (Fin m)).card * 3 := by
    apply card_mul_le_card_mul r
    · intro x _
      let L := univ.bipartiteAbove r x
      have cover : univ.erase x ⊆ L.biUnion (fun i => (S i).erase x) := by
        intro y hy
        obtain ⟨i, hi, hj⟩ := shared x y (mem_erase.mp hy).1.symm
        exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩,
          mem_erase.mpr ⟨(mem_erase.mp hy).1, hj⟩⟩
      have total := (card_le_card cover).trans card_biUnion_le
      have small : ∑ i ∈ L, ((S i).erase x).card ≤ ∑ _i ∈ L, 2 := by
        apply sum_le_sum
        intro i hi
        have hx : x ∈ S i := (mem_filter.mp hi).2
        have := card_erase_add_one hx
        have := three i
        omega
      have count := total.trans small
      simp [card_erase_of_mem] at count
      change 4 ≤ L.card
      omega
    · intro i _
      exact le_trans (card_le_card (fun _ hx => (mem_filter.mp hx).2)) (three i)
  simp at bound
  omega

public theorem solution : IsLeast {m | Feasible m} 11 := by
  refine ⟨?_, fun _ h => lower h⟩
  refine ⟨![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![0, 7, 7], ![1, 3, 5],
    ![2, 4, 6], ![1, 4, 6], ![2, 3, 5], ![1, 2, 7], ![3, 6, 7], ![4, 5, 7]], ?_⟩
  decide +kernel

end Bariz.Turkey.JTST2014.P2
