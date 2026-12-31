module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

/-!
# Turkey EGMO Team Selection Test 2017, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455797p8375124)

## Restatement

Some cells of a $12\times12$ board contain a stone, with at most one stone per cell.
Every row, column and diagonal contains an even number of stones. Diagonals of all
lengths in both directions are included. What is the largest possible number of stones?

## Solution

**Answer.** $120$.

Each diagonal of odd length must contain an empty cell. Number the rows and columns
from $0$ to $11$. The two diagonals through $(i,j)$ are indexed by $i+j$ and
$i+11-j$. A diagonal has odd length precisely when its index is even. These two
indices have opposite parity, so no cell lies on two odd-length diagonals.
There are $12$ such diagonals in each direction, hence at least $24$ empty cells.

Leave both main diagonals empty and fill all other cells. Each row and column loses
two cells. Each odd-length diagonal loses its middle cell, while the other even-length
diagonals are full. This gives $144-24=120$ stones. $\square$
-/

namespace Bariz.Turkey.GTST2017.P5

open Finset

public abbrev Cell := Fin 12 × Fin 12

@[expose] public def index (b : Bool) (p : Cell) : ℕ :=
  if b then p.1.val + p.2.val else p.1.val + (11 - p.2.val)

@[expose] public def Legal (s : Finset Cell) : Prop :=
  (∀ i : Fin 12, (s.filter fun p => p.1 = i).card % 2 = 0) ∧
  (∀ j : Fin 12, (s.filter fun p => p.2 = j).card % 2 = 0) ∧
  ∀ b (k : Fin 23), (s.filter fun p => index b p = k.val).card % 2 = 0

private abbrev Label := Bool × Fin 12

private def line (d : Label) (p : Cell) : Prop := index d.1 p = 2 * d.2.val

private instance (d : Label) : DecidablePred (line d) := fun _ => Nat.decEq ..

private lemma odd : ∀ d : Label, (univ.filter (line d)).card % 2 = 1 := by
  decide +kernel

private lemma hole {s : Finset Cell} (h : Legal s) (d : Label) :
    ∃ p ∈ sᶜ, line d p := by
  have he : (s.filter (line d)).card % 2 = 0 := h.2.2 d.1 ⟨2 * d.2.val, by omega⟩
  have lt : (s.filter (line d)).card < (univ.filter (line d)).card := by
    have le := card_le_card (filter_subset_filter (line d) (subset_univ s))
    have ho := odd d
    omega
  obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_card_lt_card lt
  have e := (mem_filter.mp hp).2
  exact ⟨p, mem_compl.mpr fun hs => hn (mem_filter.mpr ⟨hs, e⟩), e⟩

private lemma disjoint_lines {d e : Label} {p : Cell} (h : line d p) (k : line e p) :
    d = e := by
  rcases d with ⟨b, i⟩
  rcases e with ⟨c, j⟩
  cases b <;> cases c <;> simp [line, index] at h k ⊢ <;> omega

private lemma upper (s : Finset Cell) (h : Legal s) : s.card ≤ 120 := by
  choose f hf hline using hole h
  have lower := card_le_card_of_injOn (s := univ) (t := sᶜ) f (fun d _ => hf d)
    (fun i _ j _ e => disjoint_lines (hline i) (e.symm ▸ hline j))
  simp [Label, Cell, Fintype.card_prod, card_compl] at lower
  omega

private def board : Finset Cell := univ.filter fun p => p.1 ≠ p.2 ∧ p.1.val + p.2.val ≠ 11

public theorem solution : (∀ s, Legal s → s.card ≤ 120) ∧ ∃ s, Legal s ∧ s.card = 120 := by
  refine ⟨upper, board, ?_, ?_⟩
  · unfold Legal
    decide +kernel
  · decide +kernel

end Bariz.Turkey.GTST2017.P5
