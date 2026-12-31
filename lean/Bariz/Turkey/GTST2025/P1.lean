module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Fintype.Powerset

/-!
# Turkey EGMO Team Selection Test 2025, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3496654p33954221)

## Restatement

Some squares of a board are marked. The board is good if, for every ordered
pair of rows $(s,t)$, a rook can start on some marked square of row $s$ and
reach a marked square of row $t$. Each move goes up, down or right along a
row or column and must end on a marked square.

Suppose the board has $220$ rows and $12$ columns, with exactly $9$ marked squares in
each row. Find the largest $k$ such that, for every marking, we can delete
$k$ columns and rearrange the rest to obtain a good board.

## Solution

**Answer.** $5$.

Each row has three unmarked squares, and $\binom{12}{3}=220$. More generally,
take $n$ columns and $\binom{n}{d}$ rows, each with $d$ unmarked squares, where
$2d<n$. We can always delete $n-(2d+1)$ columns, and this is best possible.

Keep any $2d+1$ columns in any order. For two given rows, at most $2d$ columns
are unmarked in at least one of them. Some retained column therefore has marks
in both rows, so the rook can go directly from one row to the other.

For the opposite bound, give each row a different set of $d$ unmarked columns.
Suppose at most $2d$ columns remain. In their new order, take the first $d$
columns (or all of them if fewer remain) as the left block and the rest as the
right block. Each block fits inside a set of $d$ original columns. Hence some
row $s$ has no marks in the left block, and some row $t$ has none in the right.

To travel from $s$ to $t$, the rook would have to start in the right block
and finish in the left. This is impossible because moves never decrease the
column index. Thus we must keep at least seven columns in the original problem,
and the answer is $12-7=5$. $\square$
-/

namespace Bariz.Turkey.GTST2025.P1

open Finset

/-- Each row lists its marked columns in the original board. -/
public abbrev Board (r n : ℕ) := Fin r → Finset (Fin n)

variable {r n w d : ℕ} {b : Board r n} {cols : Fin w ↪ Fin n}

/-- At position $i$ from the left we keep original column `cols i`.
The rook starts on a marked square of row $s$ and only lands on marked squares. -/
public inductive Reachable (b : Board r n) (cols : Fin w ↪ Fin n) (s : Fin r) :
    Fin r → Fin w → Prop where
  | start (i : Fin w) (marked : cols i ∈ b s) : Reachable b cols s s i
  | vertical {t u : Fin r} {i : Fin w} (path : Reachable b cols s t i)
      (move : t ≠ u) (marked : cols i ∈ b u) : Reachable b cols s u i
  | right {t : Fin r} {i j : Fin w} (path : Reachable b cols s t i)
      (move : i < j) (marked : cols j ∈ b t) : Reachable b cols s t j

/-- For $s=t$ the starting square itself suffices. Every row must have a mark. -/
@[expose] public def Good (b : Board r n) (cols : Fin w ↪ Fin n) : Prop :=
  ∀ s t : Fin r, ∃ j, Reachable b cols s t j

/-- Choosing $n-k$ distinct original columns in order encodes both deletion
and rearrangement. The choice may depend on the marking. -/
@[expose] public def Guaranteed (r n marks k : ℕ) : Prop :=
  k ≤ n ∧ ∀ b : Board r n, (∀ s, (b s).card = marks) →
    ∃ cols : Fin (n - k) ↪ Fin n, Good b cols

/-- A common marked column gives a direct vertical move between distinct rows. -/
lemma good_of_common_column
    (common : ∀ s t, ∃ i, cols i ∈ b s ∧ cols i ∈ b t) : Good b cols := by
  intro s t
  obtain ⟨i, hs, ht⟩ := common s t
  refine ⟨i, ?_⟩
  by_cases same : s = t
  · subst t
    exact .start i hs
  · exact .vertical (.start i hs) same ht

/-- Two rows together miss at most $2d$ columns, so any $2d+1$ suffice. -/
public theorem good_of_many_columns (marked : ∀ s, (b s).card = n - d)
    (many : 2 * d < w) (cols : Fin w ↪ Fin n) : Good b cols := by
  apply good_of_common_column
  intro s t
  by_contra! none
  have cover : univ.map cols ⊆ (b s)ᶜ ∪ (b t)ᶜ := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_map.mp hc
    rw [mem_union, mem_compl, mem_compl]
    by_cases h : cols i ∈ b s
    · exact Or.inr (none i h)
    · exact Or.inl h
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_map, card_univ, Fintype.card_fin, card_compl, card_compl,
    Fintype.card_fin, marked s, marked t] at count
  omega

/-! ### A board containing every row pattern -/

/-- Every choice of $d$ unmarked columns occurs in some row. -/
def AllPatterns (b : Board r n) (d : ℕ) : Prop :=
  ∀ holes : Finset (Fin n), holes.card = d → ∃ s, b s = holesᶜ

/-- Label the rows by the $d$-element subsets of the original columns. -/
lemma all_patterns_board (n d : ℕ) :
    ∃ b : Board (n.choose d) n, (∀ s, (b s).card = n - d) ∧ AllPatterns b d := by
  have count : Fintype.card {S : Finset (Fin n) // S.card = d} = n.choose d := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  let row := Fintype.equivFinOfCardEq count
  refine ⟨fun s => (row.symm s).valᶜ, ?_, ?_⟩
  · intro s
    rw [card_compl, Fintype.card_fin, (row.symm s).property]
  · intro holes size
    exact ⟨row ⟨holes, size⟩, by simp⟩

/-- A set of at most $d$ retained columns can be included among the
$d$ unmarked columns of one row, even after rearrangement. -/
lemma AllPatterns.avoids (full : AllPatterns b d) (hd : d ≤ n)
    (cols : Fin w ↪ Fin n) (S : Finset (Fin w)) (small : S.card ≤ d) :
    ∃ s, ∀ i ∈ S, cols i ∉ b s := by
  have size : (S.map cols).card ≤ d := by rwa [card_map]
  obtain ⟨holes, sub, card⟩ := exists_superset_card_eq size (by rwa [Fintype.card_fin])
  obtain ⟨s, hs⟩ := full holes card
  refine ⟨s, fun i hi => ?_⟩
  rw [hs, mem_compl, not_not]
  exact sub ((mem_map' cols).mpr hi)

/-- Split at position $d$ in zero-based indexing. Each block has at most
$d$ columns, and either block is allowed to be empty. -/
lemma two_blocks (few : w ≤ 2 * d) :
    (univ.filter fun i : Fin w => i.val < d).card ≤ d ∧
    (univ.filter fun i : Fin w => d ≤ i.val).card ≤ d := by
  constructor
  · apply le_trans _ (card_range d).le
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · apply le_trans _ (card_range d).le
    apply card_le_card_of_injOn (fun i : Fin w => i.val - d)
    · intro i _
      apply mem_range.mpr
      change i.val - d < d
      omega
    · intro i hi j hj eq
      have di := (mem_filter.mp hi).2
      have dj := (mem_filter.mp hj).2
      change i.val - d = j.val - d at eq
      exact Fin.ext (by omega)

/-- The rook ends on a mark, no farther left than its starting mark. -/
lemma Reachable.endpoints {s t : Fin r} {j : Fin w} (path : Reachable b cols s t j) :
    (∃ i, cols i ∈ b s ∧ i ≤ j) ∧ cols j ∈ b t := by
  induction path with
  | start i mark => exact ⟨⟨i, mark, le_rfl⟩, mark⟩
  | vertical _ _ mark ih => exact ⟨ih.1, mark⟩
  | right _ move mark ih =>
    obtain ⟨i, start, le⟩ := ih.1
    exact ⟨⟨i, start, le.trans move.le⟩, mark⟩

/-- Start in a row missing the left block and aim for a row missing the right
block. Even a path through intermediate rows would have to move left. -/
lemma AllPatterns.not_good (full : AllPatterns b d) (hd : d ≤ n)
    (few : w ≤ 2 * d) (cols : Fin w ↪ Fin n) : ¬ Good b cols := by
  obtain ⟨left, right⟩ := two_blocks few
  obtain ⟨s, hs⟩ := full.avoids hd cols _ left
  obtain ⟨t, ht⟩ := full.avoids hd cols _ right
  intro good
  obtain ⟨j, path⟩ := good s t
  obtain ⟨⟨i, start, le⟩, finish⟩ := path.endpoints
  have di : d ≤ i.val := le_of_not_gt fun h => hs i (mem_filter.mpr ⟨mem_univ _, h⟩) start
  exact ht j (mem_filter.mpr ⟨mem_univ _, di.trans le⟩) finish

/-- With as many rows as possible patterns, keeping $2d+1$ columns
always suffices and fewer can fail. -/
public theorem max_deletions (n d : ℕ) (hd : 2 * d < n) :
    IsGreatest {k : ℕ | Guaranteed (n.choose d) n (n - d) k} (n - (2 * d + 1)) := by
  constructor
  · refine ⟨Nat.sub_le _ _, ?_⟩
    intro b marked
    let cols := Fin.castLEEmb (Nat.sub_le n (n - (2 * d + 1)))
    exact ⟨cols, good_of_many_columns marked (by omega) cols⟩
  · rintro k ⟨_, win⟩
    obtain ⟨b, marked, full⟩ := all_patterns_board n d
    obtain ⟨cols, good⟩ := win b marked
    have many : 2 * d < n - k := lt_of_not_ge fun few =>
      full.not_good (by omega) few cols good
    omega

public theorem solution : IsGreatest {k : ℕ | Guaranteed 220 12 9 k} 5 := by
  have count : Nat.choose 12 3 = 220 := by decide
  rw [← count]
  exact max_deletions 12 3 (by decide)

end Bariz.Turkey.GTST2025.P1
