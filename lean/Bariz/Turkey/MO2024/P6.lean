module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Mathematical Olympiad 2024, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3463950p33476818)

## Restatement

Let $m,n\ge 2$ be integers. Place rooks on distinct squares of an $m\times n$
chessboard so that each rook is attacked by an odd number of other rooks.
Two rooks attack each other if they share a row or column and no other rook
lies between them. What is the largest possible number of rooks?

## Solution

**Answer.** The maximum is $2$ on a $2\times2$ board, $4$ on a $2\times3$ board or its
transpose, and $2(m+n)-8$ in all other cases.

Call a row or column *active* if it contains at least two rooks. Looking along
one line, a rook sees one neighbour if it is an endpoint of an active line,
two if it is in the interior, and none if it is alone. So each rook must be
an endpoint in exactly one of its two lines. Each active line has two endpoints,
giving
$$
\#\text{rooks}=2\bigl(\#\text{active rows}+\#\text{active columns}\bigr).
$$

**Upper bound.** With more than four rooks there are at least three active lines.
After turning
the board if necessary, at least two are rows. Consider the two endpoints in
the first active row. Each is either alone in its column or has another rook
above it. In the latter case that other rook is alone in its row. Thus we have
two rooks in different columns, each alone in some line, at or above the first
active row. The last active row gives two more at or below it. These four
distinct rooks account for four distinct inactive lines, so there are at most
$2(m+n)-8$ rooks.

When $m+n\ge 6$ the bound is at least four, so it holds for every placement.
The smaller boards allow at most four rooks. On a $2\times 2$ board, four
rooks would each see two others. Since the count is even, at most two fit.

**Construction.** Suppose $n\ge 6$. Leave two columns on each side of a central
strip of width $n-4$. Fill its top and bottom rows and its two side columns.
Add rooks in the two top corners of the board and one square in from each
bottom corner. For example, on a $5\times 8$ board we get

```
R.RRRR.R
..R..R..
..R..R..
..R..R..
.RRRRRR.
```

The row endpoints are precisely the rooks outside the strip and the side
rooks strictly between the top and bottom rows. All remaining rooks are
column endpoints. This gives $m$ active rows and $n-4$ active columns.
Transpose if needed. If both sides are at most five, the following placements give
equality. Transposing gives the remaining boards.

```
RR   .R.   R..R   R.R.R
..   RRR   .RR.   .RRR.
```

```
.R.   .R..   RRR.R
R.R   RRRR   .RRR.
.R.   ..R.   .R...
```

```
..R.   ...R.   ...R.
RRR.   RRRR.   RRRR.
.RRR   .RRRR   .R.R.
.R..   .R...   .RRRR
               .R...
```
-/

namespace Bariz.Turkey.MO2024.P6

open Finset

/-- A rook is specified by its row and column, both numbered from zero. -/
public abbrev Placement := Finset (ℕ × ℕ)

@[expose] public def row (R : Placement) (i : ℕ) : Finset ℕ :=
  (R.filter fun p => p.1 = i).image Prod.snd

@[expose] public def col (R : Placement) (j : ℕ) : Finset ℕ :=
  (R.filter fun p => p.2 = j).image Prod.fst

/-- Other rooks on the same line with no intervening rook. -/
@[expose] public def visible (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  s.filter fun y => x ≠ y ∧ ∀ z ∈ s, ¬ (min x y < z ∧ z < max x y)

/-- Horizontal and vertical attackers are disjoint, so their counts add. -/
@[expose] public def Valid (m n : ℕ) (R : Placement) : Prop :=
  R ⊆ range m ×ˢ range n ∧ ∀ p ∈ R,
    Odd ((visible (row R p.1) p.2).card + (visible (col R p.2) p.1).card)

@[expose] public def maximum (m n : ℕ) : ℕ :=
  if m + n = 4 then 2 else if m + n = 5 then 4 else 2 * (m + n) - 8

variable {m n i j : ℕ} {R : Placement} {s : Finset ℕ} {x a b : ℕ}

@[simp] lemma mem_row : j ∈ row R i ↔ (i, j) ∈ R := by
  simp [row, Prod.exists]

@[simp] lemma mem_col : i ∈ col R j ↔ (i, j) ∈ R := by
  simp [col, Prod.exists]

def transpose (R : Placement) : Placement := R.image Prod.swap

@[simp] lemma mem_transpose : (i, j) ∈ transpose R ↔ (j, i) ∈ R := by
  simp [transpose, Prod.exists]

@[simp] lemma card_transpose : (transpose R).card = R.card :=
  card_image_of_injective _ Prod.swap_injective

@[simp] lemma row_transpose : row (transpose R) i = col R i := by ext; simp

@[simp] lemma col_transpose : col (transpose R) j = row R j := by ext; simp

lemma Valid.transpose (h : Valid m n R) : Valid n m (transpose R) := by
  constructor
  · rintro ⟨j, i⟩ hp
    exact mem_product.mpr (mem_product.mp (h.1 (mem_transpose.mp hp))).symm
  · rintro ⟨j, i⟩ hp
    simpa only [row_transpose, col_transpose, Nat.add_comm] using h.2 _ (mem_transpose.mp hp)

/-! ### Counting endpoints -/

/-- A rook is an endpoint if there are rooks on exactly one side of it. -/
def ends (s : Finset ℕ) : Finset ℕ :=
  s.filter fun x => (∃ y ∈ s, y < x) ↔ ¬ ∃ y ∈ s, x < y

/-- On each side, exactly the nearest rook is visible if that side is occupied. -/
lemma odd_visible (hx : x ∈ s) : Odd (visible s x).card ↔ x ∈ ends s := by
  let L := s.filter (· < x)
  let U := s.filter (x < ·)
  have left : ((visible s x).filter (· < x)).card = if L.Nonempty then 1 else 0 := by
    split
    · rename_i h
      have hm := mem_filter.mp (L.max'_mem h)
      have le (y) (hy : y ∈ s) (hlt : y < x) := L.le_max' y (mem_filter.mpr ⟨hy, hlt⟩)
      apply card_eq_one_iff_existsUnique.mpr
      simp only [visible, mem_filter]
      exact ⟨L.max' h, by grind, by grind⟩
    · rename_i h
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      simp only [visible, mem_filter]
      rintro y ⟨⟨hy, _⟩, hlt⟩
      exact h ⟨y, mem_filter.mpr ⟨hy, hlt⟩⟩
  have right : ((visible s x).filter fun y => ¬ y < x).card = if U.Nonempty then 1 else 0 := by
    split
    · rename_i h
      have hm := mem_filter.mp (U.min'_mem h)
      have le (y) (hy : y ∈ s) (hlt : x < y) := U.min'_le y (mem_filter.mpr ⟨hy, hlt⟩)
      apply card_eq_one_iff_existsUnique.mpr
      simp only [visible, mem_filter]
      exact ⟨U.min' h, by grind, by grind⟩
    · rename_i h
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      simp only [visible, mem_filter]
      rintro y ⟨⟨hy, hne, _⟩, hlt⟩
      exact h ⟨y, mem_filter.mpr ⟨hy, by omega⟩⟩
  rw [← card_filter_add_card_filter_not (s := visible s x) (· < x), left, right]
  simp only [ends, mem_filter, hx, true_and, L, U, filter_nonempty_iff, Nat.odd_iff]
  split_ifs <;> simp [*]

lemma odd_iff_endpoint (hp : (i, j) ∈ R) :
    Odd ((visible (row R i) j).card + (visible (col R j) i).card) ↔
      (j ∈ ends (row R i) ↔ i ∉ ends (col R j)) := by
  rw [← odd_visible (mem_row.mpr hp), ← odd_visible (mem_col.mpr hp), Nat.not_odd_iff_even,
    Nat.odd_add]

lemma Valid.ends (h : Valid m n R) (hp : (i, j) ∈ R) :
    j ∈ ends (row R i) ↔ i ∉ ends (col R j) :=
  (odd_iff_endpoint hp).mp (h.2 (i, j) hp)

/-- A line with two or more rooks contributes its two extreme rooks. -/
lemma ends_eq_pair (lt : a < b) (ha : a ∈ s) (hb : b ∈ s)
    (bounds : ∀ y ∈ s, a ≤ y ∧ y ≤ b) : ends s = {a, b} := by
  ext y
  simp only [ends, mem_filter, mem_insert, mem_singleton]
  grind

lemma ends_card (hs : 1 < s.card) : (ends s).card = 2 := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  have lt := s.min'_lt_max'_of_card hs
  rw [ends_eq_pair lt (s.min'_mem ne) (s.max'_mem ne)
    (fun y hy => ⟨s.min'_le y hy, s.le_max' y hy⟩)]
  exact card_pair lt.ne

lemma mem_of_end (hx : x ∈ ends s) : x ∈ s ∧ 1 < s.card := by
  obtain ⟨hx, h⟩ := mem_filter.mp hx
  refine ⟨hx, one_lt_card.mpr ?_⟩
  by_cases hr : ∃ y ∈ s, x < y
  · obtain ⟨y, hy, lt⟩ := hr
    exact ⟨x, hx, y, hy, lt.ne⟩
  · obtain ⟨y, hy, lt⟩ := h.mpr hr
    exact ⟨y, hy, x, hx, lt.ne⟩

/-- An active line contains at least two rooks. -/
def activeRows (m : ℕ) (R : Placement) : Finset ℕ :=
  (range m).filter fun i => 1 < (row R i).card

def rowEnds (R : Placement) : Placement := R.filter fun p => p.2 ∈ ends (row R p.1)

lemma rowEnds_card (h : Valid m n R) : (rowEnds R).card = 2 * (activeRows m R).card := by
  have maps : Set.MapsTo (fun p : ℕ × ℕ => p.1) ↑(rowEnds R) ↑(activeRows m R) := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (h.1 hp)).1, (mem_of_end he).2⟩
  rw [card_eq_sum_card_fiberwise maps, Nat.mul_comm]
  refine sum_const_nat fun i hi => ?_
  rw [← ends_card (mem_filter.mp hi).2]
  apply card_bij (fun p _ => p.2)
  · rintro ⟨r, c⟩ hp
    simp only [rowEnds, mem_filter] at hp
    exact hp.2 ▸ hp.1.2
  · simp only [rowEnds, mem_filter, Prod.forall, Prod.mk.injEq]
    grind
  · intro j hj
    exact ⟨(i, j), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_row.mp (mem_of_end hj).1, hj⟩, rfl⟩, rfl⟩

/-- Every rook is counted once, either in its row or in its column. -/
lemma rook_count (h : Valid m n R) :
    R.card = 2 * ((activeRows m R).card + (activeRows n (transpose R)).card) := by
  have other : R.filter (fun p => p.2 ∉ ends (row R p.1)) =
      transpose (rowEnds (transpose R)) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_transpose, rowEnds, row_transpose]
    exact and_congr_right fun hp => by rw [h.ends hp, not_not]
  rw [Nat.mul_add, ← rowEnds_card h, ← rowEnds_card h.transpose,
    ← card_transpose (R := rowEnds (transpose R)), ← other]
  exact (card_filter_add_card_filter_not _).symm

/-! ### The upper bound -/

/-- Rooks that are alone in their row. -/
def aloneInRow (R : Placement) : Placement :=
  R.filter fun p => (row R p.1).card ≤ 1

/-- Rooks that are alone in at least one of their two lines. -/
def alone (R : Placement) : Placement :=
  aloneInRow R ∪ transpose (aloneInRow (transpose R))

lemma aloneInRow_bound (h : Valid m n R) :
    (aloneInRow R).card + (activeRows m R).card ≤ m := by
  have sub : activeRows m R ⊆ range m := filter_subset _ _
  have le : (aloneInRow R).card ≤ (range m \ activeRows m R).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp, hrow⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨(mem_product.mp (h.1 hp)).1,
        fun hi => hrow.not_gt (mem_filter.mp hi).2⟩
    · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq (rfl : i = k)
      obtain ⟨hp, hrow⟩ := mem_filter.mp hp
      exact Prod.ext rfl (card_le_one.mp hrow j (mem_row.mpr hp) l
        (mem_row.mpr (mem_filter.mp hq).1))
  rw [card_sdiff_of_subset sub, card_range] at le
  have := card_le_card sub
  rw [card_range] at this
  omega

lemma alone_bound (h : Valid m n R) :
    (alone R).card + (activeRows m R).card + (activeRows n (transpose R)).card ≤ m + n := by
  have le := card_union_le (aloneInRow R) (transpose (aloneInRow (transpose R)))
  rw [card_transpose] at le
  have rows := aloneInRow_bound h
  have cols := aloneInRow_bound h.transpose
  unfold alone
  omega

/-- A rook which is not an endpoint is either alone or has company on both sides. -/
lemma alone_or_interior (hx : x ∈ s) (hne : x ∉ ends s) :
    s.card ≤ 1 ∨ (∃ y ∈ s, y < x) ∧ (∃ y ∈ s, x < y) := by
  simp only [ends, mem_filter, hx, true_and] at hne
  rw [card_le_one]
  grind

/-- From a row endpoint, look both ways along its column. Either the column has
just this rook, or we can find rooks strictly above and strictly below it. -/
lemma column_at_end (h : Valid m n R) (he : j ∈ ends (row R i)) :
    (i, j) ∈ alone R ∨ (∃ k, (k, j) ∈ R ∧ k < i) ∧ (∃ k, (k, j) ∈ R ∧ i < k) := by
  have hp := mem_row.mp (mem_of_end he).1
  rcases alone_or_interior (mem_col.mpr hp) ((h.ends hp).mp he) with hc | both
  · exact Or.inl (mem_union_right _ (mem_transpose.mpr
      (mem_filter.mpr ⟨mem_transpose.mpr hp, by simpa only [row_transpose] using hc⟩)))
  · exact Or.inr (by simpa only [mem_col] using both)

lemma alone_of_inactive (h : Valid m n R) (hp : (i, j) ∈ R) (hi : i ∉ activeRows m R) :
    (i, j) ∈ alone R := by
  refine mem_union_left _ (mem_filter.mpr ⟨hp, le_of_not_gt fun many => hi ?_⟩)
  exact mem_filter.mpr ⟨(mem_product.mp (h.1 hp)).1, many⟩

/-- The two endpoints of the first active row each supply a rook alone in a
line at or above that row. The last active row supplies two more at or below it. -/
lemma four_alone (h : Valid m n R) (many : 1 < (activeRows m R).card) :
    4 ≤ (alone R).card := by
  let A := activeRows m R
  have ne : A.Nonempty := card_pos.mp (lt_trans Nat.zero_lt_one many)
  let top := A.min' ne
  let bot := A.max' ne
  have sep : top < bot := A.min'_lt_max'_of_card many
  have above (j) (he : j ∈ ends (row R top)) : ∃ k, (k, j) ∈ alone R ∧ k ≤ top := by
    rcases column_at_end h he with hs | ⟨⟨k, hk, lt⟩, _⟩
    · exact ⟨top, hs, le_rfl⟩
    · exact ⟨k, alone_of_inactive h hk (fun ha => lt.not_ge (A.min'_le k ha)), lt.le⟩
  have below (j) (he : j ∈ ends (row R bot)) : ∃ k, (k, j) ∈ alone R ∧ bot ≤ k := by
    rcases column_at_end h he with hs | ⟨_, ⟨k, hk, lt⟩⟩
    · exact ⟨bot, hs, le_rfl⟩
    · exact ⟨k, alone_of_inactive h hk (fun ha => lt.not_ge (A.le_max' k ha)), lt.le⟩
  obtain ⟨u, v, huv, pair₁⟩ := card_eq_two.mp (ends_card (mem_filter.mp (A.min'_mem ne)).2)
  obtain ⟨w, z, hwz, pair₂⟩ := card_eq_two.mp (ends_card (mem_filter.mp (A.max'_mem ne)).2)
  obtain ⟨i₁, h₁, le₁⟩ := above u (by rw [pair₁]; simp)
  obtain ⟨i₂, h₂, le₂⟩ := above v (by rw [pair₁]; simp)
  obtain ⟨i₃, h₃, le₃⟩ := below w (by rw [pair₂]; simp)
  obtain ⟨i₄, h₄, le₄⟩ := below z (by rw [pair₂]; simp)
  let S : Placement := {(i₁, u), (i₂, v), (i₃, w), (i₄, z)}
  have sub : S ⊆ alone R := by simp [S, insert_subset_iff, h₁, h₂, h₃, h₄]
  have size : S.card = 4 := by
    apply card_eq_four.mpr
    exact ⟨(i₁, u), (i₂, v), (i₃, w), (i₄, z), by simp [S]; omega⟩
  exact size ▸ card_le_card sub

lemma bound_of_two_rows (h : Valid m n R) (many : 1 < (activeRows m R).card) :
    R.card + 8 ≤ 2 * (m + n) := by
  have four := four_alone h many
  have lines := alone_bound h
  rw [rook_count h]
  omega

lemma upper_bound (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Valid m n R) : R.card ≤ maximum m n := by
  have count := rook_count h
  by_cases large : 4 < R.card
  · -- At least three active lines give two parallel ones.
    have le : R.card + 8 ≤ 2 * (m + n) := by
      by_cases rows : 1 < (activeRows m R).card
      · exact bound_of_two_rows h rows
      · have cols : 1 < (activeRows n (transpose R)).card := by omega
        simpa only [card_transpose, Nat.add_comm n m] using bound_of_two_rows h.transpose cols
    unfold maximum
    split_ifs <;> omega
  -- On a 2 × 2 board, four rooks would fill the board and each would see two.
  unfold maximum
  split_ifs with tiny
  · obtain ⟨rfl, rfl⟩ : m = 2 ∧ n = 2 := by omega
    by_contra! gt
    have full := eq_of_subset_of_card_le h.1 (by rw [card_product, card_range]; omega)
    rw [full] at h
    exact absurd h (by unfold Valid; decide)
  · omega
  · omega

/-! ### Attaining the bound -/

/-- Distance from either edge to the end rooks in a given row. -/
def inset (m i : ℕ) : ℕ := if i = 0 then 0 else if i + 1 = m then 1 else 2

/-- Put two end rooks in every row. In the top and bottom rows also fill
all columns except the two outermost on each side. -/
def wide (m n : ℕ) : Placement :=
  (range m ×ˢ range n).filter fun p =>
    p.2 = inset m p.1 ∨ p.2 = n - 1 - inset m p.1 ∨
      (p.1 = 0 ∨ p.1 + 1 = m) ∧ 2 ≤ p.2 ∧ p.2 < n - 2

lemma wide_row (hn : 6 ≤ n) (hi : i < m) :
    ends (row (wide m n) i) = {inset m i, n - 1 - inset m i} := by
  have le : inset m i ≤ 2 := by unfold inset; split_ifs <;> omega
  apply ends_eq_pair
  · omega
  · simp [wide, hi]; omega
  · simp [wide, hi]; omega
  · simp only [mem_row, wide, mem_filter, mem_product, mem_range]
    intros
    omega

lemma wide_col (hm : 2 ≤ m) (hj : j ∈ Ico 2 (n - 2)) :
    ends (col (wide m n) j) = {0, m - 1} := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp hj
  apply ends_eq_pair
  · omega
  · simp [wide, lo, hi]
    omega
  · simp only [mem_col, wide, mem_filter, mem_product, mem_range]
    omega
  · simp only [mem_col, wide, mem_filter, mem_product, mem_range]
    intros
    omega

lemma outer_col (hn : 6 ≤ n) (hj : j ∉ Ico 2 (n - 2)) :
    (col (wide m n) j).card ≤ 1 := by
  rw [mem_Ico] at hj
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_col, wide, mem_filter, mem_product, mem_range] at ha hb
  unfold inset at ha hb
  split_ifs at ha hb <;> omega

lemma wide_valid (hm : 2 ≤ m) (hn : 6 ≤ n) : Valid m n (wide m n) := by
  refine ⟨filter_subset _ _, ?_⟩
  rintro ⟨i, j⟩ hp
  have hi := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
  apply (odd_iff_endpoint hp).mpr
  rw [wide_row hn hi]
  by_cases hj : j ∈ Ico 2 (n - 2)
  · -- In the central strip the top and bottom rooks are column endpoints.
    rw [wide_col hm hj]
    rw [mem_Ico] at hj
    simp only [wide, mem_filter, mem_product, mem_range] at hp
    unfold inset at hp
    simp only [mem_insert, mem_singleton, inset]
    split_ifs at hp ⊢ <;> omega
  · -- In the outer four columns the rook is alone, so it must be a row endpoint.
    have single := outer_col (m := m) hn hj
    have noEnd : i ∉ ends (col (wide m n) j) := fun he => single.not_gt (mem_of_end he).2
    simp only [mem_insert, mem_singleton, noEnd, not_false_eq_true, iff_true]
    rw [mem_Ico] at hj
    simp only [wide, mem_filter, mem_product, mem_range] at hp
    omega

lemma wide_attains (hm : 2 ≤ m) (hn : 6 ≤ n) :
    ∃ R, Valid m n R ∧ R.card = maximum m n := by
  have rows : activeRows m (wide m n) = range m := by
    refine filter_eq_self.mpr fun i hi => ?_
    apply (mem_of_end (x := inset m i) ?_).2
    rw [wide_row hn (mem_range.mp hi)]
    exact mem_insert_self _ _
  have cols : activeRows n (transpose (wide m n)) = Ico 2 (n - 2) := by
    ext j
    simp only [activeRows, mem_filter, mem_range, row_transpose]
    constructor
    · exact fun h => by_contra fun hj => h.2.not_ge (outer_col hn hj)
    · intro hj
      refine ⟨by have := mem_Ico.mp hj; omega, (mem_of_end (x := 0) ?_).2⟩
      rw [wide_col hm hj]
      exact mem_insert_self _ _
  refine ⟨wide m n, wide_valid hm hn, ?_⟩
  rw [rook_count (wide_valid hm hn), rows, cols, card_range, Nat.card_Ico]
  unfold maximum
  split_ifs <;> omega

/-- The remaining boards, up to transposition. -/
def small : ℕ → ℕ → Placement
  | 2, 2 => {(0, 0), (0, 1)}
  | 2, 3 => {(0, 1), (1, 0), (1, 1), (1, 2)}
  | 2, 4 => {(0, 0), (0, 3), (1, 1), (1, 2)}
  | 2, 5 => {(0, 0), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3)}
  | 3, 3 => {(0, 1), (1, 0), (1, 2), (2, 1)}
  | 3, 4 => {(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)}
  | 3, 5 => {(0, 0), (0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (2, 1)}
  | 4, 4 => {(0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1)}
  | 4, 5 => {(0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
             (2, 1), (2, 2), (2, 3), (2, 4), (3, 1)}
  | 5, 5 => {(0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 3),
             (3, 1), (3, 2), (3, 3), (3, 4), (4, 1)}
  | _, _ => ∅

lemma attains (hm : 2 ≤ m) (le : m ≤ n) : ∃ R, Valid m n R ∧ R.card = maximum m n := by
  by_cases hn : 6 ≤ n
  · exact wide_attains hm hn
  have n₅ : n ≤ 5 := by omega
  have m₅ := le.trans n₅
  refine ⟨small m n, ?_⟩
  unfold Valid
  interval_cases m <;> interval_cases n <;> decide

public theorem solution (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsGreatest {k | ∃ R, Valid m n R ∧ R.card = k} (maximum m n) := by
  constructor
  · rcases le_total m n with le | le
    · exact attains hm le
    · obtain ⟨R, h, size⟩ := attains hn le
      refine ⟨transpose R, h.transpose, ?_⟩
      rw [card_transpose, size]
      simp only [maximum, Nat.add_comm n m]
  · rintro _ ⟨R, h, rfl⟩
    exact upper_bound hm hn h

end Bariz.Turkey.MO2024.P6
