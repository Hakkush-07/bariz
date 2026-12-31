module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey JBMO Team Selection Test 2024, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3318987p30687437)

## Restatement

The real numbers on a $2024\times2024$ board sum to $2024$. The board is
tiled with dominoes. For each domino, Aslı replaces the two numbers by
their sum on one square of her choice and zero on the other. Find the
largest $k$ for which Aslı can always make the sum in some row or column
at least $k$, whatever the initial numbers and tiling.

## Solution

**Answer.** $\frac32$.

Let the board have side length $4m$ and total sum $4m$. For each row or
column, add the numbers on all dominoes meeting it. A horizontal domino meets
one row and two columns, and a vertical one meets two rows and one column.
Hence these $8m$ sums add up to $12m$. Pick a line with sum at least
$\frac32$. On every domino meeting this line, put the sum on a square of
the line. This works even if some sums are negative.

Conversely, write $\frac1{4m}$ on every square. Tile each $4\times4$
block as follows, with equal letters denoting one domino.
```
A A B C
D D B C
E F G G
E F H H
```
Each row or column meets exactly three dominoes in each of its $m$ blocks,
so its final sum is at most $3m\cdot\frac2{4m}=\frac32$. Take $m=506$.
$\square$
-/

namespace Bariz.Turkey.JTST2024.P2

open Finset

/-- An index records a group of four followed by the offset in it. -/
public abbrev Index (m : ℕ) := Fin m × Fin 4
public abbrev Line (m : ℕ) := Index m ⊕ Index m
public abbrev LocalCell := Fin 4 × Fin 4
public abbrev Cell (m : ℕ) := (Fin m × Fin m) × LocalCell

variable {m : ℕ}

@[expose] public def row (x : Cell m) : Index m := (x.1.1, x.2.1)
@[expose] public def col (x : Cell m) : Index m := (x.1.2, x.2.2)
@[expose] public def pos (i : Index m) : ℕ := 4 * i.1.val + i.2.val

@[expose] public def Next (i j : Index m) : Prop :=
  pos i + 1 = pos j ∨ pos j + 1 = pos i

/-- Each square has exactly one partner. Adjacency is in the whole board,
so dominoes can cross the boundaries between blocks. -/
public structure Tiling (m : ℕ) where
  mate : Cell m → Cell m
  back : Function.Involutive mate
  adjacent (x : Cell m) :
    (row x = row (mate x) ∧ Next (col x) (col (mate x))) ∨
    (col x = col (mate x) ∧ Next (row x) (row (mate x)))

@[expose] public def onLine (l : Line m) (x : Cell m) : Bool :=
  match l with
  | .inl i => decide (row x = i)
  | .inr j => decide (col x = j)

/-- Each number moves to a square of its domino, both to the same one. -/
@[expose] public def Allowed (T : Tiling m) (d : Cell m → Cell m) : Prop :=
  ∀ x, (d x = x ∨ d x = T.mate x) ∧ d (T.mate x) = d x

@[expose] public noncomputable def score (w : Cell m → ℝ) (d : Cell m → Cell m)
    (l : Line m) : ℝ := ∑ x, if onLine l (d x) then w x else 0

@[expose] public def Guaranteed (m : ℕ) (k : ℝ) : Prop :=
  ∀ (w : Cell m → ℝ), ∑ x, w x = 4 * m →
    ∀ T : Tiling m, ∃ d, Allowed T d ∧ ∃ l, k ≤ score w d l

noncomputable def potential (T : Tiling m) (w : Cell m → ℝ) (l : Line m) : ℝ :=
  ∑ x, if onLine l x ∨ onLine l (T.mate x) then w x else 0

/-- Break ties by any fixed ordering of the cells. -/
lemma aim (T : Tiling m) (w : Cell m → ℝ) (l : Line m) :
    ∃ d, Allowed T d ∧ score w d l = potential T w l := by
  let rank := Fintype.equivFin (Cell m)
  let choose (x y : Cell m) : Cell m :=
    if onLine l x = onLine l y then (if rank x ≤ rank y then x else y)
    else if onLine l x then x else y
  have symm (x y) : choose x y = choose y x := by
    unfold choose
    have inj : rank x = rank y → x = y := fun e => rank.injective e
    split_ifs <;> grind
  refine ⟨fun x => choose x (T.mate x), ?_, ?_⟩
  · intro x
    constructor
    · dsimp only [choose]
      split_ifs <;> simp
    · dsimp only
      rw [T.back, symm]
  · apply sum_congr rfl
    intro x _
    dsimp only [choose]
    split_ifs <;> grind

lemma pair_count (i j : Index m) (w : ℝ) :
    (∑ k, if i = k ∨ j = k then w else 0) = if i = j then w else 2 * w := by
  by_cases e : i = j
  · simp [e]
  rw [ite_eq_right e, two_mul]
  calc
    _ = ∑ k, ((if i = k then w else 0) + (if j = k then w else 0)) := by
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp_all
    _ = _ := by simp [sum_add_distrib]

lemma Next.ne {i j : Index m} (h : Next i j) : i ≠ j := by
  rintro rfl
  unfold Next at h
  omega

lemma three_lines (T : Tiling m) (w : Cell m → ℝ) :
    ∑ l, potential T w l = 3 * ∑ x, w x := by
  unfold potential
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_sum_type]
  simp only [onLine, decide_eq_true_eq, pair_count]
  rcases T.adjacent x with ⟨eq, ne⟩ | ⟨eq, ne⟩ <;> rw [ite_eq_left eq, ite_eq_right ne.ne] <;> ring

lemma lower (hm : 0 < m) : Guaranteed m (3 / 2) := by
  intro w total T
  have : Nonempty (Line m) := ⟨.inl (⟨0, hm⟩, 0)⟩
  have enough : (∑ _l : Line m, (3 / 2 : ℝ)) ≤ ∑ l, potential T w l := by
    rw [three_lines, total]
    simp only [sum_const, card_univ, Line, Index, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨l, _, large⟩ := exists_le_of_sum_le univ_nonempty enough
  obtain ⟨d, allowed, e⟩ := aim T w l
  exact ⟨d, allowed, l, e.symm ▸ large⟩

/-- Use horizontal dominoes in the top left and bottom right quarters. -/
def flip (i : Fin 4) : Fin 4 := ⟨i.val ^^^ 1, by fin_cases i <;> decide⟩

def partner (p : LocalCell) : LocalCell :=
  if p.1.val / 2 = p.2.val / 2 then (p.1, flip p.2) else (flip p.1, p.2)

def blocks (m : ℕ) : Tiling m where
  mate x := (x.1, partner x.2)
  back x := Prod.ext rfl ((show ∀ p, partner (partner p) = p by decide) x.2)
  adjacent x := by
    have localAdj : ∀ p : LocalCell,
        (p.1 = (partner p).1 ∧
          (p.2.val + 1 = (partner p).2.val ∨ (partner p).2.val + 1 = p.2.val)) ∨
        (p.2 = (partner p).2 ∧
          (p.1.val + 1 = (partner p).1.val ∨ (partner p).1.val + 1 = p.1.val)) := by decide
    simp only [row, col, Next, pos, Prod.mk.injEq, true_and]
    rcases localAdj x.2 with ⟨e, h⟩ | ⟨e, h⟩
    · exact Or.inl ⟨e, by omega⟩
    · exact Or.inr ⟨e, by omega⟩

/-- In one block, six of the sixteen initial numbers can contribute to each line. -/
lemma six (coord : LocalCell → Fin 4) (i : Fin 4) (w : ℝ)
    (count : (∑ p, if coord p = i ∨ coord (partner p) = i then 1 else 0 : ℕ) = 6) :
    (∑ p, if coord p = i ∨ coord (partner p) = i then w else 0) = 6 * w := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) count
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at h
  rw [← h, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

lemma block_score (l : Line m) (w : ℝ) :
    potential (blocks m) (fun _ => w) l = m * (6 * w) := by
  have rows : ∀ i : Fin 4, (∑ p : LocalCell,
      if p.1 = i ∨ (partner p).1 = i then 1 else 0 : ℕ) = 6 := by decide
  have cols : ∀ j : Fin 4, (∑ p : LocalCell,
      if p.2 = j ∨ (partner p).2 = j then 1 else 0 : ℕ) = 6 := by decide
  unfold potential
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases l with ⟨r, i⟩ | ⟨c, j⟩
  · simp only [onLine, row, blocks, decide_eq_true_eq, Prod.mk.injEq, ← and_or_left,
      ite_and, sum_ite_irrel, sum_const_zero, six Prod.fst i w (rows i)]
    simp
  · simp only [onLine, col, blocks, decide_eq_true_eq, Prod.mk.injEq, ← and_or_left,
      ite_and, sum_ite_irrel, sum_const_zero, six Prod.snd j w (cols j)]
    simp

lemma upper (hm : 0 < m) {k : ℝ} (h : Guaranteed m k) : k ≤ 3 / 2 := by
  let w : ℝ := 1 / (4 * m)
  have total : (∑ _ : Cell m, w) = 4 * m := by
    simp only [w, sum_const, card_univ, Cell, LocalCell, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  obtain ⟨d, valid, l, bound⟩ := h (fun _ => w) total (blocks m)
  apply bound.trans
  calc
    _ ≤ potential (blocks m) (fun _ => w) l := by
      apply sum_le_sum
      intro x _
      have pos : 0 ≤ w := by unfold w; positivity
      rcases (valid x).1 with e | e <;> rw [e] <;> split_ifs <;> grind
    _ = 3 / 2 := by
      rw [block_score]
      unfold w
      field_simp
      ring

public theorem four_blocks (hm : 0 < m) : IsGreatest {k | Guaranteed m k} (3 / 2) :=
  ⟨lower hm, fun _ h => upper hm h⟩

public theorem solution : IsGreatest {k | Guaranteed 506 k} (3 / 2) := four_blocks (by decide)

end Bariz.Turkey.JTST2024.P2
