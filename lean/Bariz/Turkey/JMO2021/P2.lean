module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Data.Finset.Prod

/-!
# Turkey Junior Mathematical Olympiad 2021, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2752325p24036795)

## Restatement

Number the rows of a $29\times29$ board from top to bottom and the columns
from left to right. We choose some squares. For each chosen square, at most
one other chosen square has both row and column numbers at least as large.
How many squares can we choose at most?

## Solution

**Answer.** $43$. As in the discussion, we count only the other chosen
squares when checking the condition. More generally, for an $n\times n$
board the answer is $n+\lfloor n/2\rfloor$.

Mark the rightmost chosen square in each nonempty row and the bottommost
chosen square in each nonempty column. Every chosen square gets a mark,
since otherwise it has a chosen square to its right and another below.
If we chose $s$ squares and $m$ of them got two marks, then $s+m\le2n$.

Now take any square with just one mark. If it lacks the row mark, the
chosen square to its right must have both marks, since any further square
to the right or below would give a second forbidden neighbour. Similarly
a square lacking the column mark has a doubly marked square below it.
Each row and each column contains at most two chosen squares. Thus at most
two singly marked squares can correspond to any doubly marked square,
giving $s\le3m$. Together these inequalities give $2s\le3n$.

Choose the entire diagonal from top right to bottom left. Also choose the
square immediately to the right of each diagonal square in an even-numbered
row, numbering from $1$. An extra square has no chosen square farther
southeast. For a diagonal square in row $i$, only its immediate right
and lower neighbours can qualify. At most one is chosen, since only one
of $i,i+1$ is even. $\square$
-/

namespace Bariz.Turkey.JMO2021.P2

open Finset

/-- Coordinates start at zero. The product order compares both coordinates. -/
@[expose] public def Good (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p < q → p < r → q = r

open Classical in
noncomputable def last (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :=
  s.filter fun p => ∀ q ∈ s, p < q → f q ≠ f p

variable {s : Finset (ℕ × ℕ)} {n : ℕ}

lemma later {f : ℕ × ℕ → ℕ} {p : ℕ × ℕ} (hp : p ∈ s) (h : p ∉ last s f) :
    ∃ q ∈ s, p < q ∧ f q = f p := by
  classical
  by_contra! bad
  exact h (mem_filter.mpr ⟨hp, bad⟩)

lemma row_or_column (h : Good s) :
    last s Prod.fst ∪ last s Prod.snd = s := by
  classical
  refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
  intro p hp
  by_contra bad
  obtain ⟨a, b⟩ := not_or.mp (mt mem_union.mpr bad)
  obtain ⟨q, hq, pq, e⟩ := later hp a
  obtain ⟨r, hr, pr, d⟩ := later hp b
  obtain rfl := h p hp q hq r hr pq pr
  exact pq.ne' (Prod.ext e d)

lemma marks (h : Good s) (f g : ℕ × ℕ → ℕ)
    (bound : ∀ p ∈ s, f p < n)
    (line : ∀ p q, f p = f q → p < q ∨ p = q ∨ q < p) :
    (last s f).card ≤ n ∧ (s \ last s f).card ≤ (last s f ∩ last s g).card := by
  classical
  have bottom {p q : ℕ × ℕ} (hp : p ∈ s) (hq : q ∈ s) (lt : p < q) :
      q ∈ last s f ∩ last s g := by
    have stop (u : ℕ × ℕ → ℕ) : q ∈ last s u := by
      refine mem_filter.mpr ⟨hq, ?_⟩
      intro r hr qr
      exact (qr.ne (h p hp q hq r hr lt (lt.trans qr))).elim
    exact mem_inter.mpr ⟨stop _, stop _⟩
  constructor
  · rw [← card_range n]
    refine card_le_card_of_injOn f (fun p hp => mem_range.mpr (bound _ (mem_filter.mp hp).1)) ?_
    intro p hp q hq eq
    obtain ⟨a, b⟩ := mem_filter.mp hp
    obtain ⟨c, d⟩ := mem_filter.mp hq
    rcases line p q eq with l | e | l
    · exact (b q c l eq.symm).elim
    · exact e
    · exact (d p a l eq).elim
  · refine le_trans (b := ((last s f ∩ last s g).image f).card) ?_ card_image_le
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨a, b⟩ := mem_sdiff.mp hp
      obtain ⟨q, hq, pq, eq⟩ := later a b
      exact mem_image.mpr ⟨q, bottom a hq pq, eq⟩
    · intro p hp q hq eq
      obtain ⟨a, b⟩ := mem_sdiff.mp hp
      obtain ⟨c, d⟩ := mem_sdiff.mp hq
      rcases line p q eq with l | e | l
      · exact (d (mem_inter.mp (bottom a c l)).1).elim
      · exact e
      · exact (b (mem_inter.mp (bottom c a l)).1).elim

lemma upper (hs : s ⊆ range n ×ˢ range n) (h : Good s) : s.card ≤ n + n / 2 := by
  classical
  have pair (p : ℕ × ℕ) (hp : p ∈ s) := mem_product.mp (hs hp)
  have row := marks h Prod.fst Prod.snd (fun p hp => mem_range.mp (pair p hp).1) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    change a = c at e
    subst c
    rcases lt_trichotomy b d with l | rfl | l
    · exact Or.inl ⟨⟨le_rfl, l.le⟩, fun t => l.not_ge t.2⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨le_rfl, l.le⟩, fun t => l.not_ge t.2⟩))
  have col := marks h Prod.snd Prod.fst (fun p hp => mem_range.mp (pair p hp).2) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    change b = d at e
    subst d
    rcases lt_trichotomy a c with l | rfl | l
    · exact Or.inl ⟨⟨l.le, le_rfl⟩, fun t => l.not_ge t.1⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨⟨l.le, le_rfl⟩, fun t => l.not_ge t.1⟩))
  rw [inter_comm] at col
  have sum := card_union_add_card_inter (last s Prod.fst) (last s Prod.snd)
  rw [row_or_column h] at sum
  have a := card_sdiff_add_card_eq_card (show last s Prod.fst ⊆ s from filter_subset _ _)
  have b := card_sdiff_add_card_eq_card (show last s Prod.snd ⊆ s from filter_subset _ _)
  omega

lemma construction (n : ℕ) :
    ∃ s : Finset (ℕ × ℕ), s ⊆ range n ×ˢ range n ∧ Good s ∧ s.card = n + n / 2 := by
  let D := (range n).image (fun i => (i, n - 1 - i))
  let E := (range (n / 2)).image (fun i => (2 * i + 1, n - (2 * i + 1)))
  have shape {p : ℕ × ℕ} (hp : p ∈ D ∪ E) :
      p.1 < n ∧ p.2 < n ∧ (p.1 + p.2 + 1 = n ∨ (p.1 + p.2 = n ∧ p.1 % 2 = 1)) := by
    rcases mem_union.mp hp with d | e
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp d
      have := mem_range.mp hi
      dsimp
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp e
      have := mem_range.mp hi
      dsimp
      omega
  refine ⟨D ∪ E, fun p hp => mem_product.mpr
    ⟨mem_range.mpr (shape hp).1, mem_range.mpr (shape hp).2.1⟩, ?_, ?_⟩
  · intro p hp q hq r hr pq pr
    have a := (shape hp).2.2
    have b := (shape hq).2.2
    have c := (shape hr).2.2
    have strict {x y : ℕ × ℕ} (l : x < y) : x.1 < y.1 ∨ x.2 < y.2 := by
      by_contra! e
      exact l.not_ge e
    have strictq := strict pq
    have strictr := strict pr
    obtain ⟨u, v⟩ := pq.le
    obtain ⟨w, z⟩ := pr.le
    exact Prod.ext (by omega) (by omega)
  · have dis : Disjoint D E := by
      apply disjoint_left.mpr
      intro p d e
      obtain ⟨i, hi, rfl⟩ := mem_image.mp d
      obtain ⟨j, hj, eq⟩ := mem_image.mp e
      simp only [Prod.mk.injEq] at eq
      have := mem_range.mp hi
      omega
    rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      card_image_of_injective _ (by intro i j e; simp only [Prod.mk.injEq] at e; omega),
      card_range, card_range]

public theorem maximum (n : ℕ) :
    IsGreatest {k | ∃ s : Finset (ℕ × ℕ), s ⊆ range n ×ˢ range n ∧ Good s ∧ s.card = k}
      (n + n / 2) := by
  refine ⟨construction n, ?_⟩
  rintro _ ⟨_, hs, h, rfl⟩
  exact upper hs h

public theorem solution :
    IsGreatest {k | ∃ s : Finset (ℕ × ℕ), s ⊆ range 29 ×ˢ range 29 ∧ Good s ∧ s.card = k} 43 :=
  maximum 29

end Bariz.Turkey.JMO2021.P2
