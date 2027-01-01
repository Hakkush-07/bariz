module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Sum

/-!
# Turkey Junior Mathematical Olympiad 1998, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517013p2908451)

## Restatement

Place the integers $1,\ldots,9$ in the cells of a $3\times3$ board,
one per cell. Let $a$ be the largest of the three column minima and
$b$ the smallest of the three row maxima. In how many arrangements
does $a=b=4$?

## Solution

A column with minimum $4$ and a row with maximum $4$ must meet at
the cell containing $4$. Conversely, if $4$ is least in its column
and greatest in its row, this row bounds all column minima above by
$4$ and this column bounds all row maxima below by $4$.

There are nine choices for the location of $4$. The other two cells in
its row must contain smaller numbers, and the third smaller number
must occupy one of the four cells outside both this row and this column.
Once these positions are fixed, we may place $1,2,3$ in the three smaller
cells and $5,6,7,8,9$ in the remaining five cells in arbitrary order.
Each board is counted once, so the answer is $9\cdot4\cdot3!\cdot5!=25920$.
$\square$

## Formalization

The entries are shifted down by one. Thus $4$ is represented by $3$.
The largest column minimum is the greatest lower bound attained on at
least one column. We use the analogous description for the row maxima.
-/

namespace Bariz.Turkey.JMO1998.P2

open Finset

public abbrev Cell := Fin 3 × Fin 3
public abbrev Board := Cell ≃ Fin 9

@[expose] public def Good (b : Board) : Prop :=
  IsGreatest {v | ∃ c, ∀ r, v ≤ b (r, c)} 3 ∧ IsLeast {v | ∃ r, ∀ c, b (r, c) ≤ v} 3

private lemma cross (b : Board) :
    Good b ↔ ∃ p : Cell, (∀ r, 3 ≤ b (r, p.2)) ∧ ∀ c, b (p.1, c) ≤ 3 := by
  constructor
  · rintro ⟨⟨⟨c, hc⟩, _⟩, ⟨⟨r, hr⟩, _⟩⟩
    exact ⟨(r, c), hc, hr⟩
  · rintro ⟨p, hc, hr⟩
    refine ⟨⟨⟨p.2, hc⟩, ?_⟩, ⟨⟨p.1, hr⟩, ?_⟩⟩
    · rintro v ⟨c, h⟩
      exact (h p.1).trans (hr c)
    · rintro v ⟨r, h⟩
      exact (hc r).trans (h p.2)

private abbrev Pos := {p : Cell × Cell // p.2.1 ≠ p.1.1 ∧ p.2.2 ≠ p.1.2}

private def level (v : Fin 9) : Fin 3 :=
  if v = 3 then 1 else if v < 3 then 0 else 2

private def shade (p : Pos) (x : Cell) : Fin 3 :=
  if x = p.val.1 then 1 else if x.1 = p.val.1.1 ∨ x = p.val.2 then 0 else 2

private def row (x : Cell) := univ.filter fun y : Cell => y.1 = x.1 ∧ y ≠ x

private lemma pattern {b : Board} (h : Good b) : ∃ p, ∀ x, level (b x) = shade p x := by
  obtain ⟨a, hc, hr⟩ := (cross b).mp h
  have ha : b a = 3 := le_antisymm (hr a.2) (hc a.1)
  let small := univ.filter fun x => b x < 3
  have sz : #small = 3 := by
    have e := Fintype.card_congr (Equiv.subtypeEquivOfSubtype b (p := fun v => v < 3))
    rw [Fintype.card_subtype] at e
    exact e.trans (by decide)
  have sub : row a ⊆ small := by
    intro x hx
    obtain ⟨_, eq, ne⟩ := mem_filter.mp hx
    have le := hr x.2
    rw [← eq] at le
    exact mem_filter.mpr ⟨mem_univ _, le.lt_of_ne (fun h => ne (b.injective (h.trans ha.symm)))⟩
  have card : ∀ x, #(row x) = 2 := by decide
  obtain ⟨e, he⟩ := card_eq_one.mp (show #(small \ row a) = 1 by
    rw [card_sdiff_of_subset sub, sz, card])
  have rest (x : Cell) : b x < 3 ∧ ¬(x.1 = a.1 ∧ x ≠ a) ↔ x = e := by
    simpa [small, row] using (show x ∈ small \ row a ↔ x ∈ ({e} : Finset Cell) by rw [he])
  obtain ⟨lt, no⟩ := (rest e).mpr rfl
  have ec : e.2 ≠ a.2 := by
    intro eq
    have le := hc e.1
    rw [← eq] at le
    exact lt.not_ge le
  have er : e.1 ≠ a.1 := fun eq => no ⟨eq, fun u => ec (congrArg Prod.snd u)⟩
  refine ⟨⟨(a, e), er, ec⟩, fun x => ?_⟩
  by_cases ne : x = a
  · subst x; simp [level, shade, ha]
  have bn : b x ≠ 3 := fun u => ne (b.injective (u.trans ha.symm))
  have iff : b x < 3 ↔ x.1 = a.1 ∨ x = e := by
    constructor
    · intro l
      exact or_iff_not_imp_left.mpr fun n => (rest x).mp ⟨l, fun q => n q.1⟩
    · rintro (eq | rfl)
      · exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x, eq, ne⟩))).2
      exact lt
  simp [level, shade, ne, bn, iff]

private lemma good {b : Board} {p : Pos} (h : ∀ x, level (b x) = shade p x) : Good b := by
  refine (cross b).mpr ⟨p.val.1, fun r => ?_, fun c => ?_⟩
  · have eq := h (r, p.val.1.2)
    have ne : (r, p.val.1.2) ≠ p.val.2 := fun e => p.property.2 (by rw [← e])
    simp only [level, shade, ne, or_false] at eq
    split_ifs at eq <;> first | omega | grind
  · have eq := h (p.val.1.1, c)
    simp only [level, shade, true_or, ↓reduceIte] at eq
    split_ifs at eq <;> omega

private abbrev Assign (p : Pos) :=
  ∀ i, {x // shade p x = i} ≃ {v // level v = i}

private def fill (p : Pos) (f : Assign p) : Board :=
  ((Equiv.sigmaFiberEquiv (shade p)).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv level)

private lemma fill_level (p : Pos) (f : Assign p) (x : Cell) :
    level (fill p f x) = shade p x := (f _ ⟨x, rfl⟩).property

private lemma unique {p q : Pos} (eq : ∀ x, shade p x = shade q x) : p = q := by
  have e := eq p.val.1
  have a : p.val.1 = q.val.1 := by
    by_contra ne
    simp [shade, ne] at e
    split_ifs at e <;> contradiction
  have d := eq p.val.2
  have ne : p.val.2 ≠ p.val.1 := fun u => p.property.1 (congrArg Prod.fst u)
  have b : p.val.2 = q.val.2 := by
    by_contra bad
    simp [shade, ← a, ne, p.property.1, bad] at d
  exact Subtype.ext (Prod.ext a b)

private def build (s : Σ p, Assign p) := fill s.1 s.2

private lemma injective : Function.Injective build := by
  rintro ⟨p, f⟩ ⟨q, g⟩ h
  change fill p f = fill q g at h
  have eq : p = q := unique fun x => by rw [← fill_level p f, h, fill_level]
  subst q
  have fg : f = g := by
    funext i
    apply Equiv.ext
    rintro ⟨x, rfl⟩
    exact Subtype.ext (Equiv.congr_fun h x)
  rw [fg]

private lemma range : {b : Board | Good b} = Set.range build := by
  ext b
  constructor
  · intro h
    obtain ⟨p, hp⟩ := pattern h
    exact ⟨⟨p, fun i => b.subtypeEquiv (fun x => by rw [hp])⟩, Equiv.ext fun _ => rfl⟩
  · rintro ⟨⟨p, f⟩, rfl⟩
    exact good (fill_level p f)

private lemma assignments (p : Pos) : Fintype.card (Assign p) = 720 := by
  have sizes : ∀ q : Pos, ∀ i, Fintype.card {x // shade q x = i} =
      Fintype.card {v // level v = i} := by decide
  rw [Fintype.card_pi]
  calc
    _ = ∏ i, (Fintype.card {v // level v = i}).factorial := by
      apply prod_congr rfl
      intro i _
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (sizes p i)), sizes]
    _ = 720 := by decide

public theorem solution : {b : Board | Good b}.ncard = 25920 := by
  rw [range, Set.ncard_range_of_injective injective, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [assignments]
  rw [sum_const, card_univ, show Fintype.card Pos = 36 by decide]
  rfl

end Bariz.Turkey.JMO1998.P2
