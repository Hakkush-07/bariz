module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card

/-!
# Turkey Junior Mathematical Olympiad 2015, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1171268p5626357)

## Restatement

Each of $100$ paintings in an exhibition uses exactly $k$ colours. Any $20$
paintings have a colour in common, but no colour occurs in all $100$ paintings.
Find the smallest possible value of $k$.

## Solution

**Answer.** $20$.

Fix a painting. For each of its $k$ colours choose a painting missing that
colour. Together with the first painting, these form a group of at most $k+1$
paintings with no common colour. If $k<20$, we could enlarge this group to
$20$ paintings, a contradiction.

Conversely, take $21$ colours and omit a different colour from each of the
first $21$ paintings. In every remaining painting omit just the first colour.
Each painting uses $20$ colours, and any $20$ paintings together omit at most
$20$ of the colours, so they have a colour in common. $\square$
-/

namespace Bariz.Turkey.JMO2015.P2

open Finset

@[expose] public def Possible (n r k : ℕ) : Prop :=
  ∃ (C : Type) (paint : Fin n → Finset C),
    (∀ i, (paint i).card = k) ∧
    (∀ s : Finset (Fin n), s.card = r → ∃ c, ∀ i ∈ s, c ∈ paint i) ∧
    ∀ c, ∃ i, c ∉ paint i

public theorem minimum {n r : ℕ} (h : r < n) :
    Possible n r r ∧ ∀ k, Possible n r k → r ≤ k := by
  constructor
  · let skip (i : Fin n) : Fin (r + 1) := if z : i.val ≤ r then ⟨i.val, by omega⟩ else 0
    refine ⟨Fin (r + 1), fun i => univ.erase (skip i), ?_, ?_, ?_⟩
    · intro i
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    · intro s hs
      have lt : (s.image skip).card < (univ : Finset (Fin (r + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt card_image_le (by omega)
      obtain ⟨c, hc, miss⟩ := exists_mem_notMem_of_card_lt_card lt
      exact ⟨c, fun i hi => mem_erase.mpr ⟨fun e => miss (mem_image.mpr ⟨i, hi, e.symm⟩), hc⟩⟩
    · intro c
      let i : Fin n := ⟨c.val, by omega⟩
      have he : skip i = c := by simp [skip, i, Nat.le_of_lt_succ c.isLt]
      exact ⟨i, he ▸ notMem_erase _ _⟩
  · rintro k ⟨C, paint, size, common, missing⟩
    by_contra! small
    choose other ho using missing
    let i : Fin n := ⟨0, by omega⟩
    let group := insert i ((paint i).image other)
    have bound : group.card ≤ r :=
      (card_insert_le _ _).trans (by
        have le : ((paint i).image other).card ≤ k := card_image_le.trans (size i).le
        omega)
    obtain ⟨s, sub, card⟩ := exists_superset_card_eq bound (by simp; omega)
    obtain ⟨c, hc⟩ := common s card
    have mem := hc i (sub (mem_insert_self ..))
    exact ho c (hc (other c) (sub (mem_insert_of_mem (mem_image_of_mem other mem))))

public theorem solution : Possible 100 20 20 ∧ ∀ k, Possible 100 20 k → 20 ≤ k :=
  minimum (by decide)

end Bariz.Turkey.JMO2015.P2
