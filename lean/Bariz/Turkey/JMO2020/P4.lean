module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Junior Mathematical Olympiad 2020, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2476175p20758433)

## Restatement

Each dwarf has three hats bearing distinct numbers from $1$ to $28$.
They wear them in increasing order at three festivals. No two dwarves
wear the same number at more than one festival. What is the largest
possible number of dwarves?

## Solution

**Answer.** $182$. More generally, for $2m$ numbers the maximum is
$m(m-1)$.

Write each dwarf's numbers as $a<b<c$. If $b\le m$, record $(a,b)$.
If $b>m$, record $(c-m,b-m)$. These are ordered pairs of distinct
numbers from $1$ to $m$. The order tells us which two festivals were
recorded, so no two dwarves can give the same pair.

Conversely take all triples in arithmetic progression. Any two entries
in specified positions determine the third. Also, each increasing pair
in the first half extends to such a triple by appending $2b-a$, and
each increasing pair in the second half by prepending $2b-c$. Both
extensions stay within the allowed range. Thus every ordered pair above
occurs. $\square$
-/

namespace Bariz.Turkey.JMO2020.P4

open Finset

public abbrev Hats := ℕ × ℕ × ℕ

@[expose] public def Valid (n : ℕ) (S : Finset Hats) : Prop :=
  (∀ t ∈ S, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ n) ∧
  ∀ t ∈ S, ∀ u ∈ S, (t.1 = u.1 ∧ t.2.1 = u.2.1) ∨
    (t.1 = u.1 ∧ t.2.2 = u.2.2) ∨ (t.2.1 = u.2.1 ∧ t.2.2 = u.2.2) → t = u

private def record (m : ℕ) (t : Hats) : ℕ × ℕ :=
  if t.2.1 ≤ m then (t.1, t.2.1) else (t.2.2 - m, t.2.1 - m)

private def pairs (m : ℕ) := (Icc 1 m).offDiag

private lemma count (m : ℕ) : (pairs m).card = m * m - m := by
  simp [pairs, offDiag_card, Nat.card_Icc]

private lemma upper {m : ℕ} {S : Finset Hats} (h : Valid (2 * m) S) :
    S.card ≤ m * m - m := by
  rw [← count]
  apply card_le_card_of_injOn (record m)
  · rintro ⟨a,b,c⟩ ht
    have ht' := h.1 _ ht
    simp only [pairs, mem_coe, mem_offDiag, mem_Icc, record] at *
    split <;> dsimp <;> omega
  · rintro ⟨a,b,c⟩ ht ⟨d,e,f⟩ hu eq
    have ht' := h.1 _ ht
    have hu' := h.1 _ hu
    apply h.2 _ ht _ hu
    simp only [record] at eq
    simp only at ht' hu' ⊢
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

private def extend (m : ℕ) (p : ℕ × ℕ) : Hats :=
  if p.1 < p.2 then (p.1, p.2, 2 * p.2 - p.1)
  else (2 * p.2 + m - p.1, p.2 + m, p.1 + m)

private lemma progression {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs m) :
    let t := extend m p
    (1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 2 * m) ∧
    t.1 + t.2.2 = 2 * t.2.1 ∧ record m t = p := by
  rcases p with ⟨a,b⟩
  simp only [pairs, mem_offDiag, mem_Icc] at hp
  by_cases lt : a < b
  · have le : b ≤ m := by omega
    simp only [extend, record, lt, le, ↓reduceIte, and_true, true_and]
    omega
  · have gt : ¬ b + m ≤ m := by omega
    simp only [extend, record, lt, gt, ↓reduceIte, Prod.mk.injEq]
    omega

public theorem maximum (m : ℕ) :
    IsGreatest {k | ∃ S, Valid (2 * m) S ∧ S.card = k} (m * m - m) := by
  refine ⟨⟨(pairs m).image (extend m), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact (progression hp).1
  · intro t ht u hu matchTwo
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    have ep := (progression hp).2.1
    have eq := (progression hq).2.1
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · rw [card_image_of_injOn, count]
    intro p hp q hq eq
    exact (progression hp).2.2.symm.trans
      ((congrArg (record m) eq).trans (progression hq).2.2)
  · rintro k ⟨S, h, rfl⟩
    exact upper h

public theorem solution : IsGreatest {k | ∃ S, Valid 28 S ∧ S.card = k} 182 :=
  maximum 14

end Bariz.Turkey.JMO2020.P4
