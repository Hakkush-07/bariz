module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey Junior Mathematical Olympiad 2011, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h487007p2728815)

## Restatement

Each student chooses one of $20$ mathematics problems and one of $11$ physics
problems. No two students choose the same pair. Each student chooses at least one
problem that at most one other student chooses. What is the maximum possible
number of students?

## Solution

**Answer.** $54$.

Call a problem popular if at least three students choose it. If at most one
mathematics problem is popular, there are at most $11+19\cdot2=49$ students.
Likewise, if at most one physics problem is popular, there are at most
$20+10\cdot2=40$ students.

Otherwise at most $18$ mathematics problems and $9$ physics problems are
unpopular. Every student chooses at least one of these, giving at most
$2(18+9)=54$ students.

Distinguish two problems of each subject. Take every pair in which exactly one
problem is distinguished. We obtain $2\cdot9+18\cdot2=54$ students, and each
undistinguished problem is chosen exactly twice. $\square$
-/

namespace Bariz.Turkey.JMO2011.P4

open Finset

public abbrev Pair := Fin 20 × Fin 11

variable {α : Type} [DecidableEq α]

private def fibre (S : Finset Pair) (f : Pair → α) (a : α) :=
  S.filter fun x => f x = a

/-- The students whose chosen problem in this subject is unpopular. -/
private def few (S : Finset Pair) (f : Pair → α) :=
  S.filter fun x => (fibre S f (f x)).card ≤ 2

private lemma estimate [Fintype α] (S : Finset Pair) (f : Pair → α) {b : ℕ}
    (bound : ∀ a, (fibre S f a).card ≤ b) (big : 2 * Fintype.card α + b < S.card) :
    (few S f).card + 4 ≤ 2 * Fintype.card α := by
  let U := univ.filter fun a => (fibre S f a).card ≤ 2
  have small : (few S f).card ≤ U.card * 2 := by
    have h : Set.MapsTo f ↑(few S f) ↑U :=
      fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    rw [card_eq_sum_card_fiberwise h]
    calc
      _ ≤ ∑ _a ∈ U, 2 := by
        refine sum_le_sum fun a ha => le_trans (card_le_card ?_) (mem_filter.mp ha).2
        exact fun x hx => mem_filter.mpr
          ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
      _ = _ := by simp
  have large : (S \ few S f).card ≤ (univ \ U).card * b := by
    have h : Set.MapsTo f ↑(S \ few S f) ↑(univ \ U) := by
      intro x hx
      obtain ⟨hx, no⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun hu =>
        no (mem_filter.mpr ⟨hx, (mem_filter.mp hu).2⟩)⟩
    rw [card_eq_sum_card_fiberwise h]
    calc
      _ ≤ ∑ _a ∈ univ \ U, b := by
        refine sum_le_sum fun a _ => le_trans (card_le_card ?_) (bound a)
        exact fun x hx => mem_filter.mpr
          ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
      _ = _ := by simp
  have sub : few S f ⊆ S := filter_subset _ _
  rw [card_sdiff_of_subset sub, card_sdiff_of_subset (subset_univ U), card_univ] at large
  have hu : U.card ≤ Fintype.card α := card_le_univ _
  by_cases h : Fintype.card α - U.card ≤ 1
  · have := Nat.mul_le_mul_right b h
    omega
  · omega

@[expose] public def Valid (S : Finset Pair) : Prop :=
  ∀ x ∈ S, (S.filter fun y => y.1 = x.1).card ≤ 2 ∨ (S.filter fun y => y.2 = x.2).card ≤ 2

private lemma upper (S : Finset Pair) (ok : Valid S) : S.card ≤ 54 := by
  by_contra! big
  have m := estimate S Prod.fst (b := 11) (fun a => by
    apply le_trans (card_le_card (t := {a} ×ˢ (univ : Finset (Fin 11))) ?_) (by simp)
    exact fun x hx => mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hx).2, mem_univ _⟩)
    (by simp; omega)
  have p := estimate S Prod.snd (b := 20) (fun a => by
    apply le_trans (card_le_card (t := (univ : Finset (Fin 20)) ×ˢ {a}) ?_) (by simp)
    exact fun x hx => mem_product.mpr ⟨mem_univ _, mem_singleton.mpr (mem_filter.mp hx).2⟩)
    (by simp; omega)
  have cover : S ⊆ few S Prod.fst ∪ few S Prod.snd := by
    intro x hx
    exact mem_union.mpr ((ok x hx).imp (fun h => mem_filter.mpr ⟨hx, h⟩)
      (fun h => mem_filter.mpr ⟨hx, h⟩))
  have := (card_le_card cover).trans (card_union_le _ _)
  simp only [Fintype.card_fin] at m p
  omega

public theorem solution : IsGreatest {k | ∃ S : Finset Pair, Valid S ∧ S.card = k} 54 := by
  refine ⟨?_, ?_⟩
  · let M : Finset (Fin 20) := {0, 1}
    let P : Finset (Fin 11) := {0, 1}
    let S := (M ×ˢ (univ \ P)) ∪ ((univ \ M) ×ˢ P)
    have hm : M.card = 2 := by decide
    have hp : P.card = 2 := by decide
    refine ⟨S, ?_, ?_⟩
    · intro x hx
      by_cases h : x.1 ∈ M
      · right
        apply le_trans (card_le_card (t := M ×ˢ {x.2}) ?_) (by simp [hm])
        intro y hy
        obtain ⟨hy, eq⟩ := mem_filter.mp hy
        refine mem_product.mpr ⟨?_, mem_singleton.mpr eq⟩
        rcases mem_union.mp hy with h₁ | h₂
        · exact (mem_product.mp h₁).1
        · have xy : x.2 ∈ P := eq ▸ (mem_product.mp h₂).2
          rcases mem_union.mp hx with a | b
          · exact ((mem_sdiff.mp (mem_product.mp a).2).2 xy).elim
          · exact ((mem_sdiff.mp (mem_product.mp b).1).2 h).elim
      · left
        apply le_trans (card_le_card (t := {x.1} ×ˢ P) ?_) (by simp [hp])
        intro y hy
        obtain ⟨hy, eq⟩ := mem_filter.mp hy
        refine mem_product.mpr ⟨mem_singleton.mpr eq, ?_⟩
        rcases mem_union.mp hy with h₁ | h₂
        · exact (h (eq ▸ (mem_product.mp h₁).1)).elim
        · exact (mem_product.mp h₂).2
    · have d : Disjoint (M ×ˢ (univ \ P)) ((univ \ M) ×ˢ P) :=
        disjoint_left.mpr fun _ ha hb =>
          (mem_sdiff.mp (mem_product.mp hb).1).2 (mem_product.mp ha).1
      unfold S
      rw [card_union_of_disjoint d, card_product, card_product,
        card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, hm, hp]
  · rintro _ ⟨S, ok, rfl⟩
    exact upper S ok

end Bariz.Turkey.JMO2011.P4
