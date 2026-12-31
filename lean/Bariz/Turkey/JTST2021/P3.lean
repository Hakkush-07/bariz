module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-!
# Turkey JBMO Team Selection Test 2021, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2571248p22074071)

## Restatement

There are $28$ cities. Each has one airport, which is small, medium or
large. Some pairs of cities are connected by a two-way flight. Every
cycle through at least three distinct cities, with no city repeated
except the starting city at the end, visits all three airport sizes.
What is the maximum number of pairs of cities connected by a flight?

## Solution

**Answer.** $53$. For $n\ge 2$ cities the answer is $2n-3$.

If any airport size is missing, the graph is a forest, so there are at
most $n-1$ flights. Otherwise, delete each size in turn. Each time we
get a nonempty forest, with at most one fewer edge than vertices.
Every vertex is counted twice and every edge at least once. Thus the
number of flights is at most $2n-3$.

Take one small and one medium airport and make all the others large.
Connect the first two cities to each other and each of them to every
remaining city. Deleting any one size leaves a star, so the condition
holds. This gives $1+2(n-2)=2n-3$ flights. $\square$
-/

namespace Bariz.Turkey.JTST2021.P3

open SimpleGraph Finset

variable {V : Type} [Fintype V]

private def withoutSize (c : V → Fin 3) (i : Fin 3) : Finset V := univ.filter (fun x => c x ≠ i)

/-- A cycle misses a size exactly when it survives deleting that size. -/
@[expose] public def Valid (G : SimpleGraph V) (c : V → Fin 3) : Prop :=
  ∀ i : Fin 3, (G.induce (↑(univ.filter fun x => c x ≠ i) : Set V)).IsAcyclic

@[expose] public def Possible (n k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (c : V → Fin 3),
    Fintype.card V = n ∧ Valid G c ∧ G.edgeFinset.card = k

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma forest_bound [DecidableEq V] (s : Finset V) (hs : s.Nonempty)
    (ac : (G.induce (s : Set V)).IsAcyclic) :
    (G.edgeFinset.filter (fun e => e.toFinset ⊆ s)).card + 1 ≤ s.card := by
  have ne := hs.to_subtype
  rw [card_filter_edgeFinset_toFinset_subset, ← Set.ncard_coe_finset, coe_edgeFinset]
  have size : Nat.card ↥(s : Set V) = s.card := by simp
  exact ac.ncard_edgeSet_add_one_le_card.trans_eq size

private lemma upper (c : V → Fin 3) (h : Valid G c) (hn : 2 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  classical
  by_cases all : ∀ i, (withoutSize c i).Nonempty
  · let E (i : Fin 3) := G.edgeFinset.filter (fun e => e.toFinset ⊆ withoutSize c i)
    have bound (i : Fin 3) : (E i).card + 1 ≤ (withoutSize c i).card :=
      forest_bound G (withoutSize c i) (all i) (h i)
    have cover : G.edgeFinset ⊆ E 0 ∪ E 1 ∪ E 2 := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have missing : ∃ i : Fin 3, c x ≠ i ∧ c y ≠ i := by
          generalize c x = a
          generalize c y = b
          revert a b
          decide
        obtain ⟨i, hx, hy⟩ := missing
        have mem : s(x, y) ∈ E i := by
          refine mem_filter.mpr ⟨he, ?_⟩
          intro z hz
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> simp [withoutSize, hx, hy]
        fin_cases i <;> simp only [mem_union] <;> tauto
    have count : (withoutSize c 0).card + (withoutSize c 1).card + (withoutSize c 2).card =
        2 * Fintype.card V := by
      unfold withoutSize
      rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
      have e (x : V) : (if c x ≠ 0 then 1 else 0) + (if c x ≠ 1 then 1 else 0) +
          (if c x ≠ 2 then 1 else 0) = 2 := by generalize c x = a; revert a; decide
      simp_rw [e]
      simp [Nat.mul_comm]
    have one := card_le_card cover
    have two := card_union_le (E 0 ∪ E 1) (E 2)
    have three := card_union_le (E 0) (E 1)
    have := bound 0
    have := bound 1
    have := bound 2
    omega
  · push Not at all
    obtain ⟨i, empty⟩ := all
    obtain ⟨j, ne⟩ := exists_ne i
    have full : withoutSize c j = univ := by
      ext x
      have eq : c x = i := by
        by_contra bad
        exact (nonempty_iff_ne_empty.mp ⟨x, by simp [withoutSize, bad]⟩) empty
      simp [withoutSize, eq, ne.symm]
    have ac : (G.induce (↑(univ : Finset V) : Set V)).IsAcyclic := full ▸
      (show (G.induce (↑(withoutSize c j) : Set V)).IsAcyclic from h j)
    have neV : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
    have bound := forest_bound G univ neV ac
    simp only [subset_univ, filter_true, card_univ] at bound
    omega

/-- Join both exceptional cities to every other city. -/
private lemma two_stars {a b : V} (ne : a ≠ b) :
    Possible (Fintype.card V) (2 * Fintype.card V - 3) := by
  classical
  let c (x : V) : Fin 3 := if x = a then 0 else if x = b then 1 else 2
  let H := starGraph a ⊔ starGraph b
  refine ⟨V, inferInstance, H, inferInstance, c, rfl, ?_, ?_⟩
  · intro i
    let S := withoutSize c i
    change (H.induce (S : Set V)).IsAcyclic
    by_cases h : i = 0
    · refine IsAcyclic.anti (G' := (starGraph b).induce (S : Set V)) ?_
        ((isAcyclic_starGraph b).induce _)
      intro x y e
      rcases induce_adj.mp e with bad | good
      · have hx : x.val ≠ a := by
          intro eq
          have := x.property
          simp [S, withoutSize, c, eq, h] at this
        have hy : y.val ≠ a := by
          intro eq
          have := y.property
          simp [S, withoutSize, c, eq, h] at this
        exact ((starGraph_adj.mp bad).2.elim hx hy).elim
      · exact good
    · refine IsAcyclic.anti (G' := (starGraph a).induce (S : Set V)) ?_
        ((isAcyclic_starGraph a).induce _)
      intro x y e
      rcases induce_adj.mp e with good | other
      · exact good
      · obtain ⟨diff, adj⟩ := starGraph_adj.mp other
        apply induce_adj.mpr
        apply starGraph_adj.mpr
        refine ⟨diff, ?_⟩
        have hx := (mem_filter.mp x.property).2
        have hy := (mem_filter.mp y.property).2
        by_contra! bad
        simp only [c, bad.1, bad.2, ↓reduceIte] at hx hy
        rcases adj with ex | ey
        · simp [ex, Ne.symm (fun e => diff (ex.trans e))] at hx hy
          omega
        · rw [ite_eq_right (fun e => diff (e.trans ey.symm))] at hx
          rw [ite_eq_left ey] at hy
          omega
  · have inter : (starGraph a).edgeFinset ∩ (starGraph b).edgeFinset = {s(a,b)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [mem_inter, mem_edgeFinset, mem_edgeSet, starGraph_adj,
          mem_singleton, Sym2.eq_iff]
        grind
    have count := card_union_add_card_inter (starGraph a).edgeFinset (starGraph b).edgeFinset
    rw [inter, card_singleton] at count
    have := (isTree_starGraph a).card_edgeFinset
    have := (isTree_starGraph b).card_edgeFinset
    have eq [Fintype ↑H.edgeSet] : H.edgeFinset =
        (starGraph a).edgeFinset ∪ (starGraph b).edgeFinset := by
      ext e
      simp only [mem_edgeFinset, mem_union, H, edgeSet_sup, Set.mem_union]
    refine Eq.trans (congrArg Finset.card (@eq H.fintypeEdgeSet)) ?_
    omega

public theorem maximum (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {k | Possible n k} (2 * n - 3) := by
  constructor
  · have ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simpa using two_stars ne
  · rintro _ ⟨V, inst, H, dec, c, rfl, h, rfl⟩
    exact upper H c h hn

public theorem solution : IsGreatest {k | Possible 28 k} 53 :=
  maximum 28 (by decide)

end Bariz.Turkey.JTST2021.P3
