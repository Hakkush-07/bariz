module

public import Mathlib.Logic.Relation
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Team Selection Test 2026, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804647p37636471) ·
[Author's solution](https://hakan-karakus.com/problems#2026-turkiye-tst-p9)

## Restatement

On a planet with finitely many cities, some pairs of cities are connected by
one-way flights. Prove that the cities can be partitioned into countries,
with one city in each country designated as its capital, so that both of
the following conditions hold.

(i) No city can be reached from a different city in the same country by a
sequence of flights.

(ii) For any two capitals, at least one can be reached from the other by a
sequence of flights.

## Solution

Represent the cities by the vertices of a directed graph, with a directed edge for
each one-way flight.

![One-way flights among sixteen cities](../../../../static/figures/tst2026-p9-1.png)

Call a maximal set of mutually reachable cities a *region*. Distinct regions are
disjoint, and every city belongs to a region, possibly one containing only that city.

Call a sequence of cities *reachable* if, for every consecutive pair, the first city
can reach the second.

![The five regions of the graph](../../../../static/figures/tst2026-p9-2.png)

If some city in a region $\mathcal{U}$ can reach a city in a region $\mathcal{V}$,
then every city in $\mathcal{U}$ can reach every city in $\mathcal{V}$. Within each
region, choose a linear ordering of its cities. Say that a city $A$ can *specially
reach* a city $B$ if either $A$ and $B$ lie in different regions and the region of $A$
can reach the region of $B$, or they lie in the same region and $A$ precedes $B$ in
the chosen ordering. A *specially reachable sequence* is defined using this relation
between consecutive cities.

![An ordering of each region](../../../../static/figures/tst2026-p9-3.png)

Assign to each city a score equal to the length of the longest specially reachable
sequence ending at that city. Such a sequence cannot visit a city twice, since it
never returns to a region it has left, and within each region it follows the chosen
order.

![Longest path scores](../../../../static/figures/tst2026-p9-4.png)

Choose a longest specially reachable sequence. If there is more than one, choose any
of them. Let its length be $k$. The cities in this sequence will be the capitals.

![A sequence of ten capitals](../../../../static/figures/tst2026-p9-5.png)

The scores of the cities in this sequence are $1,2,3,\ldots,k$. Indeed, any longer
sequence ending at its $i$th city could be followed by the remaining $k-i$ cities,
contradicting maximality. For each capital, form its country from all cities having
the same score.

![Countries grouped by score](../../../../static/figures/tst2026-p9-6.png)

For any two capitals, the one appearing earlier in the selected sequence can reach the
later one. It remains to verify the condition within each country. Suppose that a city
$A$ can reach a distinct city $B$ in a country of score $m$. Let
$A_1,A_2,\ldots,A_m=A$ and $B_1,B_2,\ldots,B_m=B$ be longest specially reachable
sequences ending at $A$ and $B$, respectively. The cities $A$ and $B$ cannot lie in
the same region, since within a region we could append the later city to a longest
sequence ending at the earlier one. Hence $A$ can specially reach $B$, and
$A_1,A_2,\ldots,A_m=A,B$ is a specially reachable sequence of length $m+1$ ending at
$B$. This contradicts the fact that $B$ has score $m$. Therefore, no city in a country
can reach another city in the same country. $\square$

## Formalization

Number the cities arbitrarily. Say $x$ precedes $y$ if $x$ can reach $y$
and, in the case of mutual reachability, the number of $x$ is smaller.
This orders each strongly connected region internally. The relation is
strict and transitive, and any two distinct cities connected by a directed
path in either direction are comparable.

Give each city the length of a longest chain ending there as its score.
If $x$ precedes $y$, we can append $y$ to a longest chain ending at $x$,
so the score strictly increases. Thus cities with the same score form a
valid country.

Choose any longest chain of length $k$. Its scores are distinct integers
between $1$ and $k$, so every score occurs exactly once on it. Assign to
each city the unique capital on this chain with the same score. All capitals
are comparable by construction.
-/

open Finset Relation

namespace Bariz.Turkey.TST2026.P9

variable {City : Type*} {flight : City → City → Prop} {x y z : City}

/-- Break ties inside each region of mutually reachable cities using
a single numbering of the cities. -/
def Before (flight : City → City → Prop) (number : City → ℕ) (x y : City) : Prop :=
  ReflTransGen flight x y ∧ (ReflTransGen flight y x → number x < number y)

variable {number : City → ℕ}

lemma never_before (x : City) : ¬Before flight number x x :=
  fun h => lt_irrefl _ (h.2 .refl)

lemma transitive (a : Before flight number x y) (b : Before flight number y z) :
    Before flight number x z := by
  refine ⟨a.1.trans b.1, fun back => ?_⟩
  exact lt_trans (a.2 (b.1.trans back)) (b.2 (back.trans a.1))

lemma comparable (inj : Function.Injective number) (ne : x ≠ y)
    (path : ReflTransGen flight x y) : Before flight number x y ∨ Before flight number y x := by
  by_cases back : ReflTransGen flight y x
  · rcases lt_or_gt_of_ne (inj.ne ne) with lt | gt
    · exact .inl ⟨path, fun _ => lt⟩
    · exact .inr ⟨back, fun _ => gt⟩
  · exact .inl ⟨path, fun h => (back h).elim⟩

/-- A chain is a set of cities that can be put in the chosen reachability order. -/
def Chain (flight : City → City → Prop) (number : City → ℕ) (s : Finset City) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Before flight number x y ∨ Before flight number y x

def Ends (flight : City → City → Prop) (number : City → ℕ) (x : City) (s : Finset City) :=
  Chain flight number s ∧ x ∈ s ∧ ∀ y ∈ s, y ≠ x → Before flight number y x

variable {s : Finset City}

lemma append_city [DecidableEq City] (h : Ends flight number x s)
    (next : Before flight number x y) :
    Ends flight number y (insert y s) ∧ #(insert y s) = #s + 1 := by
  have all (z) (hz : z ∈ s) : Before flight number z y := by
    by_cases e : z = x
    · exact e.symm ▸ next
    · exact transitive (h.2.2 z hz e) next
  have fresh : y ∉ s := fun hy => never_before y (all y hy)
  refine ⟨⟨?_, mem_insert_self _ _, ?_⟩, card_insert_of_notMem fresh⟩
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | ha'
    · exact .inr (all b (mem_of_mem_insert_of_ne hb ne.symm))
    rcases mem_insert.mp hb with rfl | hb'
    · exact .inl (all a ha')
    exact h.1 a ha' b hb' ne
  · exact fun z hz ne => all z (mem_of_mem_insert_of_ne hz ne)

variable [Finite City]

/-- The score of a city is the maximum length of a chain ending there. -/
lemma scores (flight : City → City → Prop) (number : City → ℕ) :
    ∃ score : City → ℕ, (∀ x, ∃ s, Ends flight number x s ∧ #s = score x) ∧
      (∀ x y, Before flight number x y → score x < score y) := by
  classical
  let _ := Fintype.ofFinite City
  have best (x : City) : ∃ s, Ends flight number x s ∧
      ∀ t, Ends flight number x t → #t ≤ #s := by
    have single : Ends flight number x {x} := by
      simp [Ends, Chain]
    obtain ⟨s, mem, le⟩ := exists_max_image (univ.filter (Ends flight number x)) card
      ⟨{x}, mem_filter.mpr ⟨mem_univ _, single⟩⟩
    exact ⟨s, (mem_filter.mp mem).2, fun t ht => le t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩
  choose f ends longest using best
  refine ⟨fun x => #(f x), fun x => ⟨_, ends x, rfl⟩, ?_⟩
  intro x y h
  obtain ⟨hy, size⟩ := append_city (ends x) h
  exact size.symm.trans_le (longest y _ hy)

/-- Every score occurs exactly once on a longest chain. This works
also when the set of cities is empty. -/
lemma capitals {score : City → ℕ}
    (attained : ∀ x, ∃ s, Ends flight number x s ∧ #s = score x)
    (increasing : ∀ x y, Before flight number x y → score x < score y) :
    ∃ s, Chain flight number s ∧ Set.InjOn score ↑s ∧ ∀ x, score x ∈ s.image score := by
  classical
  let _ := Fintype.ofFinite City
  obtain ⟨s, mem, longest⟩ := exists_max_image (univ.filter (Chain flight number)) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Chain]⟩⟩
  have chain := (mem_filter.mp mem).2
  have inj : Set.InjOn score ↑s := by
    intro x hx y hy eq
    by_contra ne
    rcases chain x hx y hy ne with h | h
    · exact (increasing _ _ h).ne eq
    · exact (increasing _ _ h).ne eq.symm
  have bounds (x : City) : score x ∈ Icc 1 #s := by
    obtain ⟨t, h, e⟩ := attained x
    rw [← e]
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨x, h.2.1⟩,
      longest t (mem_filter.mpr ⟨mem_univ _, h.1⟩)⟩
  have full : s.image score = Icc 1 #s := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun x _ => bounds x)
    rw [card_image_of_injOn inj, Nat.card_Icc, Nat.add_sub_cancel]
  exact ⟨s, chain, inj, fun x => full.symm ▸ bounds x⟩

/-- Each city is assigned its country's capital. The first condition
puts each capital in its own country, the second separates reachable
cities, and the third makes every pair of capitals comparable. -/
public theorem solution (flight : City → City → Prop) :
    ∃ capital : City → City,
      (∀ x, capital (capital x) = capital x) ∧
      (∀ x y, x ≠ y → capital x = capital y → ¬ReflTransGen flight x y) ∧
      (∀ x y, ReflTransGen flight (capital x) (capital y) ∨
        ReflTransGen flight (capital y) (capital x)) := by
  classical
  let _ := Fintype.ofFinite City
  let number (x : City) := (Fintype.equivFin City x).val
  have inj : Function.Injective number := Fin.val_injective.comp (Fintype.equivFin City).injective
  obtain ⟨score, attained, inc⟩ := scores flight number
  obtain ⟨s, chain, unique, full⟩ := capitals attained inc
  choose capital mem same using fun x => mem_image.mp (full x)
  refine ⟨capital, fun x => unique (mem _) (mem _) (same (capital x)), ?_, ?_⟩
  · intro x y ne eq path
    have tied : score x = score y := by rw [← same x, ← same y, eq]
    rcases comparable inj ne path with h | h
    · exact (inc _ _ h).ne tied
    · exact (inc _ _ h).ne tied.symm
  · intro x y
    by_cases eq : capital x = capital y
    · rw [eq]
      exact .inl .refl
    exact (chain _ (mem x) _ (mem y) eq).imp And.left And.left

end Bariz.Turkey.TST2026.P9
