module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find

/-!
# Turkey Mathematical Olympiad 2004, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h378495p2091058)

## Restatement

There are two-way flights between some pairs of $80$ cities. Each
city is connected directly to at least $7$ others, and one can travel
between any two cities. Find the smallest $k$ such that, in every such
network, one can travel between any two cities in at most $k$ flights.

## Solution

**Answer.** $27$.

Fix a city $A$. Put each city in the layer numbered by its distance
from $A$, measured in flights. A flight changes the layer by at most
one. If some city is at distance at least $28$, all layers from $0$
to $28$ are occupied.

Choose one city in each of the ten layers
$$
0,3,6,9,12,15,18,21,24,28.
$$
Each chosen city together with its direct neighbors gives at least
eight cities. These ten sets are disjoint, yet none contains a city
from layer $26$. This would give at least $81$ cities.

For equality arrange the cities in $28$ successive groups of sizes
$$
3,5,\ \underbrace{2,3,3,\ldots,2,3,3}_{\text{eight triples}},\ 5,3.
$$
Connect all pairs within a group and all pairs in consecutive groups.
Every group together with its neighbors contains at least eight cities,
and a journey from the first group to the last needs $27$ flights.
$\square$
-/

namespace Bariz.Turkey.MO2004.P2

open Finset

public abbrev City := Fin 80
public abbrev Network := City → Finset City

/-- N x contains x as well as its direct neighbors, so a step can be a wait. -/
@[expose] public def Trip (N : Network) (x : City) : ℕ → City → Prop
  | 0, y => x = y
  | n + 1, y => ∃ z, Trip N x n z ∧ y ∈ N z

public structure Valid (N : Network) : Prop where
  wait : ∀ x, x ∈ N x
  symmetry : ∀ x y, y ∈ N x → x ∈ N y
  degree : ∀ x, 8 ≤ #(N x)
  connected : ∀ x y, ∃ n, Trip N x n y

@[expose] public def Guaranteed (k : ℕ) :=
  ∀ N, Valid N → ∀ x y, ∃ n ≤ k, Trip N x n y

private def center (i : Fin 10) : ℕ := if i.val < 9 then 3 * i.val else 28

private lemma upper : Guaranteed 27 := by
  classical
  intro N h x y
  let d := fun v => Nat.find (h.connected x v)
  have path (v) : Trip N x (d v) v := Nat.find_spec (h.connected x v)
  have short (v n) (p : Trip N x n v) : d v ≤ n := Nat.find_min' (h.connected x v) p
  have edge (u v) (e : v ∈ N u) : d v ≤ d u + 1 :=
    short v _ (by rw [Trip]; exact ⟨u, path u, e⟩)
  refine ⟨d y, ?_, path y⟩
  by_contra! far
  have filled (i : ℕ) (hi : i ≤ 28) : ∃ u, d u = i := by
    have walk (n v) (p : Trip N x n v) (le : i ≤ d v) : ∃ u, d u = i := by
      induction n generalizing v with
      | zero => exact ⟨v, by have := short v _ p; omega⟩
      | succ n ih =>
        by_cases e : d v = i
        · exact ⟨v, e⟩
        rw [Trip] at p
        obtain ⟨z, route, adj⟩ := p
        exact ih z route (by have := edge z v adj; omega)
    exact walk _ y (path y) (by omega)
  have choose (i : Fin 10) : ∃ u, d u = center i := by
    apply filled
    unfold center
    split <;> omega
  choose u layer using choose
  let boxes := fun i => N (u i)
  have near (i) (v) (mem : v ∈ boxes i) :
      d v ≤ center i + 1 ∧ center i ≤ d v + 1 := by
    rw [← layer i]
    exact ⟨edge _ _ mem, edge _ _ (h.symmetry _ _ mem)⟩
  have dis : (↑(univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint boxes := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro v vi vj
    have a := near i v vi
    have b := near j v vj
    unfold center at a b
    split_ifs at a b <;> omega
  obtain ⟨v, gap⟩ := filled 26 (by decide)
  have absent : v ∉ univ.biUnion boxes := by
    intro mem
    obtain ⟨i, _, vi⟩ := mem_biUnion.mp mem
    have a := near i v vi
    unfold center at a
    split at a <;> omega
  have lt := card_lt_univ_of_notMem absent
  rw [card_biUnion dis, Fintype.card_fin] at lt
  have low := sum_le_sum (s := univ) (f := fun _ => 8) (g := fun i => #(boxes i))
    (fun i _ => h.degree (u i))
  simp only [sum_const, card_univ, Fintype.card_fin, show (10 : ℕ) • (8 : ℕ) = 80 by decide] at low
  omega

/-- Layers of sizes 3, 5, eight copies of (2, 3, 3), then 5, 3. -/
private def level (i : City) :=
  if i.val < 3 then 0 else if i.val < 8 then 1 else if i.val < 72 then
    (3 * i.val - 6) / 8
  else if i.val < 77 then 26 else 27

private lemma level_le (i : City) : level i ≤ 27 := by
  unfold level
  split_ifs <;> omega

private lemma occupied (j : ℕ) (hj : j ≤ 27) : ∃ v, level v = j := by
  by_cases h : j ≤ 1
  · exact ⟨⟨3 * j, by omega⟩, by unfold level; dsimp; split_ifs <;> omega⟩
  by_cases g : j ≤ 25
  · exact ⟨⟨8 + (j - 2) * 8 / 3, by omega⟩, by unfold level; dsimp; split_ifs <;> omega⟩
  exact ⟨⟨72 + 5 * (j - 26), by omega⟩, by unfold level; dsimp; split_ifs <;> omega⟩

private def chain (i : City) : Finset City :=
  univ.filter fun j => level i ≤ level j + 1 ∧ level j ≤ level i + 1

private lemma link {i j : City} :
    j ∈ chain i ↔ level i ≤ level j + 1 ∧ level j ≤ level i + 1 := by
  rw [chain, mem_filter, and_iff_right (mem_univ j)]

/-- Eight consecutive indices lying in the given layer and its neighbors. -/
private lemma window (j : ℕ) (hj : j ≤ 27) :
    ∃ k ≤ 72, ∀ i : City, k ≤ i.val → i.val < k + 8 →
      j ≤ level i + 1 ∧ level i ≤ j + 1 := by
  by_cases h : j ≤ 1
  · refine ⟨0, by decide, ?_⟩
    intro i lo hi
    unfold level
    split_ifs <;> omega
  by_cases e : j = 2
  · refine ⟨3, by decide, ?_⟩
    intro i lo hi
    unfold level
    split_ifs <;> omega
  by_cases g : j ≤ 25
  · refine ⟨8 + (j - 3) * 8 / 3, by omega, ?_⟩
    intro i lo hi
    unfold level
    split_ifs <;> omega
  refine ⟨72, by decide, ?_⟩
  intro i lo hi
  unfold level
  split_ifs <;> omega

private lemma travel (x : City) (n : ℕ) (y : City)
    (lo : level x ≤ level y + n) (hi : level y ≤ level x + n) : Trip chain x (n + 1) y := by
  induction n generalizing y with
  | zero => exact ⟨x, rfl, link.mpr (by omega)⟩
  | succ n ih =>
    by_cases e : level x = level y
    · exact ⟨y, ih y (by omega) (by omega), link.mpr (by omega)⟩
    rcases lt_or_gt_of_ne e with h | h
    · obtain ⟨z, hz⟩ := occupied (level y - 1) (by have := level_le y; omega)
      exact ⟨z, ih z (by omega) (by omega), link.mpr (by omega)⟩
    · obtain ⟨z, hz⟩ := occupied (level y + 1) (by have := level_le x; omega)
      exact ⟨z, ih z (by omega) (by omega), link.mpr (by omega)⟩

private lemma valid_chain : Valid chain := by
  refine ⟨fun _ => link.mpr (by omega), fun _ _ h => link.mpr (link.mp h).symm, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk, near⟩ := window (level x) (level_le x)
    rw [← Fintype.card_fin 8, ← card_univ]
    apply card_le_card_of_injOn (fun i : Fin 8 => (⟨k + i.val, by omega⟩ : City))
    · intro i _
      exact link.mpr (near _ (by dsimp; omega) (by dsimp; omega))
    · intro i _ j _ h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  · intro x y
    have := level_le x
    have := level_le y
    exact ⟨28, travel x 27 y (by omega) (by omega)⟩

private lemma reach (n) (y) (p : Trip chain 0 n y) : level y ≤ n := by
  induction n generalizing y with
  | zero =>
    rw [Trip] at p
    subst y
    decide
  | succ n ih =>
    rw [Trip] at p
    obtain ⟨z, route, adj⟩ := p
    exact (link.mp adj).2.trans (Nat.succ_le_succ (ih z route))

public theorem solution : IsLeast {k | Guaranteed k} 27 := by
  refine ⟨upper, ?_⟩
  intro k good
  obtain ⟨n, hn, route⟩ := good chain valid_chain 0 79
  exact (show level 79 = 27 by decide) ▸ (reach n 79 route).trans hn


end Bariz.Turkey.MO2004.P2
