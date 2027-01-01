module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Bounds.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

/-!
# Turkey Mathematical Olympiad 2010, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h382467p2119594)

## Restatement

A country has a network of two-way roads. The capital has degree $2010$,
and all other cities have smaller degree. If two cities have the same
degree, that degree is even.

Find the largest $k$ such that in every such network one can remove $k$
roads incident to the capital while preserving all connections between cities.

## Solution

**Answer.** $503$.

Consider just the connected component of the capital. Temporarily remove
the capital and let $m$ be the number of remaining components. We need to
keep exactly one road from the capital to each component to preserve
connectivity with as few roads as possible.

Suppose $s$ of these components have just one road to the capital. In each
of them the sum of the original degrees is odd, since internal roads count
twice. These components therefore supply at least $s$ distinct odd degrees.
There are only $1005$ positive odd integers below $2010$. Thus
$$
2m-s\le2010,\qquad s\le1005,
$$
giving $m\le1507$. We can remove at least $2010-1507=503$ roads.

For equality take disjoint complete graphs of orders $3,5,\ldots,2009$
and join one vertex of each to the capital. Also take $503$ disjoint pairs
of adjacent cities and join both cities of each pair to the capital.
There are $1004+2\cdot503=2010$ roads at the capital and the only odd
degrees are $3,5,\ldots,2009$, each occurring once. All $1507$ components
require a road to the capital. $\square$

## Formalization

We specify a network by its connected components after removing the
capital and the set of direct neighbours of the capital in each component.
Components originally disconnected from the capital are immaterial.
-/

namespace Bariz.Turkey.MO2010.P1

open Finset SimpleGraph

public structure Region where
  n : ℕ
  graph : SimpleGraph (Fin n)
  adj : DecidableRel graph.Adj
  connected : graph.Connected
  ports : Finset (Fin n)
  linked : ports.Nonempty

attribute [local instance] Region.adj

@[expose] public def Region.deg (R : Region) (v : Fin R.n) : ℕ :=
  R.graph.degree v + if v ∈ R.ports then 1 else 0

variable {I : Type} [Fintype I]

public structure Network (R : I → Region) : Prop where
  roads : ∑ i, (R i).ports.card = 2010
  small : ∀ i v, (R i).deg v < 2010
  unique : ∀ i j x y, (R i).deg x % 2 = 1 → (R i).deg x = (R j).deg y → i = j ∧ x.val = y.val

@[expose] public def Removable (k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (R : I → Region), Network R →
    ∃ keep : (i : I) → Finset (Fin (R i).n),
      (∀ i, keep i ⊆ (R i).ports ∧ ∀ x, ∃ v ∈ keep i, (R i).graph.Reachable v x) ∧
      (∑ i, (keep i).card) + k ≤ 2010

private lemma odd (R : Region) (h : R.ports.card = 1) : ∃ v, R.deg v % 2 = 1 := by
  have sum : ∑ v, R.deg v = 2 * R.graph.edgeFinset.card + 1 := by
    unfold Region.deg
    rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, ← sum_filter]
    simp [h]
  by_contra! no
  have even : Even (∑ v, R.deg v) :=
    by
      refine ⟨∑ v, R.deg v / 2, ?_⟩
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by have := no v; omega
  rw [Nat.even_iff] at even
  omega

private lemma count {R : I → Region} (h : Network R) : Fintype.card I ≤ 1507 := by
  classical
  let S := univ.filter fun i => (R i).ports.card = 1
  have one (i) (hi : i ∈ S) := odd (R i) (mem_filter.mp hi).2
  choose v hv using (fun i : S => one i.val i.property)
  let f : S → Fin 1005 := fun i =>
    ⟨(R i.val).deg (v i) / 2, by have := h.small i.val (v i); omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have a := hv i
    have b := hv j
    have same : (R i.val).deg (v i) / 2 = (R j.val).deg (v j) / 2 := congrArg Fin.val eq
    exact Subtype.ext (h.unique i.val j.val (v i) (v j) a (by omega)).1
  have few := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_fin] at few
  have other : ∑ _i ∈ Sᶜ, 2 ≤ ∑ i ∈ Sᶜ, (R i).ports.card := by
    refine sum_le_sum fun i hi => ?_
    have ne : (R i).ports.card ≠ 1 := fun e => mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ i, e⟩)
    have := card_pos.mpr (R i).linked
    omega
  have t := sum_add_sum_compl S fun i => (R i).ports.card
  rw [h.roads, sum_congr (s₁ := S) rfl (fun i hi =>
    show (R i).ports.card = 1 from (mem_filter.mp hi).2)] at t
  simp only [sum_const, smul_eq_mul, mul_one, card_compl] at other t
  omega

private abbrev clique (i : Fin 1004) : Region :=
  ⟨2 * i.val + 3, completeGraph _, inferInstance, connected_top, {0}, singleton_nonempty _⟩

private abbrev pair : Region :=
  ⟨2, completeGraph _, inferInstance, connected_top, univ, univ_nonempty⟩

private abbrev Index := Fin 1004 ⊕ Fin 503
private abbrev exampleRegion : Index → Region := Sum.elim clique (fun _ => pair)

private lemma deg_clique (i : Fin 1004) (x : Fin (2 * i.val + 3)) :
    (clique i).deg x = 2 * i.val + 2 + if x.val = 0 then 1 else 0 := by
  change (completeGraph (Fin (2 * i.val + 3))).degree x +
    (if x ∈ ({0} : Finset (Fin (2 * i.val + 3))) then 1 else 0) = _
  rw [complete_graph_degree, Fintype.card_fin]
  simp only [mem_singleton, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

private lemma deg_pair (x : Fin 2) : pair.deg x = 2 := by
  change (completeGraph (Fin 2)).degree x + (if x ∈ (univ : Finset (Fin 2)) then 1 else 0) = _
  rw [complete_graph_degree, Fintype.card_fin, ite_eq_left (mem_univ _)]

private lemma sharp : Network exampleRegion := by
  constructor
  · rw [Fintype.sum_sum_type]
    simp [exampleRegion, clique, pair]
  · rintro (i | i) x
    · change (clique i).deg x < _
      erw [deg_clique i x]
      split <;> omega
    · exact (deg_pair x).trans_lt (by decide)
  · rintro (i | i) (j | j) x y
    · erw [deg_clique i x, deg_clique j y]
      simp only [Sum.inl.injEq, Fin.ext_iff]
      split_ifs <;> omega
    · erw [deg_clique i x, deg_pair y]
      split_ifs <;> omega
    all_goals erw [deg_pair x]; omega

public theorem solution : IsGreatest {k | Removable k} 503 := by
  constructor
  · intro I _ R h
    choose v hv using fun i => (R i).linked
    refine ⟨fun i => {v i}, fun i => ⟨singleton_subset_iff.mpr (hv i), fun x =>
      ⟨v i, mem_singleton_self _, (R i).connected.preconnected _ x⟩⟩, ?_⟩
    simpa using (show Fintype.card I + 503 ≤ 2010 by have := count h; omega)
  · intro k h
    obtain ⟨keep, links, size⟩ := h Index exampleRegion sharp
    have card : (∑ _i : Index, 1) ≤ ∑ i, (keep i).card := by
      refine sum_le_sum fun i _ => card_pos.mpr ?_
      obtain ⟨x, _⟩ := (exampleRegion i).linked
      obtain ⟨v, hv, _⟩ := (links i).2 x
      exact ⟨v, hv⟩
    have eq : (∑ _i : Index, 1) = 1507 := by simp [Index]
    omega

end Bariz.Turkey.MO2010.P1
