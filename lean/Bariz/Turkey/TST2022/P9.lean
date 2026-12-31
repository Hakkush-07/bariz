module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2022, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800680p24671088)

## Restatement

What is the largest $k$ such that in every forest on $2022$ vertices we
can choose $k$ vertices, each having at most two chosen neighbours?

## Solution

**Answer.** $1517$. More generally, the answer for $n$ vertices is
$n-\lfloor n/4\rfloor$. Indeed, take $\lfloor n/4\rfloor$ disjoint stars
with three leaves each and leave the remaining vertices isolated. We
must omit at least one vertex of each star.

For the other direction give each vertex $v$ a weight $w(v)$ equal to
$1,2$ or $3$. If the total weight is $W$, we claim we can omit at most
$W/4$ vertices so that each remaining vertex $v$ has at most $3-w(v)$
remaining neighbours. Taking all weights equal to $1$ gives the result.

We induct on the number of vertices. We can put aside any isolated vertex
and keep it at the end. Otherwise take a leaf $x$ and its neighbour $y$.

If $w(x)+w(y)\ge4$, keep $x$, omit $y$ and apply induction to the forest
without $x,y$. We can afford to omit $y$, since the total weight has
decreased by at least $4$.

If $w(x)+w(y)\le3$, remove $x$ temporarily and add its weight to $y$.
The total weight stays the same. After applying induction, put $x$ back.
It has at most one neighbour and $w(x)\le2$. If we kept $y$, its weight
now drops by $w(x)\ge1$, making room for this extra neighbour. $\square$
-/

namespace Bariz.Turkey.TST2022.P9

open Finset SimpleGraph

@[expose] public def Good {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop := ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ 2

@[expose] public def Guaranteed (n k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → G.IsAcyclic → ∃ S : Finset V, S.card = k ∧ Good G S

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In every nonempty induced forest some vertex has at most one neighbour. -/
private lemma leaf (forest : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 1 := by
  classical
  let H := G.induce (↑S : Set V)
  have ac : H.IsAcyclic := forest.induce _
  have ne : Nonempty ↥S := hs.to_subtype
  have edges : H.edgeFinset.card + 1 ≤ Fintype.card (↑(↑S : Set V)) := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Nat.card_eq_fintype_card]
    exact ac.ncard_edgeSet_add_one_le_card
  have low : ∃ x, H.degree x ≤ 1 := by
    by_contra! high
    have big := sum_le_sum (s := univ) (fun x _ => show 2 ≤ H.degree x from high x)
    rw [H.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at big
    omega
  obtain ⟨x, hx⟩ := low
  rw [← H.card_neighborFinset_eq_degree] at hx
  refine ⟨x.val, x.property, card_le_one.mpr ?_⟩
  intro y hy z hz
  obtain ⟨ys, ay⟩ := mem_filter.mp hy
  obtain ⟨zs, az⟩ := mem_filter.mp hz
  exact congrArg Subtype.val (card_le_one.mp hx ⟨y, ys⟩ ((H.mem_neighborFinset _ _).mpr ay)
    ⟨z, zs⟩ ((H.mem_neighborFinset _ _).mpr az))

private def Fits (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) (T : Finset V) :=
  ∀ y ∈ T, w y + (T.filter (G.Adj y)).card ≤ 3

variable [DecidableEq V]

private lemma restore {x : V} {T : Finset V} {w w' : V → ℕ}
    (fit : Fits G w' T) (own : w x + (T.filter (G.Adj x)).card ≤ 3)
    (budget : ∀ y ∈ T, w y + (if G.Adj y x then 1 else 0) ≤ w' y) :
    Fits G w (insert x T) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · rwa [filter_insert, ite_eq_right (G.loopless.irrefl _)]
  · have a := fit y h
    have b := budget y h
    rw [filter_insert]
    split <;> rename_i e
    · rw [ite_eq_left e] at b
      have := card_insert_le x (T.filter (G.Adj y))
      omega
    · rw [ite_eq_right e] at b
      omega

private lemma restore_alone {x : V} {T : Finset V} {w : V → ℕ}
    (fit : Fits G w T) (own : w x ≤ 3) (alone : ∀ y ∈ T, ¬ G.Adj x y) :
    Fits G w (insert x T) := by
  refine restore fit ?_ ?_
  · rwa [filter_eq_empty_iff.mpr alone, card_empty, Nat.add_zero]
  · intro y hy
    rw [ite_eq_right (fun e => alone y hy e.symm), Nat.add_zero]

omit [DecidableEq V] in
private lemma weighted (forest : G.IsAcyclic) (S : Finset V)
    (w : V → ℕ) (weights : ∀ x ∈ S, 1 ≤ w x ∧ w x ≤ 3) :
    ∃ T ⊆ S, Fits G w T ∧ 4 * S.card ≤ 4 * T.card + ∑ x ∈ S, w x := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, Subset.rfl, by simp [Fits], by simp⟩
    obtain ⟨x, hx, few⟩ := leaf forest S ne
    have smaller := erase_ssubset hx
    have wx := weights x hx
    have cx := card_erase_of_mem hx
    have sx := sum_erase_add S w hx
    by_cases isolated : ∀ y ∈ S, ¬ G.Adj x y
    · obtain ⟨T, sub, fit, cost⟩ := ih _ smaller w (fun v hv => weights v (mem_erase.mp hv).2)
      have inc : T ⊆ S := sub.trans (erase_subset _ _)
      refine ⟨insert x T, insert_subset hx inc,
        restore_alone fit wx.2 (fun z hz => isolated z (inc hz)), ?_⟩
      rw [card_insert_of_notMem (fun h => notMem_erase x S (sub h))]
      omega
    push Not at isolated
    obtain ⟨y, hy, adj⟩ := isolated
    have ymem := mem_erase.mpr ⟨adj.ne.symm, hy⟩
    have only (z : V) (hz : z ∈ S) (a : G.Adj x z) : z = y :=
      card_le_one.mp few z (mem_filter.mpr ⟨hz, a⟩) y (mem_filter.mpr ⟨hy, adj⟩)
    have wy := weights y hy
    rcases le_or_gt 4 (w x + w y) with heavy | light
    · have lt := (erase_ssubset ymem).trans smaller
      obtain ⟨T, sub, fit, cost⟩ := ih _ lt w (fun z hz => weights z (lt.1 hz))
      have inc : T ⊆ S := sub.trans lt.1
      have alone (z : V) (hz : z ∈ T) (a : G.Adj x z) : False :=
        (mem_erase.mp (sub hz)).1 (only z (inc hz) a)
      refine ⟨insert x T, insert_subset hx inc, restore_alone fit wx.2 alone, ?_⟩
      rw [card_insert_of_notMem (fun h => notMem_erase x S (mem_erase.mp (sub h)).2)]
      have cy := card_erase_of_mem ymem
      have sy := sum_erase_add _ w ymem
      omega
    · let w' (z : V) := if z = y then w z + w x else w z
      have valid (z : V) (hz : z ∈ S.erase x) : 1 ≤ w' z ∧ w' z ≤ 3 := by
        by_cases e : z = y
        · subst z
          simp only [w', ite_eq_left rfl]
          omega
        · simp only [w', ite_eq_right e]
          exact weights _ (mem_erase.mp hz).2
      obtain ⟨T, sub, fit, cost⟩ := ih _ smaller w' valid
      have inc : T ⊆ S := sub.trans smaller.1
      refine ⟨insert x T, insert_subset hx inc, restore fit ?_ ?_, ?_⟩
      · have := (card_le_card (filter_subset_filter (G.Adj x) inc)).trans few
        omega
      · intro z hz
        by_cases a : G.Adj z x
        · simp only [ite_eq_left a, w', ite_eq_left (only z (inc hz) a.symm)]
          omega
        · simp only [ite_eq_right a, w']
          split <;> omega
      · have e : ∑ z ∈ (S.erase x).erase y, w' z = ∑ z ∈ (S.erase x).erase y, w z :=
          sum_congr rfl fun _ hz => ite_eq_right (mem_erase.mp hz).1
        have sy := sum_erase_add _ w ymem
        have sy' := sum_erase_add _ w' ymem
        rw [e, show w' y = w y + w x from ite_eq_left rfl] at sy'
        rw [card_insert_of_notMem (fun h => notMem_erase x S (sub h))]
        omega

/-- Each group of four has center 0, and the remaining vertices are isolated. -/
private abbrev StarVertices (n : ℕ) := (Fin (n / 4) × Fin 4) ⊕ Fin (n % 4)

private def spokes (n : ℕ) : StarVertices n → StarVertices n → Prop
  | .inl (i, j), .inl (k, _) => i = k ∧ j = 0
  | _, _ => False

private def stars (n : ℕ) : SimpleGraph (StarVertices n) := .fromRel (spokes n)

private def node {n : ℕ} (i : Fin (n / 4)) (j : Fin 4) : StarVertices n := .inl (i, j)

private lemma star_link {n : ℕ} (i : Fin (n / 4)) (j : Fin 4) (h : j ≠ 0) :
    (stars n).IsBridge s(node i 0, node i j) := by
  apply not_reachable_of_neighborSet_right_eq_empty (by simp [node, Ne.symm h])
  ext x
  rw [mem_neighborSet, deleteEdges_adj, Set.mem_empty_iff_false, iff_false]
  rintro ⟨e, rem⟩
  have eq : x = node i 0 := by
    rcases x with ⟨k, l⟩ | k
    · simp [stars, fromRel, node, spokes, h] at e
      simp [node, e.2.1, e.2.2]
    · simp [stars, fromRel, node, spokes] at e
  exact rem (by rw [eq, Sym2.eq_swap]; exact Set.mem_singleton _)

private lemma stars_acyclic (n : ℕ) : (stars n).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro (⟨i, j⟩ | i) (⟨k, l⟩ | k) h <;>
    simp only [stars, fromRel, spokes, or_self, and_false] at h
  obtain ⟨ne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact star_link _ _ (by simpa [ne_comm] using ne)
  · rw [Sym2.eq_swap]
    exact star_link _ _ (by simpa using ne)

private lemma missing {n : ℕ} [DecidableRel (stars n).Adj] {S : Finset (StarVertices n)}
    (good : Good (stars n) S) (i : Fin (n / 4)) : ∃ j : Fin 4, node i j ∉ S := by
  by_contra! all
  have sub : (univ.erase (0 : Fin 4)).image (node i) ⊆
      S.filter ((stars n).Adj (node i 0)) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have ne := (mem_erase.mp hj).1
    exact mem_filter.mpr ⟨all j, by simp [stars, fromRel, spokes, node, Ne.symm ne]⟩
  have le := (card_le_card sub).trans (good _ (all 0))
  have inj : Function.Injective (node i) := by intro j k e; simpa [node] using e
  rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin] at le
  omega

lemma sharp (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsAcyclic ∧ ∀ S, Good G S → S.card ≤ n - n / 4 := by
  classical
  have size : Fintype.card (StarVertices n) = n := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨StarVertices n, inferInstance, stars n, inferInstance, size, stars_acyclic n, ?_⟩
  intro S good
  choose f hf using missing good
  let F (i : Fin (n / 4)) : ↥(Sᶜ) := ⟨node i (f i), mem_compl.mpr (hf i)⟩
  have inj : Function.Injective F := by
    intro i k e
    exact (Prod.mk.inj (Sum.inl.inj (congrArg Subtype.val e))).1
  have le := Fintype.card_le_of_injective F inj
  rw [Fintype.card_fin, Fintype.card_coe, card_compl, size] at le
  have bound := card_le_univ S
  rw [size] at bound
  omega

public theorem maximum (n : ℕ) :
    IsGreatest {k | Guaranteed n k} (n - n / 4) := by
  constructor
  · intro V inst G dec size ac
    obtain ⟨T, _, fit, cost⟩ := weighted ac univ (fun _ => 1) (fun _ _ => by decide)
    simp only [sum_const, card_univ, size, smul_eq_mul, mul_one] at cost
    obtain ⟨S, sub, card⟩ := le_card_iff_exists_subset_card.mp
      (show n - n / 4 ≤ T.card by omega)
    refine ⟨S, card, ?_⟩
    intro x hx
    have le := card_le_card (filter_subset_filter (G.Adj x) sub)
    have h : 1 + (T.filter (G.Adj x)).card ≤ 3 := fit _ (sub hx)
    omega
  · intro k hk
    obtain ⟨V, inst, G, dec, size, ac, bound⟩ := sharp n
    obtain ⟨S, eq, good⟩ := hk V G size ac
    exact eq ▸ bound S good

public theorem solution : IsGreatest {k | Guaranteed 2022 k} 1517 :=
  maximum 2022

end Bariz.Turkey.TST2022.P9
