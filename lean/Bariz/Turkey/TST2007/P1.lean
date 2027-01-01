module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-!
# Turkey Team Selection Test 2007, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h143101p810847)

## Restatement

How many connected simple graphs are there on six labeled vertices?

## Solution

Let $c_n$ denote the number of connected graphs on $n$ labeled vertices. There are
$2^{\binom n2}$ graphs in all, since each pair of vertices may or may not be joined.

Fix a vertex $x$. If the component of $x$ has $j$ other vertices, we can choose them in
$\binom{n-1}j$ ways and draw a connected graph on these $j+1$ vertices in $c_{j+1}$ ways.
There are no edges from this component to the remaining vertices, among which we may
draw any graph we like. Thus
$$
2^{\binom n2}=\sum_{j=0}^{n-1}\binom{n-1}j c_{j+1}2^{\binom{n-1-j}2}.
$$
The last term is $c_n$. Starting with $c_1=1$, we get successively
$c_2=1$, $c_3=4$, $c_4=38$ and $c_5=728$. Hence
$$
c_6=32768-(1024+320+320+760+3640)=\boxed{26704}.
$$
$\square$

## Formalization

An edge is a two-element set. A set of vertices is closed if no edge crosses from it to
its complement. A graph is connected precisely when every closed set containing a fixed
vertex contains all the vertices.
-/

namespace Bariz.Turkey.TST2007.P1

open Finset

variable {V : Type}

/-- All simple graphs on the labeled vertex set $S$. -/
@[expose] public def graphs (S : Finset V) : Finset (Finset (Finset V)) :=
  (S.powersetCard 2).powerset

/-- No edge crosses the cut determined by $C$. -/
@[expose] public def Closed (E : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ e ∈ E, e ⊆ C ∨ Disjoint e C

open Classical in
/-- The connected graphs on $S$, testing cuts from a fixed vertex $x$ in $S$. -/
@[expose] public noncomputable def connected (S : Finset V) (x : V) :=
  (graphs S).filter fun E => ∀ C, x ∈ C → Closed E C → S ⊆ C

variable {S C T : Finset V} {x : V} {E F G : Finset (Finset V)}

private lemma mem_graphs : E ∈ graphs S ↔ ∀ e ∈ E, e ⊆ S ∧ e.card = 2 := by
  simp [graphs, subset_iff, mem_powersetCard]

private lemma mem_connected : E ∈ connected S x ↔
    E ∈ graphs S ∧ ∀ C, x ∈ C → Closed E C → S ⊆ C := by
  simp [connected]

private lemma card_graphs (S : Finset V) : (graphs S).card = 2 ^ S.card.choose 2 := by
  rw [graphs, card_powerset, card_powersetCard]

section

variable [DecidableEq V]

/-- The component of $x$ is the smallest closed set in $S$ containing it. -/
private lemma component (hx : x ∈ S) (he : E ∈ graphs S) :
    ∃ C ⊆ S, x ∈ C ∧ ∃ F ∈ connected C x, ∃ G ∈ graphs (S \ C), F ∪ G = E := by
  classical
  let C := S.filter fun i => ∀ U, x ∈ U → Closed E U → i ∈ U
  have hxC : x ∈ C := mem_filter.mpr ⟨hx, fun _ h _ => h⟩
  have hc : Closed E C := by
    intro e h
    by_cases hd : Disjoint e C
    · exact Or.inr hd
    obtain ⟨z, hz, hzC⟩ := not_disjoint_iff.mp hd
    left
    intro i hi
    refine mem_filter.mpr ⟨(mem_graphs.mp he e h).1 hi, fun U hxU hu => ?_⟩
    rcases hu e h with sub | dis
    · exact sub hi
    · exact (disjoint_left.mp dis hz ((mem_filter.mp hzC).2 U hxU hu)).elim
  let F := E.filter (· ⊆ C)
  let G := E.filter (· ⊆ S \ C)
  have hsub (D : Finset V) : E.filter (· ⊆ D) ∈ graphs D := by
    refine mem_graphs.mpr fun e h => ?_
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    exact ⟨h₂, (mem_graphs.mp he e h₁).2⟩
  refine ⟨C, filter_subset _ _, hxC, F, mem_connected.mpr ⟨hsub C, ?_⟩, G, hsub _, ?_⟩
  · intro U hxU hu
    have hi : Closed E (C ∩ U) := by
      intro e h
      rcases hc e h with sub | dis
      · rcases hu e (mem_filter.mpr ⟨h, sub⟩) with sub' | dis'
        · exact Or.inl (subset_inter sub sub')
        · exact Or.inr (dis'.mono_right inter_subset_right)
      · exact Or.inr (dis.mono_right inter_subset_left)
    intro i h
    exact (mem_inter.mp ((mem_filter.mp h).2 _ (mem_inter.mpr ⟨hxC, hxU⟩) hi)).2
  · ext e
    simp only [F, G, mem_union, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    rcases hc e h with sub | dis
    · exact Or.inl ⟨h, sub⟩
    · exact Or.inr ⟨h, fun i hi =>
        mem_sdiff.mpr ⟨(mem_graphs.mp he e h).1 hi, disjoint_left.mp dis hi⟩⟩

/-- Join a connected graph on $C$ and any graph on the remaining vertices. -/
private noncomputable def block (S C : Finset V) (x : V) :=
  (connected C x ×ˢ graphs (S \ C)).image fun p => p.1 ∪ p.2

private lemma block_minimal (h : E ∈ block S C x) :
    Closed E C ∧ ∀ U, x ∈ U → Closed E U → C ⊆ U := by
  obtain ⟨⟨F, G⟩, hm, rfl⟩ := mem_image.mp h
  obtain ⟨hf, hg⟩ := mem_product.mp hm
  obtain ⟨h₁, h₂⟩ := mem_connected.mp hf
  constructor
  · intro e he
    rcases mem_union.mp he with h | h
    · exact Or.inl (mem_graphs.mp h₁ e h).1
    · exact Or.inr (disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp ((mem_graphs.mp hg e h).1 hi)).2)
  · exact fun U hxU hu => h₂ U hxU (fun e h => hu e (mem_union_left _ h))

private lemma separate (hf : F ∈ graphs C) (hg : G ∈ graphs (S \ C)) : Disjoint F G := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨sub, card⟩ := mem_graphs.mp hf e he
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < e.card)
  exact (mem_sdiff.mp ((mem_graphs.mp hg e he').1 hi)).2 (sub hi)

private lemma block_size (S C : Finset V) (x : V) :
    (block S C x).card = (connected C x).card * (graphs (S \ C)).card := by
  unfold block
  rw [card_image_of_injOn, card_product]
  rintro ⟨F, G⟩ h ⟨F', G'⟩ h' hfg
  obtain ⟨hf, hg⟩ := mem_product.mp h
  obtain ⟨hf', hg'⟩ := mem_product.mp h'
  have d₁ : Disjoint F G' := separate (mem_connected.mp hf).1 hg'
  have d₂ : Disjoint F' G := separate (mem_connected.mp hf').1 hg
  change F ∪ G = F' ∪ G' at hfg
  apply Prod.ext <;> ext e <;> have hm := congrArg (e ∈ ·) hfg <;>
    simp only [mem_union, eq_iff_iff] at hm <;>
    have h₁ : e ∈ F → e ∉ G' := fun he => disjoint_left.mp d₁ he <;>
    have h₂ : e ∈ F' → e ∉ G := fun he => disjoint_left.mp d₂ he <;> grind

private lemma recurrence (hx : x ∈ S) :
    2 ^ S.card.choose 2 =
      ∑ T ∈ (S.erase x).powerset, (connected (insert x T) x).card *
        2 ^ (S \ insert x T).card.choose 2 := by
  let B (T : Finset V) := block S (insert x T) x
  have decomposition : graphs S = (S.erase x).powerset.biUnion B := by
    ext E
    rw [mem_biUnion]
    constructor
    · intro he
      obtain ⟨C, sub, hxC, F, hf, G, hg, rfl⟩ := component hx he
      refine ⟨C.erase x, mem_powerset.mpr (erase_subset_erase _ sub), ?_⟩
      unfold B
      rw [insert_erase hxC]
      exact mem_image.mpr ⟨(F, G), mem_product.mpr ⟨hf, hg⟩, rfl⟩
    · rintro ⟨T, ht, h⟩
      obtain ⟨⟨F, G⟩, hm, rfl⟩ := mem_image.mp h
      obtain ⟨hf, hg⟩ := mem_product.mp hm
      have sub := insert_subset hx ((mem_powerset.mp ht).trans (erase_subset _ _))
      apply mem_graphs.mpr
      intro e he
      rcases mem_union.mp he with f | g
      · obtain ⟨h₁, h₂⟩ := mem_graphs.mp (mem_connected.mp hf).1 e f
        exact ⟨h₁.trans sub, h₂⟩
      · obtain ⟨h₁, h₂⟩ := mem_graphs.mp hg e g
        exact ⟨h₁.trans sdiff_subset, h₂⟩
  have unique : (↑(S.erase x).powerset : Set (Finset V)).PairwiseDisjoint B := by
    intro T ht U hu hne
    refine disjoint_left.mpr fun E h₁ h₂ => hne ?_
    obtain ⟨ct, mt⟩ := block_minimal h₁
    obtain ⟨cu, mu⟩ := block_minimal h₂
    have eq := Subset.antisymm (mt _ (mem_insert_self _ _) cu) (mu _ (mem_insert_self _ _) ct)
    have nx : ∀ D ∈ (S.erase x).powerset, x ∉ D :=
      fun _ hd h => notMem_erase _ _ (mem_powerset.mp hd h)
    simpa only [erase_insert (nx _ ht), erase_insert (nx _ hu)] using
      congrArg (fun D => D.erase x) eq
  rw [← card_graphs, decomposition, card_biUnion unique]
  simp only [B, block_size, card_graphs]

end

private def tally : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 4
  | 4 => 38
  | 5 => 728
  | 6 => 26704
  | _ => 0

private lemma check_values : ∀ m : Fin 6,
    2 ^ (m.val + 1).choose 2 = ∑ j ∈ range (m.val + 1),
      m.val.choose j * (tally (j + 1) * 2 ^ (m.val - j).choose 2) := by
  decide +kernel

private lemma tally_sum (T : Finset V) (ht : T.card < 6) :
    2 ^ (T.card + 1).choose 2 = ∑ D ∈ T.powerset,
      tally (D.card + 1) * 2 ^ (T.card - D.card).choose 2 := by
  rw [sum_powerset]
  refine (check_values ⟨T.card, ht⟩).trans (sum_congr rfl ?_)
  intro j _
  change T.card.choose j * (tally (j + 1) * 2 ^ (T.card - j).choose 2) = _
  rw [← card_powersetCard]
  exact (sum_const_nat fun D h => by rw [(mem_powersetCard.mp h).2]).symm

private lemma count (hx : x ∈ S) (hs : S.card ≤ 6) :
    (connected S x).card = tally S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let T := S.erase x
    have ht : T.card + 1 = S.card := card_erase_add_one hx
    have h₁ := recurrence hx
    have h₂ := tally_sum T (by omega)
    have mem : T ∈ T.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ mem, insert_erase hx] at h₁
    rw [← sum_erase_add _ _ mem, ht] at h₂
    simp only [sdiff_self, bot_eq_empty, card_empty, Nat.sub_self, Nat.choose_zero_succ,
      pow_zero, mul_one] at h₁ h₂
    apply Nat.add_left_cancel
    refine Eq.trans ?_ h₂
    refine Eq.trans ?_ h₁.symm
    apply congrArg (· + (connected S x).card)
    symm
    apply sum_congr rfl
    intro D hd
    obtain ⟨hne, hm⟩ := mem_erase.mp hd
    have sub : D ⊆ T := mem_powerset.mp hm
    have nx : x ∉ D := fun h => notMem_erase _ _ (sub h)
    have sub' := insert_subset hx (sub.trans (erase_subset _ _))
    have proper : insert x D ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub', fun eq => hne ?_⟩
      exact (erase_insert nx).symm.trans (congrArg (fun U => U.erase x) eq)
    rw [ih _ proper (mem_insert_self _ _) ((card_lt_card proper).le.trans hs),
      card_sdiff_of_subset sub', card_insert_of_notMem nx, ← ht, Nat.add_sub_add_right]

public theorem solution : (connected (univ : Finset (Fin 6)) 0).card = 26704 := by
  rw [count (mem_univ _) (by simp)]
  simp [tally]

end Bariz.Turkey.TST2007.P1
