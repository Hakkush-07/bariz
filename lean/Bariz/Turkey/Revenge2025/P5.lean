module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Group.Nat.Even

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-!
# Turkey Olympic Revenge 2025, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3636124p35703913)

## Restatement

A graph on $2n$ vertices, where $n\ge2$, has maximum degree at most three.
An unordered partition of its vertices into two sets of size at least two
is called quiet if no cycle consists entirely of edges between the two sets.
If the number of quiet partitions is even, prove that the graph contains
a Hamiltonian cycle.

Proposed by Deniz Can Karacelebi

## Solution

Fix a vertex $p$. We describe a partition by the part $A$ not containing
$p$. For now allow parts of size zero or one as well. This adds $2n+1$
quiet partitions, since a cycle alternating between the two parts must
use at least two vertices of each. Thus the new number of quiet partitions
is odd.

Count pairs $(A,F)$, where $F$ is a set of edges crossing the partition
and every vertex has even degree in $F$. In particular, $F$ may be empty.

Fix $A$. Since the degrees in $F$ can only be zero or two, a nonempty
$F$ is a union of disjoint cycles. Thus a quiet partition contributes
exactly one pair. Otherwise fix a crossing cycle and toggle all its
edges in $F$. This preserves even degrees and pairs up all choices of
$F$. So the number of pairs is odd.

Now fix $F$. If it is disconnected on the full vertex set, take a
component not containing $p$, possibly an isolated vertex. Moving all
its vertices to the opposite part pairs up all choices of $A$, since
both ends of each edge in $F$ move together or stay put. Consequently
some $F$ must be connected on the full vertex set. All its degrees
are then two, so it is a Hamiltonian cycle. $\square$
-/

namespace Bariz.Turkey.Revenge2025.P5

open Finset
open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- An edge is an unordered pair of vertices. The hypothesis on the size of
each member ensures this is a simple graph. -/
public abbrev Graph (V : Type*) := Finset (Finset V)

@[expose] public def degree (F : Graph V) (v : V) :=
  (F.filter fun e => v ∈ e).card

@[expose] public def Crosses (F : Graph V) (A : Finset V) :=
  ∀ e ∈ F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → (x ∈ A ↔ y ∉ A)

/-- No edge of F joins S to its complement. -/
@[expose] public def Closed (F : Graph V) (S : Finset V) :=
  ∀ e ∈ F, ∀ x ∈ e, ∀ y ∈ e, x ∈ S ↔ y ∈ S

/-- A cycle is a nonempty edge set of degree two on its support, connected
there. In particular, no cut separates its edges into two nonempty groups. -/
@[expose] public def Cycle (F : Graph V) :=
  F.Nonempty ∧ (∀ x, degree F x = 0 ∨ degree F x = 2) ∧
  ∀ S, Closed F S → (∀ e ∈ F, e ⊆ S) ∨ (∀ e ∈ F, Disjoint e S)

@[expose] public def Quiet (G : Graph V) (A : Finset V) :=
  ¬ ∃ F ⊆ G, Cycle F ∧ Crosses F A

@[expose] public def Hamiltonian (G : Graph V) :=
  ∃ F ⊆ G, Cycle F ∧ ∀ x, degree F x = 2

variable {G F : Graph V} {A S : Finset V}

def AllEven (F : Graph V) := ∀ x, degree F x % 2 = 0

lemma small_degrees (h : ∀ x, degree G x ≤ 3) (sub : F ⊆ G) (ev : AllEven F)
    (x : V) : degree F x = 0 ∨ degree F x = 2 := by
  have le : degree F x ≤ degree G x := card_le_card (filter_subset_filter _ sub)
  have upper := h x
  have even := ev x
  omega

/-- Keeping just the edges inside a union of components preserves parity. -/
lemma restrict_even (ev : AllEven F) (closed : Closed F S) :
    AllEven (F.filter (· ⊆ S)) := by
  intro x
  by_cases hx : x ∈ S
  · have eq : (F.filter (· ⊆ S)).filter (x ∈ ·) = F.filter (x ∈ ·) := by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨he, xe⟩ =>
        ⟨⟨he, fun y hy => (closed e he x xe y hy).mp hx⟩, xe⟩⟩
    unfold degree
    rw [eq]
    exact ev x
  · have eq : (F.filter (· ⊆ S)).filter (x ∈ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨h, xe⟩ := mem_filter.mp he
      exact hx ((mem_filter.mp h).2 xe)
    simp [degree, eq]

lemma quiet_empty (h : ∀ x, degree G x ≤ 3) (quiet : Quiet G A)
    (sub : F ⊆ G) (ev : AllEven F) (cross : Crosses F A) : F = ∅ := by
  classical
  by_contra hn
  let choices := F.powerset.filter fun H => H.Nonempty ∧ AllEven H
  have mem : F ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _), nonempty_iff_ne_empty.mpr hn, ev⟩
  obtain ⟨H, hH, min⟩ := exists_min_image choices card ⟨_, mem⟩
  obtain ⟨incl, ne, even⟩ := mem_filter.mp hH
  have hf := mem_powerset.mp incl
  have hg := hf.trans sub
  apply quiet
  refine ⟨H, hg, ⟨ne, small_degrees h hg even, ?_⟩, fun e he => cross e (hf he)⟩
  intro S closed
  by_cases some : (H.filter (· ⊆ S)).Nonempty
  · have small := min _ (mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans hf),
      some, restrict_even even closed⟩)
    have same := eq_of_subset_of_card_le (filter_subset _ _) small
    exact Or.inl fun e he => (mem_filter.mp (same.symm ▸ he : e ∈ H.filter (· ⊆ S))).2
  · right
    intro e he
    exact disjoint_left.mpr fun x hx hs => some ⟨e, mem_filter.mpr ⟨he,
      fun y hy => (closed e he x hx y hy).mp hs⟩⟩

private lemma parity_xor {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : s.card % 2 = 0) (ht : t.card % 2 = 0) : (s ∆ t).card % 2 = 0 := by
  have disj : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [Finset.symmDiff_def, card_union_of_disjoint disj]
  have l := card_sdiff_add_card_inter s t
  have r := card_sdiff_add_card_inter t s
  rw [inter_comm] at r
  omega

lemma toggle_edges {C : Graph V} (ev : AllEven F) (cyc : Cycle C) : AllEven (F ∆ C) := by
  intro x
  have eq : (F ∆ C).filter (x ∈ ·) = F.filter (x ∈ ·) ∆ C.filter (x ∈ ·) := by
    ext e
    simp only [mem_filter, mem_symmDiff]
    grind
  unfold degree
  rw [eq]
  apply parity_xor (ev x)
  change degree C x % 2 = 0
  have := cyc.2.1 x
  omega

variable [Fintype V] {p : V}

/-- Represent each unordered cut by its side missing the fixed vertex. -/
@[expose] public def cuts (p : V) := (univ.erase p).powerset

open scoped Classical in
@[expose] public noncomputable def quietPartitions (G : Graph V) (p : V) :=
  (cuts p).filter fun A => Quiet G A ∧ 2 ≤ A.card ∧ 2 ≤ Aᶜ.card

lemma mem_cuts : A ∈ cuts p ↔ p ∉ A := by
  rw [cuts, mem_powerset]
  exact ⟨fun h ha => (mem_erase.mp (h ha)).1 rfl, fun h x hx =>
    mem_erase.mpr ⟨fun eq => h (eq ▸ hx), mem_univ _⟩⟩

lemma disconnected (size : 4 ≤ Fintype.card V) (h : ∀ x, degree G x ≤ 3)
    (no : ¬ Hamiltonian G) (sub : F ⊆ G) (ev : AllEven F) (p : V) :
    ∃ S : Finset V, S.Nonempty ∧ p ∉ S ∧ Closed F S := by
  by_contra! bad
  have trivial (S : Finset V) (hs : Closed F S) : S = ∅ ∨ S = univ := by
    by_cases hp : p ∈ S
    · right
      by_contra ne
      have nonempty : Sᶜ.Nonempty := by
        by_contra! empty
        apply ne
        simpa using empty
      apply bad Sᶜ nonempty (by simp [hp])
      intro e he x hx y hy
      simpa only [mem_compl] using not_congr (hs e he x hx y hy)
    · exact Or.inl (by_contra fun ne => bad S (nonempty_iff_ne_empty.mpr ne) hp hs)
  have spanning (x : V) : degree F x = 2 := by
    rcases small_degrees h sub ev x with hx | hx
    · have miss (e : Finset V) (he : e ∈ F) : x ∉ e :=
        fun xe => (card_pos.mpr ⟨e, mem_filter.mpr ⟨he, xe⟩⟩).ne' hx
      have closed : Closed F {x} := by
        intro e he y hy z hz
        have yx : y ≠ x := by rintro rfl; exact miss e he hy
        have zx : z ≠ x := by rintro rfl; exact miss e he hz
        simp [yx, zx]
      have same := trivial _ closed
      simp only [singleton_ne_empty, false_or] at same
      have := congrArg card same
      simp at this
      omega
    exact hx
  apply no
  have ne : F.Nonempty := by
    have pos : 0 < degree F p := by rw [spanning]; decide
    exact (card_pos.mp pos).mono (filter_subset _ _)
  refine ⟨F, sub, ⟨ne, small_degrees h sub ev, ?_⟩, spanning⟩
  intro S hs
  rcases trivial S hs with rfl | rfl
  · exact Or.inr fun _ _ => disjoint_empty_right _
  · exact Or.inl fun _ _ => subset_univ _

lemma pair_off {α : Type*} [DecidableEq α] {Y : Finset (Finset α)} {t : Finset α}
    (ne : t.Nonempty) (flip : ∀ x ∈ Y, x ∆ t ∈ Y) :
    ∑ _x ∈ Y, (1 : ZMod 2) = 0 := by
  refine sum_involution (fun x _ => x ∆ t) (fun _ _ => by decide) ?_ flip (by simp)
  intro x _ _ fixed
  obtain ⟨v, hv⟩ := ne
  have ht : v ∈ x ∆ t ↔ v ∈ x := by rw [fixed]
  simp [mem_symmDiff, hv] at ht

open scoped Classical in
omit [Fintype V] in
lemma count_edges (h : ∀ x, degree G x ≤ 3) (A : Finset V) :
    (∑ F ∈ G.powerset, if AllEven F ∧ Crosses F A then (1 : ZMod 2) else 0) =
      if Quiet G A then 1 else 0 := by
  by_cases q : Quiet G A
  · rw [ite_eq_left q, sum_eq_single ∅]
    · simp [AllEven, degree, Crosses]
    · intro F hf ne
      exact ite_eq_right fun ⟨ev, cross⟩ => ne (quiet_empty h q (mem_powerset.mp hf) ev cross)
    · simp
  rw [ite_eq_right q, ← sum_filter]
  obtain ⟨C, sub, cyc, cross⟩ := not_not.mp q
  apply pair_off cyc.1
  intro F hf
  obtain ⟨inc, ev, cr⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨mem_powerset.mpr (symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp inc) sub)), toggle_edges ev cyc, ?_⟩
  intro e he
  rcases mem_union.mp (symmDiff_subset_union he) with h | h
  · exact cr e h
  · exact cross e h

open scoped Classical in
lemma count_cuts (size : 4 ≤ Fintype.card V) (h : ∀ x, degree G x ≤ 3)
    (no : ¬ Hamiltonian G) (sub : F ⊆ G) (p : V) :
    (∑ A ∈ cuts p, if AllEven F ∧ Crosses F A then (1 : ZMod 2) else 0) = 0 := by
  by_cases ev : AllEven F
  · obtain ⟨S, ne, hp, hs⟩ := disconnected size h no sub ev p
    rw [← sum_filter]
    apply pair_off ne
    intro A ha
    obtain ⟨cut, _, cross⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_cuts.mpr ?_, ev, ?_⟩
    · simp [mem_symmDiff, hp, mem_cuts.mp cut]
    · intro e he x hx y hy ne
      have diff := cross e he x hx y hy ne
      have same := hs e he x hx y hy
      simp only [mem_symmDiff]
      grind
  simp [ev]

open scoped Classical in
lemma all_partition_count (size : 4 ≤ Fintype.card V) (h : ∀ x, degree G x ≤ 3)
    (no : ¬ Hamiltonian G) (p : V) :
    (((cuts p).filter (Quiet G)).card : ZMod 2) = 0 := by
  rw [← sum_boole]
  simp_rw [← count_edges h]
  rw [sum_comm]
  exact sum_eq_zero fun F hf => count_cuts size h no (mem_powerset.mp hf) p

omit [Fintype V] in
lemma room (graph : ∀ e ∈ G, e.card = 2) (sub : F ⊆ G) (cyc : Cycle F)
    (cross : Crosses F A) : 2 ≤ A.card := by
  obtain ⟨x, hx, used⟩ : ∃ x, x ∉ A ∧ 0 < degree F x := by
    obtain ⟨e, he⟩ := cyc.1
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (graph e (sub he))
    by_cases hx : x ∈ A
    · have hy := (cross _ he x (by simp) y (by simp) xy).mp hx
      exact ⟨y, hy, card_pos.mpr ⟨_, mem_filter.mpr ⟨he, by simp⟩⟩⟩
    exact ⟨x, hx, card_pos.mpr ⟨_, mem_filter.mpr ⟨he, by simp⟩⟩⟩
  have two : degree F x = 2 := (cyc.2.1 x).resolve_left used.ne'
  let D := F.filter (x ∈ ·)
  have opposite (e : Finset V) (he : e ∈ D) : ∃ y ∈ A, e = {x, y} := by
    obtain ⟨hf, xe⟩ := mem_filter.mp he
    obtain ⟨u, v, ne, rfl⟩ := card_eq_two.mp (graph e (sub hf))
    rcases mem_insert.mp xe with rfl | r
    · exact ⟨v, (cross _ hf v (by simp) x (by simp) ne.symm).mpr hx, rfl⟩
    obtain rfl := mem_singleton.mp r
    exact ⟨u, (cross _ hf u (by simp) x (by simp) ne).mpr hx, pair_comm _ _⟩
  obtain ⟨a, b, ab, eq⟩ := card_eq_two.mp (show D.card = 2 from two)
  obtain ⟨y, hy, ya⟩ := opposite a (by rw [eq]; simp)
  obtain ⟨z, hz, zb⟩ := opposite b (by rw [eq]; simp)
  exact one_lt_card.mpr ⟨y, hy, z, hz, fun e => ab (by rw [ya, zb, e])⟩

lemma small_quiet (graph : ∀ e ∈ G, e.card = 2) (small : A.card < 2 ∨ Aᶜ.card < 2) :
    Quiet G A := by
  rintro ⟨F, sub, cyc, cross⟩
  have left := room graph sub cyc cross
  have right : 2 ≤ Aᶜ.card := by
    apply room graph sub cyc
    intro e he x hx y hy ne
    simpa only [mem_compl] using not_congr (cross e he x hx y hy ne)
  omega

def extra (p : V) :=
  insert (∅ : Finset V) (insert (univ.erase p) ((univ.erase p).image fun x => ({x} : Finset V)))

lemma mem_extra : A ∈ extra p ↔ A ∈ cuts p ∧ (A.card < 2 ∨ Aᶜ.card < 2) := by
  simp only [extra, mem_insert, mem_image]
  constructor
  · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
    · simp [mem_cuts]
    · have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p⟩
      refine ⟨mem_cuts.mpr (notMem_erase _ _), Or.inr ?_⟩
      rw [card_compl, card_erase_of_mem (mem_univ _), card_univ]
      omega
    · have := (mem_erase.mp hx).1
      simp [mem_cuts, this.symm]
  · rintro ⟨cut, small | small⟩
    · by_cases emp : A = ∅
      · exact Or.inl emp
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
      obtain ⟨x, rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
      have px := mem_cuts.mp cut
      simp only [mem_singleton] at px
      exact Or.inr (.inr ⟨x, mem_erase.mpr ⟨Ne.symm px, mem_univ _⟩, rfl⟩)
    · right
      left
      apply eq_of_subset_of_card_le (mem_powerset.mp cut)
      rw [card_compl] at small
      rw [card_erase_of_mem (mem_univ _), card_univ]
      omega

lemma extra_count (size : 4 ≤ Fintype.card V) (p : V) :
    (extra p).card = Fintype.card V + 1 := by
  let R := univ.erase p
  have sz : R.card = Fintype.card V - 1 := by simp [R]
  have empty : ∅ ∉ insert R (R.image fun x => ({x} : Finset V)) := by
    have ne : R ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    simp [ne.symm]
  have large : R ∉ R.image (fun x => ({x} : Finset V)) := by
    rintro h
    obtain ⟨x, _, same⟩ := mem_image.mp h
    have := congrArg card same
    rw [card_singleton] at this
    omega
  unfold extra
  rw [card_insert_of_notMem empty, card_insert_of_notMem large, card_image_of_injective]
  · omega
  · intro x y eq
    simpa using eq

open scoped Classical in
lemma add_extras (graph : ∀ e ∈ G, e.card = 2) (p : V) :
    ((cuts p).filter (Quiet G)).card = (quietPartitions G p).card + (extra p).card := by
  have disj : Disjoint (quietPartitions G p) (extra p) := by
    apply disjoint_left.mpr
    intro A ha he
    obtain ⟨_, _, l, r⟩ := mem_filter.mp ha
    have := (mem_extra.mp he).2
    omega
  rw [← card_union_of_disjoint disj]
  apply congrArg card
  ext A
  simp only [mem_filter, mem_union, quietPartitions, mem_extra]
  have := small_quiet (A := A) graph
  grind

public theorem solution {n : ℕ} (hn : 2 ≤ n) (size : Fintype.card V = 2 * n)
    (graph : ∀ e ∈ G, e.card = 2) (h : ∀ x, degree G x ≤ 3) (p : V)
    (even : Even (quietPartitions G p).card) : Hamiltonian G := by
  by_contra no
  have large : 4 ≤ Fintype.card V := by omega
  have count := all_partition_count large h no p
  rw [ZMod.natCast_eq_zero_iff, add_extras graph p, extra_count large p] at count
  rw [Nat.even_iff] at even
  omega

end Bariz.Turkey.Revenge2025.P5
