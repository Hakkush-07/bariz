module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card

/-!
# Turkey Mathematical Olympiad 2002, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h316753p1704132)

## Restatement

Graph Airlines operates two-way routes in a country. Each city has direct
flights to at least three other cities, and one can travel between any two
cities. Prove that some routes can be discontinued so that the network
remains connected and at least $2/9$ of the cities have only one direct
connection.

## Solution

In fact we can get at least a quarter of the cities.

Start with one city in a connected set $I$. Call the cities in $I$ and
their neighbours **covered**. Let $s$ be their number. The covered cities
outside $I$ will be our leaves. Write $l$ for their number, and $d$ for
the number of leaves with no uncovered neighbour. We will maintain
$$
3l+d\ge s.
$$
This holds initially since $l\ge3$ and $s=l+1$.

As long as some city is uncovered, a leaf has an uncovered neighbour.
Move a leaf with $k$ uncovered neighbours into $I$. This increases $s$
by $k$ and $l$ by $k-1$. For $k\ge2$ this works immediately, since $d$
cannot decrease.

Suppose every leaf has at most one uncovered neighbour. Choose a leaf
with such a neighbour $w$. If another leaf also has $w$ as a neighbour,
our move increases $d$ by at least one, which suffices. Otherwise $w$
has at least two uncovered neighbours. Move the leaf and then $w$ into
$I$. Together the two moves cover $m\ge3$ new cities and add $m-2$ leaves,
so $3(m-2)\ge m$, as required.

Finally keep all routes inside $I$ and just one route to $I$ from each
leaf. This keeps the network connected, and $4l\ge 3l+d\ge s$ gives the
claim. $\square$
-/

namespace Bariz.Turkey.MO2002.P3

open Finset

variable {n : ℕ}

public abbrev Network (n : ℕ) := Fin n → Finset (Fin n)

public def TwoWay (N : Network n) : Prop := ∀ i j, j ∈ N i ↔ i ∈ N j

/-- Any property passed along routes must be constant throughout the set. -/
public def Connected (N : Network n) (S : Finset (Fin n)) : Prop :=
  ∀ P : Fin n → Prop, (∀ i ∈ S, ∀ j ∈ S, j ∈ N i → (P i ↔ P j)) →
    ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j

variable {N : Network n} {I S : Finset (Fin n)}

private structure Cover (N : Network n) (I S : Finset (Fin n)) : Prop where
  some : I.Nonempty
  sub : I ⊆ S
  con : Connected N I
  closed : ∀ i ∈ I, N i ⊆ S
  near : ∀ v ∈ S, v ∉ I → ∃ i ∈ I, v ∈ N i

private def dead (N : Network n) (I S : Finset (Fin n)) :=
  (S \ I).filter fun v => N v ⊆ S

-- Since l = s - |I|, the invariant has this equivalent form.
private def Good (N : Network n) (I S : Finset (Fin n)) : Prop :=
  Cover N I S ∧ 3 * #I ≤ 2 * #S + #(dead N I S)

private lemma grow (h : Cover N I S)
    {v w} (hv : v ∈ S) (hw : w ∈ N v) (out : w ∉ S) :
    Cover N (insert v I) (S ∪ N v) ∧ #(insert v I) = #I + 1 ∧
    dead N I S ⊆ dead N (insert v I) (S ∪ N v) := by
  have vi : v ∉ I := fun m => out (h.closed v m hw)
  obtain ⟨x, hx, e⟩ := h.near v hv vi
  refine ⟨⟨insert_nonempty _ _, insert_subset (mem_union_left _ hv)
    (h.sub.trans subset_union_left), ?_, ?_, ?_⟩, card_insert_of_notMem vi, ?_⟩
  · intro P same i hi j hj
    have pass (z) (hz : z ∈ insert v I) : P x ↔ P z := by
      rcases mem_insert.mp hz with rfl | m
      · exact same x (mem_insert_of_mem hx) z (mem_insert_self ..) e
      · exact h.con P (fun u hu y hy => same u (mem_insert_of_mem hu)
          y (mem_insert_of_mem hy)) x hx z m
    exact (pass i hi).symm.trans (pass j hj)
  · intro i hi
    rcases mem_insert.mp hi with rfl | m
    · exact subset_union_right
    · exact (h.closed _ m).trans subset_union_left
  · intro u hu ne
    rcases mem_union.mp hu with m | m
    · obtain ⟨i, hi, adj⟩ := h.near u m (fun a => ne (mem_insert_of_mem a))
      exact ⟨i, mem_insert_of_mem hi, adj⟩
    · exact ⟨v, mem_insert_self .., m⟩
  · intro u hu
    obtain ⟨m, closed⟩ := mem_filter.mp hu
    obtain ⟨us, ui⟩ := mem_sdiff.mp m
    have ne : u ≠ v := by rintro rfl; exact out (closed hw)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ us, by simp [ne, ui]⟩,
      closed.trans subset_union_left⟩

/-- In a maximal construction any possible move covers exactly one more
city and creates no new dead leaf. -/
private lemma only_one (h : Good N I S)
    (best : ∀ J T, Good N J T → #J ≤ #I)
    {v w} (hv : v ∈ S) (hw : w ∈ N v) (out : w ∉ S) :
    S ∪ N v = insert w S ∧ dead N (insert v I) (S ∪ N v) = dead N I S := by
  obtain ⟨cov, eq, sub⟩ := grow h.1 hv hw out
  have strict : 2 * #(S ∪ N v) + #(dead N (insert v I) (S ∪ N v)) < 3 * #(insert v I) :=
    lt_of_not_ge fun le => (show #I < #(insert v I) by omega).not_ge (best _ _ ⟨cov, le⟩)
  have ss : insert w S ⊆ S ∪ N v := insert_subset (mem_union_right _ hw) subset_union_left
  have := card_le_card ss
  have := card_insert_of_notMem out
  have := card_le_card sub
  have := h.2
  exact ⟨(eq_of_subset_of_card_le ss (by omega)).symm, (eq_of_subset_of_card_le sub
    (by omega)).symm⟩

private lemma covers_all (sym : TwoWay N) (loop : ∀ i, i ∉ N i)
    (deg : ∀ i, 3 ≤ #(N i)) (con : Connected N univ) (h : Good N I S)
    (best : ∀ J T, Good N J T → #J ≤ #I) : S = univ := by
  by_contra miss
  obtain ⟨v, hv, w, hw, out⟩ : ∃ v ∈ S, ∃ w ∈ N v, w ∉ S := by
    by_contra! closed
    obtain ⟨x, hx⟩ := h.1.some
    exact miss (eq_univ_of_forall fun y => (con (· ∈ S) (fun i _ j _ e =>
      ⟨fun hi => closed i hi j e, fun hj => closed j hj i ((sym i j).mp e)⟩)
      x (mem_univ _) y (mem_univ _)).mp (h.1.sub hx))
  obtain ⟨cov, plus, sub⟩ := grow h.1 hv hw out
  obtain ⟨step, eq⟩ := only_one h best hv hw out
  -- Another covered neighbour of w would now be a new dead leaf.
  have unique (u) (hu : u ∈ S) (e : u ∈ N w) : u = v := by
    by_contra ne
    have ew := (sym u w).mpr e
    have ui : u ∉ I := fun m => out (h.1.closed _ m ew)
    have one := (only_one h best hu ew out).1
    have dead' : u ∈ dead N (insert v I) (S ∪ N v) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hu, by simp [ne, ui]⟩,
        (show N u ⊆ S ∪ N u from subset_union_right).trans (by rw [one, step])⟩
    rw [eq] at dead'
    exact out ((mem_filter.mp dead').2 ew)
  -- Thus w has at least two neighbours still uncovered.
  let T := S ∪ N v
  have small : #(T ∩ N w) ≤ 1 := by
    have inc : T ∩ N w ⊆ {v} := by
      intro u hu
      obtain ⟨m, e⟩ := mem_inter.mp hu
      unfold T at m
      rw [step] at m
      rcases mem_insert.mp m with rfl | a
      · exact (loop _ e).elim
      exact mem_singleton.mpr (unique _ a e)
    exact (card_le_card inc).trans_eq (card_singleton _)
  have large : #S + 3 ≤ #(T ∪ N w) := by
    have size : #T = #S + 1 := by unfold T; rw [step, card_insert_of_notMem out]
    have := card_union_add_card_inter T (N w)
    have := deg w
    omega
  obtain ⟨y, hy, fresh⟩ : ∃ y ∈ N w, y ∉ T := by
    by_contra! inc
    rw [union_eq_left.mpr inc] at large
    unfold T at large
    rw [step, card_insert_of_notMem out] at large
    omega
  obtain ⟨cov', plus', sub'⟩ := grow cov (mem_union_right _ hw) hy fresh
  have more := card_le_card (sub.trans sub')
  have := h.2
  have ok : Good N (insert w (insert v I)) (T ∪ N w) := by
    unfold T at *
    exact ⟨cov', by omega⟩
  have := best _ _ ok
  omega

private lemma prune (sym : TwoWay N) (h : Good N I univ) :
    ∃ H : Network n, TwoWay H ∧ (∀ i, H i ⊆ N i) ∧ Connected H univ ∧
      n ≤ 4 * #{i | #(H i) = 1} := by
  classical
  have pick (u : Fin n) : ∃ x ∈ I, u ∉ I → u ∈ N x := by
    by_cases m : u ∈ I
    · exact ⟨u, m, fun ne => (ne m).elim⟩
    obtain ⟨x, hx, e⟩ := h.1.near u (mem_univ _) m
    exact ⟨x, hx, fun _ => e⟩
  choose f inside edge using pick
  let H : Network n := fun i => (N i).filter fun j =>
    (i ∈ I ∧ j ∈ I) ∨ (i ∉ I ∧ f i = j) ∨ (j ∉ I ∧ f j = i)
  have leaf (i) (hi : i ∉ I) : H i = {f i} := by
    ext j
    rw [mem_singleton]
    constructor
    · intro m
      rcases (mem_filter.mp m).2 with both | mine | theirs
      · exact (hi both.1).elim
      · exact mine.2.symm
      · exact (hi (theirs.2 ▸ inside j)).elim
    · rintro rfl
      exact mem_filter.mpr ⟨(sym _ _).mpr (edge i hi), .inr (.inl ⟨hi, rfl⟩)⟩
  refine ⟨H, ?_, fun _ => filter_subset _ _, ?_, ?_⟩
  · intro i j
    simp only [H, mem_filter, sym i j]
    tauto
  · intro P pass i hi j hj
    have same (u) : ∃ x ∈ I, P u ↔ P x := by
      by_cases m : u ∈ I
      · exact ⟨u, m, Iff.rfl⟩
      exact ⟨f u, inside u, pass u (mem_univ _) (f u) (mem_univ _) (by simp [leaf u m])⟩
    obtain ⟨x, hx, ex⟩ := same i
    obtain ⟨y, hy, ey⟩ := same j
    have e := h.1.con P (fun u hu v hv adj => pass u (mem_univ _) v (mem_univ _)
      (mem_filter.mpr ⟨adj, .inl ⟨hu, hv⟩⟩)) x hx y hy
    exact ex.trans (e.trans ey.symm)
  · have inc : univ \ I ⊆ univ.filter (fun i => #(H i) = 1) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [leaf i (mem_sdiff.mp hi).2, card_singleton]⟩
    have := card_le_card inc
    have := card_le_card (show dead N I univ ⊆ univ \ I from filter_subset _ _)
    have := h.2
    have := card_sdiff_of_subset (subset_univ I)
    have := card_le_univ I
    have : #(univ : Finset (Fin n)) = n := by simp
    simp only [Fintype.card_fin] at *
    omega

public theorem solution (n : ℕ) (hn : 0 < n) (N : Network n)
    (sym : TwoWay N) (loop : ∀ i, i ∉ N i)
    (deg : ∀ i, 3 ≤ #(N i)) (con : Connected N univ) :
    ∃ H : Network n, TwoWay H ∧ (∀ i, H i ⊆ N i) ∧ (∃ i, H i ⊂ N i) ∧
      Connected H univ ∧ 2 * n ≤ 9 * #{i | #(H i) = 1} := by
  classical
  let x : Fin n := ⟨0, hn⟩
  have start : Good N {x} (insert x (N x)) := by
    refine ⟨⟨singleton_nonempty _, singleton_subset_iff.mpr (mem_insert_self ..),
      ?_, ?_, ?_⟩, ?_⟩
    · intro P _ i hi j hj
      rw [mem_singleton.mp hi, mem_singleton.mp hj]
    · intro i hi
      rw [mem_singleton.mp hi]
      exact subset_insert _ _
    · intro v hv ne
      exact ⟨x, mem_singleton_self _, (mem_insert.mp hv).resolve_left
        (fun e => ne (mem_singleton.mpr e))⟩
    · rw [card_singleton, card_insert_of_notMem (loop x)]
      have := deg x
      omega
  let choices := univ.filter (fun J => ∃ S, Good N J S)
  have first : {x} ∈ choices := mem_filter.mpr ⟨mem_univ _, _, start⟩
  obtain ⟨I, hi, best⟩ := choices.exists_max_image card ⟨_, first⟩
  obtain ⟨S, good⟩ := (mem_filter.mp hi).2
  have all := covers_all sym loop deg con good
    (fun J T g => best J (mem_filter.mpr ⟨mem_univ _, T, g⟩))
  subst S
  obtain ⟨H, two, sub, connected, many⟩ := prune sym good
  refine ⟨H, two, sub, ?_, connected, by omega⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < #{i | #(H i) = 1} by omega)
  exact ⟨v, sub v, fun rev => by
    have := card_le_card rev
    have := (mem_filter.mp hv).2
    have := deg v
    omega⟩

end Bariz.Turkey.MO2002.P3
