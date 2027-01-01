module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey Team Selection Test 2006, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h87127p508189)

## Restatement

Each of $2\,006\,000$ students lists $12$ of $2006$ university programmes.
For any six students there are two programmes such that each of the six
has listed at least one of them. Call a list good if it has a programme
in common with every student's list.

(a) Show that a good list of size $12$ always exists.

(b) Show that the students can choose their lists so that no shorter list is good.

## Solution

(a) Suppose no list of size $12$ is good. In particular two students have
disjoint lists $X,Y$. Split each list into two halves. Combining one half
of $X$ with one half of $Y$ gives four lists. For each take a student
whose list misses it.

Apply the hypothesis to these students and the first two, adding students
if necessary. One of the two programmes must belong to $X$, the other to
$Y$. But the two halves containing them give a list missed by one of the
students, a contradiction.

(b) Choose $23$ programmes. Use all $\binom{23}{12}=1\,352\,078$ lists
of size $12$ from these programmes, repeating lists as needed. Any list
of at most $11$ programmes misses at least $12$ of the chosen $23$, so it
cannot be good.

The lists of any six students contain $72>3\cdot23$ entries in total.
Some programme is on at least four of them. Any two lists intersect,
since $12+12>23$, so one more programme covers the remaining students.
$\square$
-/

namespace Bariz.Turkey.TST2006.P6

open Finset

public abbrev Student := Fin 2006000
public abbrev Course := Fin 2006
public abbrev Lists := Student → Finset Course

/-- We can always extend a smaller group to six students. -/
public def Allowed (L : Lists) :=
  (∀ i, #(L i) = 12) ∧ ∀ S : Finset Student, #S ≤ 6 →
    ∃ x y, ∀ i ∈ S, x ∈ L i ∨ y ∈ L i

public def Good (L : Lists) (T : Finset Course) : Prop := ∀ i, ¬Disjoint T (L i)

private lemma upper (L : Lists) (h : Allowed L) :
    ∃ T, #T = 12 ∧ Good L T := by
  by_contra no
  have miss (T) (size : #T = 12) : ∃ i, Disjoint T (L i) := by
    by_contra! bad
    exact no ⟨T, size, bad⟩
  let i : Student := 0
  obtain ⟨j, dis⟩ := miss _ (h.1 i)
  obtain ⟨A, ax, a⟩ := exists_subset_card_eq (show 6 ≤ #(L i) by rw [h.1]; decide)
  obtain ⟨B, by', b⟩ := exists_subset_card_eq (show 6 ≤ #(L j) by rw [h.1]; decide)
  let C := L i \ A
  let D := L j \ B
  have c : #C = 6 := by simp [C, card_sdiff_of_subset ax, h.1, a]
  have d : #D = 6 := by simp [D, card_sdiff_of_subset by', h.1, b]
  have avoid (U V) (u : U ⊆ L i) (v : V ⊆ L j) (cu : #U = 6) (cv : #V = 6) :
      ∃ k, Disjoint (U ∪ V) (L k) :=
    miss _ (by rw [card_union_of_disjoint (dis.mono u v), cu, cv])
  obtain ⟨p, hp⟩ := avoid A B ax by' a b
  obtain ⟨q, hq⟩ := avoid A D ax sdiff_subset a d
  obtain ⟨r, hr⟩ := avoid C B sdiff_subset by' c b
  obtain ⟨s, hs⟩ := avoid C D sdiff_subset sdiff_subset c d
  let S : Finset Student := {i, j, p, q, r, s}
  have cheap : #S ≤ 6 := by
    unfold S
    repeat first | apply le_trans (card_insert_le _ _) | apply Nat.add_le_add_right
    simp
  obtain ⟨x, y, cover⟩ := h.2 S cheap
  have impossible (u v) (ui : u ∈ L i) (vj : v ∈ L j)
      (all : ∀ t ∈ S, u ∈ L t ∨ v ∈ L t) : False := by
    have bad (k) (hk : k ∈ S) (U V) (sep : Disjoint (U ∪ V) (L k))
        (hu : u ∈ U) (hv : v ∈ V) : False :=
      (all k hk).elim (disjoint_left.mp sep (mem_union_left _ hu))
        (disjoint_left.mp sep (mem_union_right _ hv))
    by_cases ua : u ∈ A
    · by_cases vb : v ∈ B
      · exact bad p (by simp [S]) _ _ hp ua vb
      · exact bad q (by simp [S]) _ _ hq ua (mem_sdiff.mpr ⟨vj, vb⟩)
    have uc : u ∈ C := mem_sdiff.mpr ⟨ui, ua⟩
    by_cases vb : v ∈ B
    · exact bad r (by simp [S]) _ _ hr uc vb
    · exact bad s (by simp [S]) _ _ hs uc (mem_sdiff.mpr ⟨vj, vb⟩)
  rcases cover i (by simp [S]) with xi | yi
  · exact impossible x y xi ((cover j (by simp [S])).resolve_left (disjoint_left.mp dis xi)) cover
  · exact impossible y x yi ((cover j (by simp [S])).resolve_right (disjoint_left.mp dis yi))
      fun t ht => (cover t ht).symm

private lemma common (U : Finset Course) (size : #U = 23)
    (L : Lists) (each : ∀ i, L i ⊆ U ∧ #(L i) = 12)
    (T : Finset Student) (small : #T ≤ 2) : ∃ y, ∀ i ∈ T, y ∈ L i := by
  by_cases t : T.Nonempty
  · obtain ⟨i, hi⟩ := t
    by_cases u : (T.erase i).Nonempty
    · obtain ⟨j, hj⟩ := u
      have one : #(T.erase i) ≤ 1 := by rw [card_erase_of_mem hi]; omega
      have := card_le_card (union_subset (each i).1 (each j).1)
      have count := card_union_add_card_inter (L i) (L j)
      rw [(each i).2, (each j).2] at count
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #(L i ∩ L j) by omega)
      refine ⟨y, fun k hk => ?_⟩
      by_cases eq : k = i
      · exact eq.symm ▸ (mem_inter.mp hy).1
      have : j = k := card_le_one_iff.mp one hj (mem_erase.mpr ⟨eq, hk⟩)
      exact this ▸ (mem_inter.mp hy).2
    · obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #(L i) by rw [(each i).2]; decide)
      refine ⟨y, fun k hk => ?_⟩
      have : k = i := by by_contra ne; exact u ⟨k, mem_erase.mpr ⟨ne, hk⟩⟩
      exact this.symm ▸ hy
  · exact ⟨0, fun i hi => (t ⟨i, hi⟩).elim⟩

private lemma popular (U : Finset Course) (size : #U = 23)
    (L : Lists) (each : ∀ i, L i ⊆ U ∧ #(L i) = 12) : Allowed L := by
  refine ⟨fun i => (each i).2, fun S small => ?_⟩
  let miss := fun x => S.filter fun i => x ∉ L i
  have two : ∃ x ∈ U, #(miss x) ≤ 2 := by
    by_contra! no
    have row (i) : (∑ x ∈ U, if x ∉ L i then 1 else 0) = 11 := by
      rw [← card_filter, ← sdiff_eq_filter, card_sdiff_of_subset (each i).1, size, (each i).2]
    have count : ∑ x ∈ U, #(miss x) = #S * 11 := by
      simp only [miss, card_filter]
      rw [sum_comm]
      simp only [row, sum_const]
      rfl
    have h := sum_le_sum (s := U) (f := fun _ => 3) fun x hx => no x hx
    rw [count, sum_const, size] at h
    change 23 * 3 ≤ #S * 11 at h
    omega
  obtain ⟨x, _, h⟩ := two
  obtain ⟨y, hy⟩ := common U size L each _ h
  exact ⟨x, y, fun i hi => or_iff_not_imp_left.mpr fun no =>
    hy i (mem_filter.mpr ⟨hi, no⟩)⟩

public theorem solution :
    (∀ L, Allowed L → ∃ T, #T = 12 ∧ Good L T) ∧
    ∃ L, Allowed L ∧ ∀ T, Good L T → 12 ≤ #T := by
  obtain ⟨U, _, size⟩ := exists_subset_card_eq
    (show 23 ≤ #(univ : Finset Course) by rw [card_univ, Fintype.card_fin]; decide)
  let C := U.powersetCard 12
  have total : Fintype.card C = 1352078 := by
    rw [Fintype.card_coe, card_powersetCard, size]
    decide
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card Student by rw [total, Fintype.card_fin]; decide)
  let L : Lists := fun i => (Function.invFun f i).val
  have each (i) : L i ⊆ U ∧ #(L i) = 12 := mem_powersetCard.mp (Function.invFun f i).property
  refine ⟨upper, L, popular U size L each, fun T good => ?_⟩
  by_contra! small
  have count := card_union_add_card_inter (U \ T) T
  rw [sdiff_union_self_eq_union] at count
  have := card_le_card (show U ⊆ U ∪ T from subset_union_left)
  obtain ⟨W, sub, card⟩ := exists_subset_card_eq (show 12 ≤ #(U \ T) by omega)
  let w : C := ⟨W, mem_powersetCard.mpr ⟨sub.trans sdiff_subset, card⟩⟩
  obtain ⟨i, hi⟩ := Function.invFun_surjective f.injective w
  have e : L i = W := congrArg Subtype.val hi
  exact good i (disjoint_left.mpr fun m hm hn => (mem_sdiff.mp (sub (e ▸ hn))).2 hm)

end Bariz.Turkey.TST2006.P6
