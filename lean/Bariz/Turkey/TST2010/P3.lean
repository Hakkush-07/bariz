module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.NatInt

/-!
# Turkey Team Selection Test 2010, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364703p2004365)

## Restatement

A teacher wants to divide the $2010$ questions she asked during the year
into three folders of $670$ questions each and give them to three different
students, each of whom solved every question in their folder. At most two
students missed any given question. What is the minimum class size that
guarantees this is possible?

## Solution

**Answer.** Five.

For four students, split the questions into two groups of $1005$. Let the
first two students solve only the first group and the other two only the
second. Neither group can supply two folders.

Now suppose there are five students. Altogether they missed at most
$4020$ questions, counting repetitions. Discard anyone who missed at least
$1341$ questions. Among the rest, call a pair bad if both missed at least
$671$ of the same questions. Bad pairs are disjoint, since a member of two
such pairs would have missed at least $1342$ questions.

Each discarded student accounts for at least $1341$ misses and each bad
pair for at least $1342$. So the total number of discarded students and bad
pairs is at most two. Remove one student from each bad pair. We can now
choose three remaining students.

Give each student $670$ slots and match each slot to a question solved by
its owner. Any one student solved at least $670$ questions, any two together
solved at least $1340$, and the three together solved all $2010$. Thus
Hall's marriage theorem gives the desired matching. $\square$
-/

namespace Bariz.Turkey.TST2010.P3

open Finset

public abbrev Q := Fin 2010
variable {n : ℕ}

@[expose] public def Allowed (M : Fin n → Finset Q) :=
  ∀ q, (univ.filter fun i => q ∈ M i).card ≤ 2

/-- M i is the set of questions missed by student i. -/
@[expose] public def Enough (n : ℕ) :=
  ∀ M : Fin n → Finset Q, Allowed M → ∃ S : Finset (Fin n), S.card = 3 ∧
    ∃ f : (S × Fin 670) ≃ Q, ∀ p, f p ∉ M p.1.val

variable {M : Fin n → Finset Q}

private lemma total (ok : Allowed M) : ∑ i, (M i).card ≤ 4020 := by
  have h : ∑ q : Q, (univ.filter fun i => q ∈ M i).card ≤ ∑ _q : Q, 2 :=
    sum_le_sum fun q _ => ok q
  simp only [card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [sum_comm] at h
  simpa only [← card_filter, filter_mem_eq_inter, univ_inter] using h

private lemma separate (ok : Allowed M) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (M i ∩ M j).card + (M i ∩ M k).card ≤ (M i).card := by
  have d : Disjoint (M i ∩ M j) (M i ∩ M k) := by
    apply disjoint_left.mpr
    intro q a b
    have sub : {i, j, k} ⊆ univ.filter fun x => q ∈ M x := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
      exact ⟨(mem_inter.mp a).1, (mem_inter.mp a).2, (mem_inter.mp b).2⟩
    have h := (card_le_card sub).trans (ok q)
    simp [ij, ik, jk] at h
  rw [← card_union_of_disjoint d]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

private def Ready (M : Fin n → Finset Q) (T : Finset (Fin n)) :=
  (∀ i ∈ T, (M i).card ≤ 1340) ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (M i ∩ M j).card ≤ 670

private lemma select (ok : Allowed M) (U : Finset (Fin n)) :
    ∃ T ⊆ U, Ready M T ∧ 1341 * U.card ≤ 1341 * T.card + ∑ i ∈ U, (M i).card := by
  induction U using strongInductionOn with
  | _ U ih =>
    by_cases good : ∀ i ∈ U, (M i).card ≤ 1340
    · by_cases pair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (M i ∩ M j).card ≤ 670
      · exact ⟨U, Subset.rfl, ⟨good, pair⟩, by omega⟩
      push Not at pair
      obtain ⟨i, hi, j, hj, ij, bad⟩ := pair
      have hj' := mem_erase.mpr ⟨ij.symm, hj⟩
      obtain ⟨T, sub, ⟨one, two⟩, sz⟩ :=
        ih _ (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hj') (erase_subset i U))
      have ss := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
      have safe (x) (hx : x ∈ T) : (M i ∩ M x).card ≤ 670 := by
        obtain ⟨xj, h'⟩ := mem_erase.mp (sub hx)
        have := separate ok ij (mem_erase.mp h').1.symm xj.symm
        have := good i hi
        omega
      refine ⟨insert i T, insert_subset_iff.mpr ⟨hi, ss⟩, ⟨fun x hx => good x
        (insert_subset_iff.mpr ⟨hi, ss⟩ hx), ?_⟩, ?_⟩
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl | tx <;> rcases mem_insert.mp hy with rfl | ty
        · contradiction
        · exact safe y ty
        · rw [inter_comm]; exact safe x tx
        · exact two x tx y ty ne
      · have no : i ∉ T := fun hit => (mem_erase.mp (mem_erase.mp (sub hit)).2).1 rfl
        rw [card_insert_of_notMem no]
        rw [card_erase_of_mem hj', card_erase_of_mem hi] at sz
        have := sum_erase_add U (fun x => (M x).card) hi
        have := sum_erase_add (U.erase i) (fun x => (M x).card) hj'
        have := card_le_card (inter_subset_left (s₁ := M i) (s₂ := M j))
        have := card_le_card (inter_subset_right (s₁ := M i) (s₂ := M j))
        omega
    · push Not at good
      obtain ⟨i, hi, miss⟩ := good
      obtain ⟨T, sub, ready, sz⟩ := ih _ (erase_ssubset hi)
      refine ⟨T, sub.trans (erase_subset _ _), ready, ?_⟩
      rw [card_erase_of_mem hi] at sz
      have := sum_erase_add U (fun x => (M x).card) hi
      omega

private lemma available (ok : Allowed M) {T : Finset (Fin n)} (r : Ready M T)
    {U : Finset (Fin n)} (sub : U ⊆ T) (size : U.card ≤ 3) :
    670 * U.card ≤ (U.biUnion fun i => (M i)ᶜ).card := by
  by_cases e : U.card = 0
  · rw [e]; simp
  by_cases one : U.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp one
    have := r.1 i (singleton_subset_iff.mp sub)
    rw [card_singleton, singleton_biUnion, card_compl, Fintype.card_fin]
    omega
  by_cases two : U.card = 2
  · obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp two
    obtain ⟨hi, hj⟩ := insert_subset_iff.mp sub
    have := r.2 i hi j (singleton_subset_iff.mp hj) ij
    rw [two, biUnion_insert, singleton_biUnion, ← compl_inter, card_compl, Fintype.card_fin]
    omega
  have all : (U.biUnion fun i => (M i)ᶜ) = univ := by
    apply eq_univ_iff_forall.mpr
    intro q
    by_contra h
    have ht : U ⊆ univ.filter fun i => q ∈ M i := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by
        by_contra no
        exact h (mem_biUnion.mpr ⟨i, hi, mem_compl.mpr no⟩)⟩
    have := (card_le_card ht).trans (ok q)
    omega
  rw [all, card_univ, Fintype.card_fin]
  omega

private lemma five : Enough 5 := by
  intro M ok
  obtain ⟨T, _, ready, sz⟩ := select ok univ
  rw [card_univ, Fintype.card_fin] at sz
  have := total ok
  obtain ⟨S, hs⟩ := powersetCard_nonempty.mpr (show 3 ≤ T.card by omega)
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hs
  refine ⟨S, size, ?_⟩
  let owner : S × Fin 670 → Fin 5 := fun x => x.1.val
  let options := fun x => (M (owner x))ᶜ
  have hall (X : Finset (S × Fin 670)) : X.card ≤ (X.biUnion options).card := by
    have incl : X.image owner ⊆ S := image_subset_iff.mpr (fun p _ => p.1.property)
    have slots := available ok ready (incl.trans sub) ((card_le_card incl).trans_eq size)
    rw [image_biUnion] at slots
    refine (card_le_mul_card_image X 670 ?_).trans slots
    intro i _
    apply le_trans (card_le_card_of_injOn Prod.snd (t := univ) (fun _ _ => mem_univ _) ?_)
      (by simp)
    intro x hx y hy eq
    exact Prod.ext (Subtype.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) eq
  obtain ⟨f, inj, fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simp [size]⟩
  exact ⟨Equiv.ofBijective f bij, fun p => mem_compl.mp (fit p)⟩

private lemma fewer (hn : n ≤ 4) : ¬Enough n := by
  let c : Q := ⟨1005, by decide⟩
  let side (i : Fin n) := i.val / 2
  let missed (k : ℕ) := if k = 0 then Ici c else Iio c
  let M := fun i => missed (side i)
  have ok : Allowed M := by
    intro q
    apply le_trans (card_le_card_of_injOn (fun i => i.val % 2) (t := range 2) ?_ ?_)
      (card_range 2).le
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      change i.val % 2 = j.val % 2 at e
      unfold M missed side at a b
      split_ifs at a b <;> simp only [mem_Ici, mem_Iio, Fin.le_def, Fin.lt_def] at a b <;>
        exact Fin.ext (by omega)
  intro good
  obtain ⟨S, size, f, works⟩ := good M ok
  have inj : Set.InjOn side ↑S := by
    intro i hi j hj eq
    by_contra ne
    let a : S := ⟨i, hi⟩
    let b : S := ⟨j, hj⟩
    have diff : a ≠ b := fun h => ne (congrArg Subtype.val h)
    have le : (({a,b} : Finset S) ×ˢ (univ : Finset (Fin 670))).card ≤ (M j)ᶜ.card := by
      apply card_le_card_of_injOn f _ (fun _ _ _ _ e => f.injective e)
      intro p hp
      have he : side p.1.val = side j := by
        rcases mem_insert.mp (mem_product.mp hp).1 with h | h
        · rw [h]; exact eq
        · rw [mem_singleton.mp h]
      apply mem_compl.mpr
      have wp := works p
      unfold M at wp ⊢
      rw [he] at wp
      exact wp
    rw [card_product, card_pair diff, card_univ, Fintype.card_fin, card_compl,
      Fintype.card_fin] at le
    unfold M missed at le
    split at le <;> simp only [Fin.card_Ici, Fin.card_Iio, c] at le <;> omega
  have sub : S.image side ⊆ range 2 := image_subset_iff.mpr (fun i _ =>
    mem_range.mpr (by unfold side; omega))
  have := card_le_card sub
  rw [card_image_of_injOn inj, size, card_range] at this
  omega

public theorem solution : IsLeast {n | Enough n} 5 :=
  ⟨five, fun _ h => le_of_not_gt fun he => fewer (by omega) h⟩

end Bariz.Turkey.TST2010.P3
