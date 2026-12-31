module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2022, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802483p24693050)

## Restatement

Each of $29$ people at a party wears one of three types of hats.
A person is lucky if two of their friends wear different types of hats.
Prove that someone can change to a different type of hat without
decreasing the number of lucky people.

## Solution

We prove a little more. If the number $n$ of people is not divisible by
$3$, we can change a hat so that everyone who was lucky stays lucky.

Suppose every one of the $2n$ changes spoils someone's luck. Fix a lucky
person and two friends $A,B$ of theirs wearing different hats. The only
changes that can spoil this person's luck are for $A$ to copy $B$ or
for $B$ to copy $A$. If both work, there cannot be a third friend, since
their hat would have to agree with both hats.

Thus each person can lose their luck in at most two ways. By counting,
every person must lose it in exactly two ways, so everyone has precisely
two friends and they wear different hats.

Choose a least frequent hat type, worn by $m<n/3$ people. There are $n-m$
changes to this type. Each must spoil the luck of someone who already
has a friend wearing it, and each such person can lose their luck in
only one of these changes. But the $m$ wearers have at most $2m$ friends
between them, contradicting $n-m>2m$. $\square$
-/

namespace Bariz.Turkey.JTST2022.P3

open Finset Function

variable {n : ℕ}

@[expose] public def Lucky (c : Fin n → Fin 3) (s : Finset (Fin n)) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, c x ≠ c y

/-- A pair records the person changing hats and the new hat type. -/
private def changes (c : Fin n → Fin 3) :=
  (univ : Finset (Fin n × Fin 3)).filter fun p => c p.1 ≠ p.2

open Classical in
private noncomputable def losses (c : Fin n → Fin 3) (s : Finset (Fin n)) :=
  (changes c).filter fun p => Lucky c s ∧ ¬ Lucky (update c p.1 p.2) s

variable {s : Finset (Fin n)} {c : Fin n → Fin 3}

private lemma loss_pair {x y : Fin n} (hx : x ∈ s) (hy : y ∈ s) (diff : c x ≠ c y) :
    losses c s ⊆ {(x, c y), (y, c x)} := by
  classical
  rintro ⟨u, t⟩ h
  have bad : ¬ Lucky (update c u t) s := (mem_filter.mp h).2.2
  have eq : update c u t x = update c u t y :=
    by_contra fun e => bad ⟨x, hx, y, hy, e⟩
  have ne : x ≠ y := fun h => diff (congrArg c h)
  by_cases a : x = u
  · subst u
    rw [update_self, update_of_ne ne.symm] at eq
    exact mem_insert.mpr (Or.inl (Prod.ext rfl eq))
  by_cases b : y = u
  · subst u
    rw [update_of_ne ne, update_self] at eq
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext rfl eq.symm)))
  rw [update_of_ne a, update_of_ne b] at eq
  exact (diff eq).elim

private lemma at_most_two (c : Fin n → Fin 3) (s : Finset (Fin n)) :
    (losses c s).card ≤ 2 := by
  classical
  rcases (losses c s).eq_empty_or_nonempty with e | ⟨p, hp⟩
  · simp [e]
  obtain ⟨x, hx, y, hy, d⟩ := (mem_filter.mp hp).2.1
  exact (card_le_card (loss_pair hx hy d)).trans_eq
    (card_pair (fun h => d (congrArg c (congrArg Prod.fst h))))

private lemma two_losses (h : (losses c s).card = 2) :
    ∃ x y, s = {x, y} ∧ c x ≠ c y ∧ losses c s = {(x, c y), (y, c x)} := by
  classical
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (losses c s).card by omega)
  obtain ⟨x, hx, y, hy, d⟩ := (mem_filter.mp hp).2.1
  have ne : x ≠ y := fun h => d (congrArg _ h)
  have e := eq_of_subset_of_card_le (loss_pair hx hy d) (by
    rw [h, card_pair (fun e => ne (congrArg Prod.fst e))])
  have bad₁ : ¬ Lucky (update c x (c y)) s :=
    (mem_filter.mp (show (x, c y) ∈ losses c s by rw [e]; simp)).2.2
  have bad₂ : ¬ Lucky (update c y (c x)) s :=
    (mem_filter.mp (show (y, c x) ∈ losses c s by rw [e]; simp)).2.2
  refine ⟨x, y, Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr hy)), d, e⟩
  intro z hz
  by_contra k
  simp only [mem_insert, mem_singleton, not_or] at k
  have zy : c z = c y := by
    by_contra a
    exact bad₁ ⟨z, hz, x, hx, by rw [update_of_ne k.1, update_self]; exact a⟩
  exact bad₂ ⟨z, hz, y, hy, by rw [update_of_ne k.2, update_self, zy]; exact d.symm⟩

private lemma rare (c : Fin n → Fin 3) (hn : n % 3 ≠ 0) :
    ∃ t, 3 * (univ.filter fun x => c x = t).card < n := by
  by_contra! h
  have eq : ∀ t, n < 3 * (univ.filter fun x => c x = t).card := by
    intro t
    have := h t
    omega
  have strict := sum_le_sum (s := univ) (fun t _ => Nat.succ_le_of_lt (eq t))
  rw [← mul_sum, sum_card_fiberwise_eq_card_filter] at strict
  simp at strict

private lemma all_changes (c : Fin n → Fin 3) : (changes c).card = n * 2 := by
  have e : (univ : Finset (Fin n × Fin 3)).filter (fun p => c p.1 = p.2) =
      univ.image (fun i => (i, c i)) := by
    ext ⟨i, t⟩
    simp
  have h := card_filter_add_card_filter_not (s := univ) (fun p : Fin n × Fin 3 => c p.1 = p.2)
  rw [e, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  change n + (changes c).card = n * 3 at h
  omega

private lemma to_type {c : Fin n → Fin 3} (h : (losses c s).card = 2) (t : Fin 3) :
    (s.card = 2) ∧ ((losses c s).filter fun p => p.2 = t).card =
      (s.filter fun i => c i = t).card := by
  obtain ⟨x, y, rfl, diff, e⟩ := two_losses h
  have ne : x ≠ y := fun a => diff (congrArg _ a)
  refine ⟨card_pair ne, ?_⟩
  rw [e]
  by_cases a : c x = t
  · have b := mt (fun u => a.trans (Eq.symm u)) diff
    simp [filter_insert, filter_singleton, a, b]
  · by_cases b : c y = t <;> simp [filter_insert, filter_singleton, a, b]

/-- Count the friends of wearers of type t in the two possible orders. -/
private lemma count_type (N : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (deg : ∀ v, (N v).card = 2)
    (c : Fin n → Fin 3) (t : Fin 3) :
    ∑ v, ((N v).filter fun i => c i = t).card =
      (univ.filter fun i => c i = t).card * 2 := by
  let T := univ.filter fun i => c i = t
  have e (v : Fin n) : ((N v).filter fun i => c i = t).card =
      ∑ i ∈ T, if v ∈ N i then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    apply congrArg Finset.card
    ext i
    simp only [T, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, sym _ _ h.1⟩, fun h => ⟨sym _ _ h.2, h.1⟩⟩
  simp_rw [e]
  rw [sum_comm]
  simp [deg, T]

public theorem preserve (hn : n % 3 ≠ 0) (N : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (c : Fin n → Fin 3) :
    ∃ u t, c u ≠ t ∧ ∀ v, Lucky c (N v) → Lucky (update c u t) (N v) := by
  classical
  by_contra! h
  let W v := losses c (N v)
  have cover : changes c ⊆ univ.biUnion W := by
    rintro ⟨u, t⟩ p
    obtain ⟨v, hv, bad⟩ := h u t (mem_filter.mp p).2
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨p, hv, bad⟩⟩
  have le : ∀ v ∈ univ, (W v).card ≤ 2 := fun v _ => at_most_two c (N v)
  have sum : ∑ v, (W v).card = ∑ _v : Fin n, 2 := by
    refine le_antisymm (sum_le_sum le) ?_
    have low := (card_le_card cover).trans card_biUnion_le
    rw [all_changes] at low
    simpa using low
  have full (v) := (sum_eq_sum_iff_of_le le).mp sum v (mem_univ _)
  obtain ⟨t, small⟩ := rare c hn
  have covered := card_le_card (filter_subset_filter (fun p => p.2 = t) cover)
  rw [filter_biUnion] at covered
  have total := covered.trans card_biUnion_le
  have per (v) := to_type (c := c) (s := N v) (full v) t
  have split := card_filter_add_card_filter_not (s := univ) (fun i => c i = t)
  have e : ((changes c).filter fun p => p.2 = t).card =
      (univ.filter fun i => c i ≠ t).card := by
    symm
    refine card_bij' (fun x _ => (x, t)) (fun p _ => p.1) ?_ ?_ (fun _ _ => rfl) ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
    · rintro ⟨x, y⟩ hy
      obtain ⟨hxy, rfl⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxy).2⟩
    · exact fun _ hp => Prod.ext rfl (mem_filter.mp hp).2.symm
  rw [e, sum_congr rfl (fun v _ => (per v).2),
    count_type N sym (fun v => (per v).1)] at total
  rw [card_univ, Fintype.card_fin] at split
  change (univ.filter fun i => c i = t).card + (univ.filter fun i => c i ≠ t).card = n at split
  omega

open Classical in
public theorem solution (N : Fin 29 → Finset (Fin 29))
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (c : Fin 29 → Fin 3) :
    ∃ u t, c u ≠ t ∧ (univ.filter fun v => Lucky c (N v)).card ≤
      (univ.filter fun v => Lucky (update c u t) (N v)).card := by
  obtain ⟨u, t, ne, keep⟩ := preserve (by decide) N sym c
  exact ⟨u, t, ne, card_le_card fun v hv =>
    mem_filter.mpr ⟨mem_univ _, keep v (mem_filter.mp hv).2⟩⟩

end Bariz.Turkey.JTST2022.P3
