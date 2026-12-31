module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max

/-!
# Turkey Mathematical Olympiad 2011, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h450540p2534625)

## Restatement

Let $n\ge2$ and $E=\{1,\ldots,n\}$. A family of $k$ subsets of $E$ has the
following property. For any two distinct members $A,B$, exactly one of
$$
A\cap B,\quad A\cap B^c,\quad A^c\cap B,\quad A^c\cap B^c
$$
is empty. Find the maximum possible value of $k$.

## Solution

**Answer.** $2n-3$.

Complement each set containing $n$. This only permutes the four intersections,
and two sets cannot become equal since then two intersections would be empty.
We may assume $k\ge2$, so all the sets are nonempty. Since $n$ lies outside
every set, two sets are either disjoint or one contains the other.

We claim that such a family on $m\ge1$ elements has at most $2m-1$ members.
If it contains no proper subset of the ground set, this is clear. Otherwise
choose a largest proper member $S$, with $s$ elements. Every other proper
member is contained in $S$ or its complement. By induction the two parts have
at most $2s-1$ and $2(m-s)-1$ members. Adding the ground set gives the claim.

Apply this with $m=n-1$. Equality is attained by taking all the singletons
in $\{1,\ldots,n-1\}$ and the sets $\{1,\ldots,i\}$ for $2\le i\le n-1$.
$\square$
-/

namespace Bariz.Turkey.MO2011.P1

open Finset

variable {α : Type}

private def Nested (A B : Finset α) := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

private structure Family (E : Finset α) (F : Finset (Finset α)) : Prop where
  sub : ∀ A ∈ F, A ⊆ E
  ne : ∀ A ∈ F, A.Nonempty
  pair : ∀ A ∈ F, ∀ B ∈ F, Nested A B

private lemma bound (E : Finset α) (e : E.Nonempty) (F : Finset (Finset α))
    (h : Family E F) : F.card + 1 ≤ 2 * E.card := by
  classical
  induction E using Finset.strongInductionOn generalizing F with
  | _ E ih =>
    let P := F.erase E
    by_cases hp : P.Nonempty
    · obtain ⟨A, ha, mx⟩ := exists_max_image P card hp
      obtain ⟨ne, af⟩ := mem_erase.mp ha
      have ae := h.sub A af
      have lt : A ⊂ E := ⟨ae, fun he => ne (Subset.antisymm ae he)⟩
      have small : E \ A ⊂ E := by
        obtain ⟨x, hx⟩ := h.ne A af
        exact ⟨sdiff_subset, fun ht => (mem_sdiff.mp (ht (ae hx))).2 hx⟩
      have rest : (E \ A).Nonempty := by
        obtain ⟨x, hx, hn⟩ := (ssubset_iff_of_subset ae).mp lt
        exact ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
      let part := fun S : Finset α => F.filter fun B => B ⊆ S
      have inside (S) : Family S (part S) :=
        ⟨fun _ hx => (mem_filter.mp hx).2, fun B hb => h.ne B (mem_filter.mp hb).1,
          fun B hb C hc => h.pair B (mem_filter.mp hb).1 C (mem_filter.mp hc).1⟩
      have cover : F ⊆ insert E (part A ∪ part (E \ A)) := by
        intro B hb
        by_cases eq : B = E
        · exact mem_insert.mpr (.inl eq)
        refine mem_insert.mpr (.inr (mem_union.mpr ?_))
        rcases h.pair A af B hb with d | ab | ba
        · exact .inr (mem_filter.mpr ⟨hb, fun x hx =>
            mem_sdiff.mpr ⟨h.sub B hb hx, disjoint_left.mp d.symm hx⟩⟩)
        · have eq' := eq_of_subset_of_card_le ab (mx B (mem_erase.mpr ⟨eq, hb⟩))
          exact .inl (mem_filter.mpr ⟨hb, eq'.ge⟩)
        · exact .inl (mem_filter.mpr ⟨hb, ba⟩)
      have ha' := ih A lt (h.ne A af) _ (inside A)
      have hr := ih (E \ A) small rest _ (inside _)
      rw [card_sdiff_of_subset ae] at hr
      have := (card_le_card cover).trans (card_insert_le _ _)
      have := card_union_le (part A) (part (E \ A))
      have := card_le_card ae
      omega
    · have one : F ⊆ {E} := fun A ha => mem_singleton.mpr (by
        by_contra hn
        exact hp ⟨A, mem_erase.mpr ⟨hn, ha⟩⟩)
      have := card_le_card one
      rw [card_singleton] at this
      have := card_pos.mpr e
      omega

private lemma attain (E : Finset α) (e : E.Nonempty) :
    ∃ F, Family E F ∧ F.card + 1 = 2 * E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact (not_nonempty_empty e).elim
  | @insert x S hx ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨F, h, size⟩ := ih hs
      have miss (A) (ha : A ∈ F) : x ∉ A := fun a => hx (h.sub A ha a)
      have sub (A) (ha : A ∈ insert {x} F) : A ⊆ insert x S := by
        rcases mem_insert.mp ha with rfl | ha
        · exact singleton_subset_iff.mpr (mem_insert_self _ _)
        · exact (h.sub A ha).trans (subset_insert _ _)
      have big : insert x S ∉ insert {x} F := by
        intro a
        rcases mem_insert.mp a with eq | hit
        · obtain ⟨y, hy⟩ := hs
          have : y ∈ ({x} : Finset α) := eq ▸ mem_insert_of_mem hy
          exact hx ((mem_singleton.mp this) ▸ hy)
        · exact miss _ hit (mem_insert_self _ _)
      refine ⟨insert (insert x S) (insert {x} F), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro A ha
        rcases mem_insert.mp ha with rfl | ha
        · exact Subset.rfl
        · exact sub A ha
      · intro A ha
        simp only [mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact insert_nonempty _ _
        · exact singleton_nonempty _
        · exact h.ne _ ha
      · intro A ha B hb
        rcases mem_insert.mp ha with rfl | ha
        · rcases mem_insert.mp hb with rfl | hb
          · exact .inr (.inl Subset.rfl)
          · exact .inr (.inr (sub _ hb))
        rcases mem_insert.mp hb with rfl | hb
        · exact .inr (.inl (sub _ ha))
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · exact .inr (.inl Subset.rfl)
        · exact .inl (disjoint_singleton_left.mpr (miss B hb))
        · exact .inl (disjoint_singleton_right.mpr (miss A ha))
        · exact h.pair A ha B hb
      · rw [card_insert_of_notMem big, card_insert_of_notMem
          (show {x} ∉ F from fun h' => miss _ h' (mem_singleton_self _)), card_insert_of_notMem hx]
        omega
    · rw [not_nonempty_iff_eq_empty.mp hs, insert_empty_eq]
      refine ⟨{{x}}, ?_, by simp⟩
      constructor <;> simp [Nested]

variable [Fintype α] [DecidableEq α]

/-- The four propositions say precisely that the four respective cells are empty. -/
@[expose] public def Compatible (A B : Finset α) : Prop :=
  let p := Disjoint A B
  let q := A ≤ B
  let r := B ≤ A
  let s := Aᶜ ≤ B
  (p ∧ ¬q ∧ ¬r ∧ ¬s) ∨ (¬p ∧ q ∧ ¬r ∧ ¬s) ∨
    (¬p ∧ ¬q ∧ r ∧ ¬s) ∨ (¬p ∧ ¬q ∧ ¬r ∧ s)

private def orient (x : α) (A : Finset α) := if x ∈ A then Aᶜ else A

private lemma orient_ok {A B : Finset α} (x : α) (h : Compatible A B) :
    Compatible (orient x A) (orient x B) := by
  have left (U V : Finset α) (ok : Compatible U V) : Compatible (orient x U) V := by
    unfold orient
    split
    · simp only [Compatible, disjoint_compl_left_iff, le_compl_iff_disjoint_left,
        compl_compl] at ok ⊢
      grind only
    · exact ok
  have swap {U V : Finset α} (ok : Compatible U V) : Compatible V U := by
    simp only [Compatible] at ok ⊢
    rw [disjoint_comm (a := V), compl_le_iff_compl_le (x := V)]
    grind only
  exact swap (left B _ (swap (left A B h)))

private lemma rooted {A B : Finset α} {x : α} (ha : x ∉ A) (hb : x ∉ B) :
    Compatible A B ↔ A.Nonempty ∧ B.Nonempty ∧ A ≠ B ∧ Nested A B := by
  have h : ¬ Aᶜ ≤ B := fun le => hb (le (mem_compl.mpr ha))
  have da : Disjoint A B → A ≤ B → ¬ A.Nonempty :=
    fun d le ⟨_, hx⟩ => disjoint_left.mp d hx (le hx)
  have db : Disjoint A B → B ≤ A → ¬ B.Nonempty :=
    fun d le ⟨_, hx⟩ => disjoint_left.mp d.symm hx (le hx)
  have ea : ¬ A.Nonempty → Disjoint A B ∧ A ≤ B := by
    intro he
    simp [not_nonempty_iff_eq_empty.mp he]
  have eb : ¬ B.Nonempty → Disjoint A B ∧ B ≤ A := by
    intro he
    simp [not_nonempty_iff_eq_empty.mp he]
  have same : A = B ↔ A ≤ B ∧ B ≤ A := le_antisymm_iff
  simp only [Compatible, Nested, ne_eq]
  grind only

@[expose] public def Valid (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Compatible A B

public theorem solution (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {k | ∃ F : Finset (Finset (Fin n)), Valid F ∧ F.card = k} (2 * n - 3) := by
  let x : Fin n := ⟨0, by omega⟩
  let E := univ.erase x
  have size : E.card = n - 1 := by simp [E]
  have ne : E.Nonempty := card_pos.mp (by omega)
  constructor
  · obtain ⟨F, h, sz⟩ := attain E ne
    refine ⟨F, ?_, by omega⟩
    intro A ha B hb diff
    have outside (U) (hu : U ∈ F) : x ∉ U := fun hx => notMem_erase _ _ (h.sub U hu hx)
    exact (rooted (outside A ha) (outside B hb)).mpr ⟨h.ne _ ha, h.ne _ hb, diff, h.pair _ ha _ hb⟩
  · rintro _ ⟨F, h, rfl⟩
    by_cases small : F.card ≤ 1
    · omega
    have outside (U : Finset (Fin n)) : x ∉ orient x U := by
      unfold orient
      split <;> simp [*]
    have ok (A) (ha : A ∈ F) (B) (hb : B ∈ F) (d : A ≠ B) :=
      (rooted (outside A) (outside B)).mp (orient_ok x (h _ ha _ hb d))
    have inj : Set.InjOn (orient x) ↑F :=
      fun a ha b hb eq => Classical.byContradiction fun d => (ok _ ha _ hb d).2.2.1 eq
    suffices Family E (F.image (orient x)) by
      have ub := bound _ ne _ this
      rw [card_image_of_injOn inj] at ub
      omega
    constructor
    · intro A ha
      obtain ⟨a, _, rfl⟩ := mem_image.mp ha
      exact fun y hy => mem_erase.mpr ⟨fun eq => outside a (eq ▸ hy), mem_univ _⟩
    · intro A ha
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb, d⟩ := exists_mem_ne (lt_of_not_ge small) a
      exact (ok _ ha' _ hb d.symm).1
    · intro A ha B hb
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      by_cases eq : a = b
      · subst b
        exact .inr (.inl Subset.rfl)
      exact (ok _ ha' _ hb' eq).2.2.2

end Bariz.Turkey.MO2011.P1
