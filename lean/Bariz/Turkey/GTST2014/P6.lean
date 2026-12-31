module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey EGMO Team Selection Test 2014, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1285626p6777115)

## Restatement

Given an integer $n\ge3$, let $S_1,\ldots,S_m$ be distinct three-element
subsets of $\{1,\ldots,n\}$ such that any two intersect in exactly one
element. Determine the largest possible value of $m$.

## Solution

**Answer.**
$$
\begin{cases}
1 & \text{if } n=3,4,\\
2 & \text{if } n=5,\\
4 & \text{if } n=6,\\
\max\{7,\lfloor(n-1)/2\rfloor\} & \text{if } n\ge7.
\end{cases}
$$

Let $d(x)$ be the number of triples containing $x$. Removing $x$ from these
triples leaves disjoint pairs, so $d(x)\le\lfloor(n-1)/2\rfloor$. Also,
if some triple omits $x$, it must meet each such pair. Thus $d(x)\le3$
unless all triples contain $x$.

Fix a triple $A$. Counting its intersections with all triples gives
$$
\sum_{x\in A} d(x)=m+2,
$$
since $A$ counts three times and every other triple counts once.
For $n=3,4$ this gives $m\le1$, and for $n=6$ it gives $m\le4$.
For $n=5$ we have $m\le2$, since any two triples cover five elements
and a third could meet their union in at most two elements.
In general, either all triples contain a common point and
$m\le\lfloor(n-1)/2\rfloor$, or all degrees are at most three and $m\le7$.

For the constructions, consider the following triples, writing $123$ for
$\{1,2,3\}$ and so on.
$$
123,\quad 345,\quad 156,\quad 246,\quad 147,\quad 257,\quad 367.
$$
Take the first one, two or four for $n\le4$, $n=5$ or $n=6$, respectively.
For $n\ge7$ we may use all seven. Finally the triples
$\{1,2i,2i+1\}$ for $1\le i\le\lfloor(n-1)/2\rfloor$ achieve the other
bound. $\square$
-/

namespace Bariz.Turkey.GTST2014.P6

open Finset

@[expose] public def Valid (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Icc 1 n ∧ A.card = 3) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1

@[expose] public def maximumSize (n : ℕ) : ℕ :=
  if n ≤ 4 then 1 else if n = 5 then 2 else if n = 6 then 4 else max 7 ((n - 1) / 2)

variable {n : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}

private def through (F : Finset (Finset ℕ)) (x : ℕ) := F.filter fun A => x ∈ A

private lemma cut (h : Valid n F) (x : ℕ) (B : Finset ℕ) (hx : x ∉ B) (k : ℕ)
    (meet : ∀ A ∈ F, x ∈ A → (A ∩ B).card = k) : (through F x).card * k ≤ B.card := by
  have dis : (↑(through F x) : Set (Finset ℕ)).PairwiseDisjoint (fun A => A ∩ B) := by
    intro A ha C hc ne
    obtain ⟨a, xa⟩ := mem_filter.mp ha
    obtain ⟨c, xc⟩ := mem_filter.mp hc
    have one := card_le_one.mp (h.2 A a C c ne).le
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨ya, yb⟩ := mem_inter.mp hy
    have eq := one y (mem_inter.mpr ⟨ya, (mem_inter.mp hz).1⟩) x (mem_inter.mpr ⟨xa, xc⟩)
    exact hx (eq ▸ yb)
  have sub : (through F x).biUnion (fun A => A ∩ B) ⊆ B := by
    intro y hy
    obtain ⟨_, _, hmem⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hmem).2
  have count := card_le_card sub
  rw [card_biUnion dis, sum_const_nat (m := k) (by
    intro A ha
    exact meet A (mem_filter.mp ha).1 (mem_filter.mp ha).2)] at count
  exact count

private lemma degree (h : Valid n F) {x : ℕ} (hx : x ∈ Icc 1 n) :
    (through F x).card ≤ (n - 1) / 2 := by
  have meet (A) (ha : A ∈ F) (xa : x ∈ A) : (A ∩ (Icc 1 n).erase x).card = 2 := by
    have e : A ∩ (Icc 1 n).erase x = A.erase x := by
      ext y
      simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b, (h.1 A ha).1 a⟩⟩
    rw [e, card_erase_of_mem xa, (h.1 A ha).2]
  have bound := cut h x _ (notMem_erase x _) 2 meet
  rw [card_erase_of_mem hx, Nat.card_Icc] at bound
  omega

private lemma count (h : Valid n F) (ha : A ∈ F) :
    ∑ x ∈ A, (through F x).card = F.card + 2 := by
  calc
    ∑ x ∈ A, (through F x).card = ∑ B ∈ F, (A ∩ B).card := by
      simp only [through, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      simp only [← sum_filter, filter_mem_eq_inter]
    _ = F.card + 2 := by
      rw [← sum_erase_add F _ ha, sum_const_nat (m := 1) (by
        intro B hb
        obtain ⟨ne, hB⟩ := mem_erase.mp hb
        exact h.2 A ha B hB ne.symm), inter_self, (h.1 A ha).2]
      have := card_erase_add_one ha
      omega

private lemma bounded (h : Valid n F) (ha : A ∈ F) (k : ℕ)
    (lim : ∀ x ∈ A, (through F x).card ≤ k) : F.card + 2 ≤ 3 * k := by
  have bound := sum_le_card_nsmul A (fun x => (through F x).card) k lim
  rw [count h ha, (h.1 A ha).2] at bound
  exact bound

private lemma five (h : Valid 5 F) (ha : A ∈ F) : F.card ≤ 2 := by
  by_contra! big
  obtain ⟨B, hb, ba⟩ := exists_mem_ne (show 1 < F.card by omega) A
  have two := card_erase_add_one ha
  obtain ⟨C, hc, cb⟩ := exists_mem_ne (show 1 < (F.erase A).card by omega) B
  obtain ⟨ca, hc⟩ := mem_erase.mp hc
  have first := card_union_add_card_inter A B
  rw [h.2 A ha B hb ba.symm, (h.1 A ha).2, (h.1 B hb).2] at first
  have second := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right, (h.1 C hc).2] at second
  have limit := card_union_le (A ∩ C) (B ∩ C)
  rw [h.2 A ha C hc ca.symm, h.2 B hb C hc cb.symm] at limit
  have total := card_le_card
    (union_subset (union_subset (h.1 A ha).1 (h.1 B hb).1) (h.1 C hc).1)
  rw [Nat.card_Icc] at total
  omega

private lemma upper (hn : 3 ≤ n) (h : Valid n F) : F.card ≤ maximumSize n := by
  obtain hF | ⟨A, ha⟩ := eq_empty_or_nonempty F
  · simp [hF]
  have deg := bounded h ha ((n - 1) / 2) (fun _ hx => degree h ((h.1 A ha).1 hx))
  unfold maximumSize
  split_ifs with _ h5 _
  · omega
  · subst n
    exact five h ha
  · omega
  by_cases common : ∃ x ∈ A, ∀ B ∈ F, x ∈ B
  · obtain ⟨x, hx, all⟩ := common
    have bound := degree h ((h.1 A ha).1 hx)
    rw [through, filter_true_of_mem all] at bound
    exact le_max_of_le_right bound
  · push Not at common
    have bound (x) (hx : x ∈ A) : (through F x).card ≤ 3 := by
      obtain ⟨B, hb, xb⟩ := common x hx
      have lim := cut h x B xb 1 (fun C hc xc => h.2 C hc B hb (by rintro rfl; contradiction))
      simpa [(h.1 B hb).2] using lim
    have := bounded h ha 3 bound
    omega

private def triple (i : ℕ) : Finset ℕ := {1, 2 * i, 2 * i + 1}

private lemma star (n : ℕ) : ∃ F, Valid n F ∧ F.card = (n - 1) / 2 := by
  let s := Icc 1 ((n - 1) / 2)
  refine ⟨s.image triple, ⟨?_, ?_⟩, ?_⟩
  · intro A ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨lo, up⟩ := mem_Icc.mp hi
    constructor
    · intro x hx
      simp only [triple, mem_insert, mem_singleton] at hx
      rw [mem_Icc]
      omega
    · unfold triple
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp), card_singleton]
  · intro A ha B hb ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have neq : i ≠ j := fun e => ne (congrArg triple e)
    apply card_eq_one.mpr
    refine ⟨1, ?_⟩
    ext x
    simp only [mem_inter, triple, mem_insert, mem_singleton]
    omega
  · have inj : Set.InjOn triple ↑s := by
      intro i hi j hj e
      have h : 2 * i ∈ triple j := e ▸ (show 2 * i ∈ triple i by simp [triple])
      simp only [triple, mem_insert, mem_singleton] at h
      omega
    rw [card_image_iff.mpr inj, Nat.card_Icc]
    omega

private lemma increase {a b k : ℕ} (le : a ≤ b) (F : Finset (Finset ℕ))
    (h : Valid a F ∧ F.card = k) : ∃ G, Valid b G ∧ G.card = k := by
  refine ⟨F, ⟨?_, h.1.2⟩, h.2⟩
  intro A ha
  refine ⟨?_, (h.1.1 A ha).2⟩
  intro x hx
  obtain ⟨lo, up⟩ := mem_Icc.mp ((h.1.1 A ha).1 hx)
  exact mem_Icc.mpr ⟨lo, up.trans le⟩

public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    (∃ F, Valid n F ∧ F.card = maximumSize n) ∧ ∀ F, Valid n F → F.card ≤ maximumSize n := by
  refine ⟨?_, fun _ h => upper hn h⟩
  unfold maximumSize
  split_ifs with h h5 h6
  · exact increase hn {{1, 2, 3}} (by unfold Valid; decide +kernel)
  · exact increase h5.ge {{1, 2, 3}, {3, 4, 5}} (by unfold Valid; decide +kernel)
  · exact increase h6.ge {{1, 2, 3}, {3, 4, 5}, {1, 5, 6}, {2, 4, 6}}
      (by unfold Valid; decide +kernel)
  rcases le_total 7 ((n - 1) / 2) with big | small
  · rw [max_eq_right big]
    exact star n
  · rw [max_eq_left small]
    exact increase (show 7 ≤ n by omega)
      {{1, 2, 3}, {3, 4, 5}, {1, 5, 6}, {2, 4, 6}, {1, 4, 7}, {2, 5, 7}, {3, 6, 7}}
      (by unfold Valid; decide +kernel)

end Bariz.Turkey.GTST2014.P6
