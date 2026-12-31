module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Turkey Mathematical Olympiad 2021, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2751589p24027897)

## Restatement

In a school of $2021$ students, each student has exactly $k$ friends.
No three students are pairwise friends. Find the maximum possible $k$.

## Solution

**Answer.** $808$.

We show that $5k\le2n$ whenever the number $n$ of students is odd.
Suppose otherwise. Write $N(x)$ for the set of friends of $x$. If $x,y$
have a common friend $z$, then $N(x)\cup N(y)$ is disjoint from $N(z)$.
Hence
$$
|N(x)\cap N(y)|\ge 2k-(n-k)=3k-n>k/2.
$$

Fix a student $x$ and put in group $A$ all students who have a common
friend with $x$, including $x$ itself. Put the others in $B$. For any
two friends $u,v$, the sets $N(u),N(v)$ are disjoint. They cannot both
meet $N(x)$, since each would take more than half of it. Nor can they
both miss $N(x)$, since $3k>n$. Thus every friendship joins the two
groups. Counting these friendships gives $k|A|=k|B|$, impossible for odd $n$.

For equality in the resulting bound $k\le808$, arrange five groups of
$$404,\quad405,\quad405,\quad404,\quad403$$
students around a circle. Make all students in consecutive groups friends,
except for a perfect matching between the two groups of size $405$.
Each student has exactly $808$ friends, and no three groups are pairwise
consecutive. $\square$
-/

namespace Bariz.Turkey.MO2021.P6

open Finset

public structure School {α : Type} [DecidableEq α] (U : Finset α) (k : ℕ) where
  friends : α → Finset α
  noSelf : ∀ x ∈ U, x ∉ friends x
  within : ∀ x ∈ U, friends x ⊆ U
  symmetric : ∀ x ∈ U, ∀ y ∈ U, y ∈ friends x → x ∈ friends y
  regular : ∀ x ∈ U, (friends x).card = k
  triangleFree : ∀ x ∈ U, ∀ y ∈ friends x, Disjoint (friends x) (friends y)

@[expose] public def Possible (n k : ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (U : Finset α), U.card = n ∧ Nonempty (School U k)

namespace School

variable {α : Type} [DecidableEq α] {U : Finset α} {k : ℕ} (S : School U k)
local notation "N" => S.friends
include S

/-- Two students having a common friend must share more than half their friends. -/
lemma overlap (big : 2 * U.card < 5 * k) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (h : ¬ Disjoint (N x) (N y)) : k < 2 * (N x ∩ N y).card := by
  obtain ⟨z, zx, zy⟩ := not_disjoint_iff.mp h
  have hz := S.within x hx zx
  have dis : Disjoint (N x ∪ N y) (N z) :=
    disjoint_union_left.mpr ⟨S.triangleFree x hx z zx, S.triangleFree y hy z zy⟩
  have le := card_le_card (union_subset
    (union_subset (S.within x hx) (S.within y hy)) (S.within z hz))
  rw [card_union_of_disjoint dis, S.regular z hz] at le
  have count := card_union_add_card_inter (N x) (N y)
  rw [S.regular x hx, S.regular y hy] at count
  omega

lemma opposite (big : 2 * U.card < 5 * k) {x u v : α}
    (hx : x ∈ U) (hu : u ∈ U) (hv : v ∈ N u) :
    Disjoint (N x) (N v) ↔ ¬ Disjoint (N x) (N u) := by
  have vu := S.within u hu hv
  have dis := S.triangleFree u hu v hv
  constructor
  · intro a b
    have h := card_le_card (union_subset (S.within x hx)
      (union_subset (S.within u hu) (S.within v vu)))
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨b, a⟩), card_union_of_disjoint dis,
      S.regular x hx, S.regular u hu, S.regular v vu] at h
    omega
  · intro a
    by_contra b
    have d : Disjoint (N x ∩ N u) (N x ∩ N v) :=
      dis.mono inter_subset_right inter_subset_right
    have h := card_le_card (show (N x ∩ N u) ∪ (N x ∩ N v) ⊆ N x from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint d, S.regular x hx] at h
    have first := S.overlap big hx hu a
    have := S.overlap big hx vu b
    omega

private lemma count {A B : Finset α} (sub : A ⊆ U) (cross : ∀ u ∈ A, N u ⊆ B) :
    ∑ u ∈ A, ∑ v ∈ B, (if v ∈ N u then 1 else 0 : ℕ) = A.card * k := by
  calc
    _ = ∑ _u ∈ A, k := by
      refine sum_congr rfl fun u hu => ?_
      rw [sum_ite_mem, inter_eq_right.mpr (cross u hu)]
      simp [S.regular u (sub hu)]
    _ = _ := by simp

public theorem upper (odd : U.card % 2 = 1) : 5 * k ≤ 2 * U.card := by
  by_contra! big
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
  let A := U.filter (fun u => ¬ Disjoint (N x) (N u))
  let B := U \ A
  have a : A ⊆ U := filter_subset _ _
  have b : B ⊆ U := sdiff_subset
  have ab : ∀ u ∈ A, N u ⊆ B := by
    intro u hu v hv
    have d := (S.opposite big hx (a hu) hv).mpr (mem_filter.mp hu).2
    exact mem_sdiff.mpr ⟨S.within u (a hu) hv, fun e => (mem_filter.mp e).2 d⟩
  have ba : ∀ u ∈ B, N u ⊆ A := by
    intro u hu v hv
    have d : Disjoint (N x) (N u) := by
      by_contra e
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨b hu, e⟩)
    exact mem_filter.mpr ⟨S.within u (b hu) hv, fun e =>
      (S.opposite big hx (b hu) hv).mp e d⟩
  have same : A.card * k = B.card * k := by
    rw [← S.count a ab, ← S.count b ba, sum_comm]
    refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
    have e : v ∈ N u ↔ u ∈ N v :=
      ⟨S.symmetric u (a hu) v (b hv), S.symmetric v (b hv) u (a hu)⟩
    simp only [e]
  have eq := Nat.eq_of_mul_eq_mul_right (show 0 < k by omega) same
  have size : B.card + A.card = U.card := card_sdiff_add_card_eq_card a
  omega

end School

/-! ### Five consecutive groups, with one matching removed -/

private abbrev Student := Fin 5 × ℕ

private def size (i : Fin 5) : ℕ :=
  if i = 4 then 403 else if i = 1 ∨ i = 2 then 405 else 404

private def group (i : Fin 5) : Finset Student := {i} ×ˢ range (size i)

private def pupils := univ.biUnion group

private lemma member (x : Student) : x ∈ pupils ↔ x.2 < size x.1 := by
  simp only [pupils, mem_biUnion, mem_univ, group, mem_product, mem_singleton, mem_range,
    true_and, exists_eq_left']

private lemma disjoint {i j : Fin 5} (h : i ≠ j) : Disjoint (group i) (group j) := by
  rw [group, group, disjoint_product]
  exact Or.inl (by simpa using h)

private lemma total : pupils.card = 2021 := by
  have h : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint group :=
    fun _ _ _ _ ne => disjoint ne
  rw [pupils, card_biUnion h]
  simp only [group, card_product, card_singleton, one_mul, card_range]
  decide +kernel

private def nextTo (i j : Fin 5) := j = i - 1 ∨ j = i + 1

private def matched (i j : Fin 5) := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

private def neighbours (x : Student) : Finset Student :=
  let all := group (x.1 - 1) ∪ group (x.1 + 1)
  if x.1 = 1 then all.erase (2, x.2) else
  if x.1 = 2 then all.erase (1, x.2) else all

private lemma edge (x y : Student) : y ∈ neighbours x ↔
    y ∈ pupils ∧ nextTo x.1 y.1 ∧ (matched x.1 y.1 → y.2 ≠ x.2) := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  rw [member]
  simp only [neighbours, group, nextTo, matched]
  split_ifs <;> grind

private lemma degree (x : Student) (hx : x ∈ pupils) : (neighbours x).card = 808 := by
  obtain ⟨i, j⟩ := x
  have bound : j < size i := (member _).mp hx
  let all := group (i - 1) ∪ group (i + 1)
  have ne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  have card : all.card = size (i - 1) + size (i + 1) := by
    rw [card_union_of_disjoint (disjoint ne)]
    simp [group]
  change (if i = 1 then all.erase (2, j) else
    if i = 2 then all.erase (1, j) else all).card = 808
  split
  · next h =>
      have mem : (2, j) ∈ all := mem_union_right _ (by
        subst i
        exact mem_product.mpr ⟨mem_singleton.mpr rfl, mem_range.mpr bound⟩)
      rw [card_erase_of_mem mem, card, h]
      decide
  · split
    · next h =>
        have mem : (1, j) ∈ all := mem_union_left _ (by
          subst i
          exact mem_product.mpr ⟨mem_singleton.mpr rfl, mem_range.mpr bound⟩)
        rw [card_erase_of_mem mem, card, h]
        decide
    · next h₁ h₂ =>
        have e : ∀ i : Fin 5, i ≠ 1 → i ≠ 2 → size (i - 1) + size (i + 1) = 808 := by decide
        exact card.trans (e i h₁ h₂)

private def exampleSchool : School pupils 808 where
  friends := neighbours
  noSelf x _ h := by
    have ne : ∀ i : Fin 5, ¬ nextTo i i := by unfold nextTo; decide
    exact ne x.1 ((edge _ _).mp h).2.1
  within x _ := fun y hy => ((edge _ _).mp hy).1
  symmetric x hx y _ hy := by
    obtain ⟨_, adj, e⟩ := (edge _ _).mp hy
    have sym : ∀ i j, nextTo i j → nextTo j i := by unfold nextTo; decide
    have flip : ∀ i j, matched i j → matched j i := by unfold matched; decide
    exact (edge _ _).mpr ⟨hx, sym _ _ adj, fun h => (e (flip _ _ h)).symm⟩
  regular := degree
  triangleFree x _ y hy := by
    have tri : ∀ i j k, nextTo i j → nextTo i k → ¬nextTo j k := by unfold nextTo; decide
    exact disjoint_left.mpr fun z hz h =>
      tri _ _ _ ((edge _ _).mp hy).2.1 ((edge _ _).mp hz).2.1 ((edge _ _).mp h).2.1

public theorem solution : IsGreatest {k | Possible 2021 k} 808 := by
  refine ⟨⟨Student, inferInstance, pupils, total, ⟨exampleSchool⟩⟩, ?_⟩
  rintro k ⟨α, inst, U, n, ⟨S⟩⟩
  have := S.upper (by omega)
  omega

end Bariz.Turkey.MO2021.P6
