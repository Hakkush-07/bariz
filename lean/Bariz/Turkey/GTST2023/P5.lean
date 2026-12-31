module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card

/-!
# Turkey EGMO Team Selection Test 2023, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3038054p27346152)

## Restatement

For each integer $\ell$ from $1$ to $99$, a school has a student with
exactly $\ell$ friends. No three students are pairwise friends.
What is the smallest possible number of students in the school?

## Solution

**Answer.** $149$.

More generally, replace $99$ by $k$ and put $m=\lceil k/2\rceil$.
Choose a student with $k$ friends and let $F$ be the set of these friends.
Write $r$ for the number of students outside $F$. No two members of $F$
are friends, so each has at most $r$ friends. Thus all degrees from $r+1$
to $k$ must occur among the $r$ students outside $F$. This gives $2r\ge k$,
so there are at least $k+m$ students.

Conversely, put $m$ students on the left and $k$ on the right, numbering
each side from $1$. Let the $i$th student on the left be friends with
the first $k-m+i$ students on the right and take no other friendships.
There is no triangle. The degrees on the left are $k-m+1,\ldots,k$, and
the last $m$ students on the right have degrees $m,m-1,\ldots,1$.
As $m\ge k-m$, all required degrees occur. $\square$
-/

namespace Bariz.Turkey.GTST2023.P5

open Finset

public structure School (n : ℕ) where
  friends : Fin n → Finset (Fin n)
  noSelf : ∀ x, x ∉ friends x
  symmetric : ∀ x y, y ∈ friends x → x ∈ friends y
  noTriangle : ∀ x y, y ∈ friends x → Disjoint (friends x) (friends y)

variable {n k m : ℕ}

@[expose] public def School.covers (S : School n) (k : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ k → ∃ i, (S.friends i).card = d

private lemma lower (hk : 0 < k) (S : School n) (h : S.covers k) :
    k + (k + 1) / 2 ≤ n := by
  obtain ⟨i, hi⟩ := h k hk le_rfl
  let R := (S.friends i)ᶜ
  have size : R.card = n - k := by
    unfold R
    rw [card_compl, Fintype.card_fin, hi]
  have sub : Icc (R.card + 1) k ⊆ R.image (fun j => (S.friends j).card) := by
    intro d hd
    obtain ⟨lo, up⟩ := mem_Icc.mp hd
    obtain ⟨j, hj⟩ := h d (by omega) up
    refine mem_image.mpr ⟨j, mem_compl.mpr (fun e => ?_), hj⟩
    have small : S.friends j ⊆ R := fun _ hx =>
      mem_compl.mpr (fun hy => disjoint_left.mp (S.noTriangle i j e) hy hx)
    have := card_le_card small
    omega
  have bound := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc] at bound
  omega

/-- Left students have labels below m. Right students have labels m through m+k-1. -/
private def friends (m k : ℕ) (hk : 0 < k) (i : Fin (m + k)) : Finset (Fin (m + k)) :=
  if hi : i.val < m then Icc ⟨m, by omega⟩ ⟨k + i.val, by omega⟩
  else Ico ⟨i.val - k, by omega⟩ ⟨m, by omega⟩

private lemma adjacent (hk : 0 < k) (i j : Fin (m + k)) :
    j ∈ friends m k hk i ↔
      (i.val < m ∧ m ≤ j.val ∧ j.val ≤ k + i.val) ∨
      (j.val < m ∧ m ≤ i.val ∧ i.val ≤ k + j.val) := by
  unfold friends
  split <;> simp only [mem_Icc, mem_Ico, Fin.le_def, Fin.lt_def] <;> omega

private def exampleSchool (m k : ℕ) (hk : 0 < k) : School (m + k) where
  friends := friends m k hk
  noSelf i := by rw [adjacent]; omega
  symmetric i j := by rw [adjacent, adjacent]; omega
  noTriangle i j := by
    rw [adjacent, disjoint_left]
    intro h t
    rw [adjacent, adjacent]
    omega

private lemma covers (hk : 0 < k) (hm : m = (k + 1) / 2) :
    (exampleSchool m k hk).covers k := by
  intro d hd le
  by_cases h : d ≤ m
  · refine ⟨⟨m + k - d, by omega⟩, ?_⟩
    simp only [exampleSchool, friends, dite_eq_right (show ¬m + k - d < m by omega), Fin.card_Ico]
    omega
  · refine ⟨⟨d + m - (k + 1), by omega⟩, ?_⟩
    simp only [exampleSchool, friends, dite_eq_left (show d + m - (k + 1) < m by omega),
      Fin.card_Icc]
    omega

public theorem minimum (k : ℕ) (hk : 0 < k) :
    IsLeast {n | ∃ S : School n, S.covers k} (k + (k + 1) / 2) := by
  constructor
  · rw [Nat.add_comm k]
    exact ⟨_, covers hk rfl⟩
  · rintro n ⟨S, h⟩
    exact lower hk S h

public theorem solution : IsLeast {n | ∃ S : School n, S.covers 99} 149 :=
  minimum 99 (by decide)

end Bariz.Turkey.GTST2023.P5
