module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Turkey Team Selection Test 1992, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396509p2204948)

## Restatement

There are $n$ boxes numbered $1,\ldots,n$ and $m\ge n$ identical
balls. At first only box $1$ is open. After each ball is put in an open
box, the next box is opened, until all boxes are open. Then the remaining
balls can be put in any boxes. How many different final distributions
are possible?

## Solution

The answer is
$$
\binom{m+n-1}{n-1}-\binom{m+n-1}{m+1}.
$$
Indeed, the first $i$ boxes must contain at least $i$ balls for each
$i<n$. This suffices too, since we can distribute the balls in order
of increasing box number.

Write $S(n,m)$ for the count. If the last box is empty we have
$S(n-1,m)$ choices. If it is nonempty, taking one ball out of it
gives $S(n,m-1)$ choices. So
$$
S(n,m)=S(n-1,m)+S(n,m-1)\qquad(m\ge n-1,\ n\ge2).
$$
Now $S(1,m)=1$ and $S(n,n-2)=0$ for $n\ge2$. The claimed formula
satisfies both initial conditions and the recurrence by Pascal's
identity. $\square$

## Formalization

We store the occupancies in reverse order. With $n+1$ boxes the
first $n$ must hold some $k$ between $n$ and $m$, and the last
box then holds $m-k$.
-/

namespace Bariz.Turkey.TST1992.P5

open Finset

/-- The last box is listed first. The parameter n counts boxes after the first. -/
@[expose] public def distributions : ℕ → ℕ → Finset (List ℕ)
  | 0, m => {[m]}
  | n + 1, m =>
    ((range (m + 1)).filter (fun k => n + 1 ≤ k)).biUnion fun k =>
      (distributions n k).image (List.cons (m - k))

private lemma count (n m : ℕ) :
    #(distributions (n + 1) m) =
    ∑ k ∈ range (m + 1), if n + 1 ≤ k then #(distributions n k) else 0 := by
  rw [distributions, ← sum_filter, card_biUnion]
  · exact sum_congr rfl fun k _ => card_image_of_injective _ List.cons_injective
  · intro i hi j hj ne
    have a := mem_range.mp (mem_filter.mp hi).1
    have b := mem_range.mp (mem_filter.mp hj).1
    refine disjoint_left.mpr fun x h g => ?_
    obtain ⟨L, _, rfl⟩ := mem_image.mp h
    obtain ⟨K, _, eq⟩ := mem_image.mp g
    have := (List.cons.inj eq).1
    omega

private lemma edge (n m : ℕ) (h : m ≤ n) : #(distributions (n + 1) m) = 0 := by
  rw [count]
  exact sum_eq_zero fun k hk => ite_eq_right (by have := mem_range.mp hk; omega)

private lemma recurrence (n m : ℕ) (h : n ≤ m) :
    #(distributions (n + 1) (m + 1)) =
      #(distributions (n + 1) m) + #(distributions n (m + 1)) := by
  rw [count, count, sum_range_succ, ite_eq_left (Nat.succ_le_succ h)]

private lemma ballot (n m : ℕ) (enough : n ≤ m + 1) :
    #(distributions n m) + (m + n).choose (m + 1) = (m + n).choose n := by
  induction n generalizing m with
  | zero => simp [distributions]
  | succ n ih =>
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst n
      rw [edge _ _ le_rfl]
      simp
    | succ m step =>
      by_cases equal : m + 1 = n
      · subst n
        rw [edge _ _ le_rfl, zero_add]
      have h := ih (m + 1) (by omega)
      have e := step (by omega)
      rw [recurrence n m (by omega), Nat.add_succ (m + 1) n, Nat.choose_succ_succ,
        Nat.choose_succ_succ (m + 1 + n) n]
      simp only [Nat.succ_eq_add_one] at e ⊢
      rw [show m + (n + 1) = m + 1 + n by omega] at e
      omega

public theorem solution (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    #(distributions (n - 1) m) =
      (m + n - 1).choose (n - 1) - (m + n - 1).choose (m + 1) := by
  have h := ballot (n - 1) m (by omega)
  rw [show m + n - 1 = m + (n - 1) by omega]
  omega

end Bariz.Turkey.TST1992.P5
