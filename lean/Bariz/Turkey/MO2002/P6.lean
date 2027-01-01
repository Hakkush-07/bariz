module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Turkey Mathematical Olympiad 2002, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396115p2202307)

## Restatement

Let $n$ be a positive integer. A point $x\in\mathbb R^n$ belongs to $T$
if there is a permutation $\sigma$ of $\{1,\ldots,n\}$ such that
$$
x_{\sigma(i)}-x_{\sigma(i+1)}\ge1\qquad(1\le i<n).
$$
Prove that there is a real number $d$ such that for every $a\in\mathbb R^n$
there are $b,c\in T$ satisfying, for each $i$,
$$
a_i=\frac{b_i+c_i}2,\qquad |a_i-b_i|\le d,\qquad |a_i-c_i|\le d.
$$

## Solution

We may take $d=4n$. Write $b_i=a_i+t_i$ and $c_i=a_i-t_i$ and choose
the $t_i$ one at a time from $0,2,4,\ldots,4n$.

For each index $j$ already treated, at most one choice of $t_i$ gives
$|b_i-b_j|<1$, since consecutive candidates for $b_i$ are two units
apart. Likewise at most one choice gives $|c_i-c_j|<1$. Thus at most
$2(n-1)$ of the $2n+1$ choices are forbidden, so we can always continue.

In each of the resulting points any two coordinates differ by at
least $1$. Sorting the coordinates in decreasing order shows that both
points belong to $T$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2002.P6

open Finset

variable {n : ℕ}

/-- A decreasing ordering with successive gaps of at least one. -/
@[expose] public def InT (x : Fin n → ℝ) :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i.val + 1 = j.val → 1 ≤ x (σ i) - x (σ j)

private lemma sorted {x : Fin n → ℝ} (h : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) : InT x := by
  let σ := Tuple.sortDesc x
  refine ⟨σ, fun i j hij => ?_⟩
  have lt : i < j := by omega
  have le : x (σ j) ≤ x (σ i) := Tuple.antitone_sortDesc x lt.le
  simpa only [abs_of_nonneg (sub_nonneg.mpr le)] using
    h (σ i) (σ j) (σ.injective.ne lt.ne)

private lemma one_forbidden (r : Finset ℕ) (t : ℝ) :
    (r.filter (fun k : ℕ => |2 * (k : ℝ) - t| < 1)).card ≤ 1 := by
  refine card_le_one.mpr fun k hk l hl => ?_
  obtain ⟨hk₁, hk₂⟩ := abs_lt.mp (mem_filter.mp hk).2
  obtain ⟨hl₁, hl₂⟩ := abs_lt.mp (mem_filter.mp hl).2
  have a : k < l + 1 := by exact_mod_cast (show (k : ℝ) < l + 1 by linarith)
  have b : l < k + 1 := by exact_mod_cast (show (l : ℝ) < k + 1 by linarith)
  omega

private lemma choose_shift (s : Finset (Fin n)) (u v : Fin n → ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 4 * n ∧ ∀ j ∈ s, 1 ≤ |d - u j| ∧ 1 ≤ |d - v j| := by
  let r := range (2 * n + 1)
  let bad (j : Fin n) := (r.filter fun k : ℕ => |2 * (k : ℝ) - u j| < 1) ∪
    (r.filter fun k : ℕ => |2 * (k : ℝ) - v j| < 1)
  have bound : (s.biUnion bad).card < r.card := by
    calc
      _ ≤ ∑ j ∈ s, (bad j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ s, 2 := sum_le_sum fun j _ =>
        (card_union_le _ _).trans (Nat.add_le_add (one_forbidden r (u j)) (one_forbidden r (v j)))
      _ < _ := by
        have h : s.card ≤ n := by simpa using card_le_univ s
        simp [r]
        omega
  obtain ⟨k, hk, avoid⟩ := exists_mem_notMem_of_card_lt_card bound
  have small : k ≤ 2 * n := Nat.le_of_lt_succ (mem_range.mp hk)
  have small' : (k : ℝ) ≤ 2 * n := by exact_mod_cast small
  refine ⟨2 * k, by positivity, by linarith, fun j hj => ?_⟩
  have out : k ∉ bad j := fun h => avoid (mem_biUnion.mpr ⟨j, hj, h⟩)
  simpa [bad, hk] using out

private lemma perturb (a : Fin n → ℝ) (s : Finset (Fin n)) :
    ∃ t : Fin n → ℝ, (∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 4 * n) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        1 ≤ |(a i + t i) - (a j + t j)| ∧ 1 ≤ |(a i - t i) - (a j - t j)| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, bound, gap⟩ := ih
    obtain ⟨d, hd, hdn, good⟩ := choose_shift s (fun j => a j + t j - a i)
      (fun j => a i - (a j - t j))
    let t' := Function.update t i d
    have eq (j) (hj : j ∈ s) : t' j = t j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    have last (j) (hj : j ∈ s) :
        1 ≤ |(a i + t' i) - (a j + t' j)| ∧ 1 ≤ |(a i - t' i) - (a j - t' j)| := by
      rw [eq j hj, show t' i = d from Function.update_self _ _ _,
        abs_sub_comm (a i - d), show a i + d - (a j + t j) = d - (a j + t j - a i) by ring,
        show a j - t j - (a i - d) = d - (a i - (a j - t j)) by ring]
      exact good j hj
    refine ⟨t', ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simpa [t'] using And.intro hd hdn
      · rw [eq _ h]
        exact bound _ h
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
      · contradiction
      · exact last _ hk'
      · rw [abs_sub_comm (a j + t' j), abs_sub_comm (a j - t' j)]
        exact last _ hj'
      · rw [eq _ hj', eq _ hk']
        exact gap _ hj' _ hk' hne

public theorem solution (n : ℕ) :
    ∃ d : ℝ, ∀ a : Fin n → ℝ, ∃ b c : Fin n → ℝ, InT b ∧ InT c ∧
      ∀ i, a i = (b i + c i) / 2 ∧ |a i - b i| ≤ d ∧ |a i - c i| ≤ d := by
  refine ⟨4 * n, fun a => ?_⟩
  obtain ⟨t, hb, hg⟩ := perturb a univ
  refine ⟨fun i => a i + t i, fun i => a i - t i,
    sorted (fun i j h => (hg i (mem_univ _) j (mem_univ _) h).1),
    sorted (fun i j h => (hg i (mem_univ _) j (mem_univ _) h).2), fun i => ?_⟩
  obtain ⟨ht, le⟩ := hb i (mem_univ _)
  exact ⟨by ring, by simpa [abs_of_nonneg ht] using le,
    by simpa [abs_of_nonneg ht] using le⟩

end Bariz.Turkey.MO2002.P6
