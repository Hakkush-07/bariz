module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Turkey JBMO Team Selection Test 2026, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822401p37946493)

## Restatement

Let $T$ be the sum of $33$ real numbers in $[0,1]$. Suppose that every
list of $33$ such numbers with sum $T$ can be split into two groups
whose sums are at most $5$ and $15$, respectively.
Find the greatest possible value of $T$.

## Solution

**Answer.** $\dfrac{115}{6}$.

We prove the same result for any list of length at least $23$.

Suppose $T\le 115/6$. Choose as many entries as possible with sum at most $5$.
If the remaining sum exceeds $15$, then the chosen sum is less than $25/6$.
Every remaining entry must exceed $5/6$, or we could add it. There are at
least five such entries. Use any five of them as the first group instead.
Their sum lies between $25/6$ and $5$, so the rest sum to at most $15$.

Conversely, any possible total must be at most $20$ to fit in the two groups.
For $115/6<T\le 20$, take $23$ copies of $T/23$ and fill the other positions
with zeros. Each positive entry exceeds $5/6$, so the two groups can hold
at most $5$ and $17$ of them, respectively. $\square$
-/

open Finset

namespace Bariz.Turkey.JTST2026.P4

variable {n : ℕ} {T : ℝ}

@[expose] public def Entries (x : Fin n → ℝ) (T : ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = T

@[expose] public def Split (x : Fin n → ℝ) : Prop :=
  ∃ s : Finset (Fin n), ∑ i ∈ s, x i ≤ 5 ∧ ∑ i ∈ sᶜ, x i ≤ 15

/-- T must itself occur as a sum of the prescribed entries. -/
@[expose] public def Works (n : ℕ) (T : ℝ) : Prop :=
  (∃ x : Fin n → ℝ, Entries x T) ∧ ∀ x : Fin n → ℝ, Entries x T → Split x

/-- Take a group with as many entries as possible subject to the first capacity. -/
lemma pack (x : Fin n → ℝ) (upper : ∀ i, x i ≤ 1) (total : ∑ i, x i ≤ 115 / 6) :
    Split x := by
  let choices := (univ : Finset (Fin n)).powerset.filter fun s : Finset (Fin n) => ∑ i ∈ s, x i ≤ 5
  have empty : ∅ ∈ choices := by simp [choices]
  obtain ⟨s, hs, best⟩ := exists_max_image choices card ⟨_, empty⟩
  have cap := (mem_filter.mp hs).2
  by_cases small : ∑ i ∈ sᶜ, x i ≤ 15
  · exact ⟨s, cap, small⟩
  have low : ∑ i ∈ s, x i < 25 / 6 := by linarith [sum_add_sum_compl s x]
  have heavy (i) (hi : i ∈ sᶜ) : 5 / 6 < x i := by
    have ne := mem_compl.mp hi
    by_contra! le
    have ok : insert i s ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      by rw [sum_insert ne]; linarith⟩
    have := best _ ok
    rw [card_insert_of_notMem ne] at this
    omega
  have many : 5 ≤ #sᶜ := by
    have h := sum_le_card_nsmul sᶜ x 1 (fun i _ => upper i)
    rw [nsmul_eq_mul, mul_one] at h
    exact_mod_cast (by linarith : (5 : ℝ) ≤ #sᶜ)
  obtain ⟨t, ht, size⟩ := exists_subset_card_eq many
  refine ⟨t, ?_, ?_⟩
  · simpa [size] using sum_le_card_nsmul t x 1 (fun i _ => upper i)
  · have gt := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < #t))
      (fun i hi => heavy i (ht hi))
    rw [sum_const, size, nsmul_eq_mul] at gt
    linarith [sum_add_sum_compl t x]

/-- Put the whole total on 23 equal entries. -/
lemma uniform (hn : 23 ≤ n) (lo : 0 ≤ T) (hi : T ≤ 23) :
    ∃ x : Fin n → ℝ, Entries x T ∧ ∀ s : Finset (Fin n),
      ∃ k : ℕ, k ≤ 23 ∧ ∑ i ∈ s, x i = k * (T / 23) := by
  obtain ⟨u, _, hu⟩ := exists_subset_card_eq (by simpa using hn : 23 ≤ #(univ : Finset (Fin n)))
  let x (i : Fin n) := if i ∈ u then T / 23 else 0
  refine ⟨x, ⟨fun i => ?_, ?_⟩, fun s => ?_⟩
  · unfold x
    split <;> constructor <;> linarith
  · simp [x, hu]
    linarith
  · refine ⟨#(s ∩ u), ?_, ?_⟩
    · rw [← hu]
      exact card_le_card inter_subset_right
    · simp [x, nsmul_eq_mul]

lemma upper_bound (hn : 23 ≤ n) (h : Works n T) : T ≤ 115 / 6 := by
  by_contra! gt
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨s, a, b⟩ := h.2 x hx
  have hi : T ≤ 23 := by linarith [sum_add_sum_compl s x, hx.2]
  obtain ⟨y, hy, counts⟩ := uniform hn (by linarith : 0 ≤ T) hi
  obtain ⟨u, cap, rest⟩ := h.2 y hy
  obtain ⟨k, _, hk⟩ := counts u
  have total := (sum_add_sum_compl u y).trans hy.2
  rcases le_or_gt k 5 with le | lt
  · have h₅ : (k : ℝ) ≤ 5 := by exact_mod_cast le
    nlinarith
  · have h₆ : (6 : ℝ) ≤ k := by exact_mod_cast lt
    nlinarith

public theorem threshold (hn : 23 ≤ n) : IsGreatest {T | Works n T} (115 / 6) := by
  obtain ⟨x, hx, _⟩ := uniform hn (by norm_num : (0 : ℝ) ≤ 115 / 6) (by norm_num)
  exact ⟨⟨⟨x, hx⟩, fun y hy => pack y (fun i => (hy.1 i).2) hy.2.le⟩,
    fun _ h => upper_bound hn h⟩

public theorem solution : IsGreatest {T | Works 33 T} (115 / 6) :=
  threshold (by decide)

end Bariz.Turkey.JTST2026.P4
