module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2001, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434858p2453901)

## Restatement

There are $n$ identical cakes, each of which can be cut at most once.
Show that the number of positive integers $k$ for which the cakes can be
shared equally among $k$ people is $n+d(n)$, where $d(n)$ is the number
of positive divisors of $n$.

## Solution

Place the cakes side by side. Give each cake length $k$, so each person
is to receive length $n$. Mark the multiples of $n$ along the row.
If $k\le n$, a cake contains at most one mark in its interior, as desired.

The same works for $k=n+d$ whenever $d\mid n$. Indeed, both ends of a cake
and all marks are multiples of $d$. Two interior marks would require
length at least $d+n+d>k$.

Conversely suppose $k>n$. Start with one person. As long as a cake is
shared by someone in our group and someone outside, add that other person.
Each step brings at least one more whole cake into the group, since a
cake is shared by at most two people.

In the end, if we have $s$ people and $t$ cakes, then $s\le t+1$ and
$sn=tk$. Since $k>n$, we get $s>t$, hence $s=t+1$ and $n=t(k-n)$.
Thus the additional possibilities correspond precisely to the positive
divisors of $n$. $\square$
-/

namespace Bariz.Turkey.MO2001.P3

open Finset

/-- Entry (i,j) gives the amount of cake i eaten by person j, in units
in which a whole cake has size k. -/
public def Possible (n k : ℕ) : Prop :=
  0 < k ∧ ∃ a : ℕ → ℕ → ℝ,
    (∀ i ∈ range n, ∀ j ∈ range k, 0 ≤ a i j) ∧
    (∀ i ∈ range n, ∑ j ∈ range k, a i j = k) ∧
    (∀ j ∈ range k, ∑ i ∈ range n, a i j = n) ∧
    ∀ i ∈ range n, #((range k).filter fun j => 0 < a i j) ≤ 2

variable {n k : ℕ}

-- The amount of the interval [x,y] lying to the left of t.
private noncomputable def left (x y t : ℕ) : ℝ := ↑(min y t) - ↑(min x t)

private lemma grows {x y s t : ℕ} (h : x ≤ y) (e : s ≤ t) :
    left x y s ≤ left x y t := by
  unfold left
  have e' : (↑(min y s) : ℝ) + ↑(min x t) ≤ ↑(min y t) + ↑(min x s) := by
    exact_mod_cast (show min y s + min x t ≤ min y t + min x s by omega)
  linarith

private lemma interior {x y s t : ℕ} (hx : x ≤ y) (h : left x y s < left x y t) :
    x < t ∧ s < y := by
  unfold left at h
  have e : (↑(min y s) : ℝ) + ↑(min x t) < ↑(min y t) + ↑(min x s) := by linarith
  have : min y s + min x t < min y t + min x s := by exact_mod_cast e
  omega

private lemma spacing (good : k ≤ n ∨ ∃ d, d ∣ n ∧ k = n + d)
    {i j l : ℕ} (low : i * k < (j + 1) * n) (high : l * n < (i + 1) * k) : l ≤ j + 1 := by
  by_contra! h
  have gap : (j + 1) * n + n ≤ l * n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at high
  rcases good with le | ⟨d, hd, eq⟩
  · omega
  have dk : d ∣ k := eq.symm ▸ dvd_add hd (dvd_refl d)
  have step : i * k + d ≤ (j + 1) * n := by
    have dv := Nat.dvd_sub (dvd_mul_of_dvd_right hd (j + 1)) (dvd_mul_of_dvd_right dk i)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt low) dv
    omega
  omega

private lemma arrange (hk : 0 < k) (good : k ≤ n ∨ ∃ d, d ∣ n ∧ k = n + d) :
    Possible n k := by
  let a (i j : ℕ) :=
    left (i * k) ((i + 1) * k) ((j + 1) * n) - left (i * k) ((i + 1) * k) (j * n)
  refine ⟨hk, a, ?_, ?_, ?_, ?_⟩
  · intro i _ j _
    exact sub_nonneg.mpr (grows (Nat.mul_le_mul_right _ (Nat.le_succ i))
      (Nat.mul_le_mul_right _ (Nat.le_succ j)))
  · intro i hi
    have h := Nat.mul_le_mul_right k (mem_range.mp hi)
    rw [Nat.mul_comm n k] at h
    have e := (Nat.mul_le_mul_right k (Nat.le_succ i)).trans h
    unfold a
    rw [sum_range_sub (fun j => left (i * k) ((i + 1) * k) (j * n))]
    unfold left
    rw [min_eq_left h, min_eq_left e]
    simp [Nat.succ_mul]
  · intro j hj
    have h := Nat.mul_le_mul_right n (mem_range.mp hj)
    rw [Nat.mul_comm k n] at h
    have e := (Nat.mul_le_mul_right n (Nat.le_succ j)).trans h
    unfold a left
    rw [sum_sub_distrib, sum_range_sub (fun i => (↑(min (i * k) ((j + 1) * n)) : ℝ)),
      sum_range_sub (fun i => (↑(min (i * k) (j * n)) : ℝ))]
    rw [min_eq_right h, min_eq_right e]
    simp [Nat.succ_mul]
  · intro i _
    let S := (range k).filter fun j => 0 < a i j
    have ends (j : ℕ) (hj : j ∈ S) :=
      interior (Nat.mul_le_mul_right k (Nat.le_succ i)) (sub_pos.mp (mem_filter.mp hj).2)
    by_contra! many
    obtain ⟨u, hu, v, hv, w, hw, uv, uw, vw⟩ := two_lt_card.mp many
    have near (x) (hx : x ∈ S) (y) (hy : y ∈ S) := spacing good (ends x hx).1 (ends y hy).2
    have := near u hu v hv
    have := near v hv u hu
    have := near v hv w hw
    have := near w hw v hv
    have := near u hu w hw
    have := near w hw u hu
    omega

/-- Grow a group until it shares no cake with anybody else. -/
private lemma necessary (hn : 0 < n) (big : n < k) (h : Possible n k) :
    k - n ∣ n := by
  classical
  obtain ⟨hk, a, pos, rows, cols, cuts⟩ := h
  let inside (X : Finset ℕ) := (range n).filter fun i => ∀ j ∈ range k, 0 < a i j → j ∈ X
  let groups := (range k).powerset.filter fun X => #X ≤ #(inside X) + 1
  have start : {0} ∈ groups := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr hk)), by simp⟩
  obtain ⟨X, hx, best⟩ := groups.exists_max_image card ⟨_, start⟩
  have nonempty : 0 < #X := (card_singleton 0).symm.le.trans (best _ start)
  obtain ⟨sub, count⟩ := mem_filter.mp hx
  have xs := mem_powerset.mp sub
  have closed (i) (hi : i ∈ range n) (j) (hj : j ∈ X) (e : 0 < a i j) : i ∈ inside X := by
    by_contra out
    have : ¬∀ w ∈ range k, 0 < a i w → w ∈ X := fun p => out (mem_filter.mpr ⟨hi, p⟩)
    push Not at this
    obtain ⟨w, hw, ew, diff⟩ := this
    have inc : insert i (inside X) ⊆ inside (insert w X) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | m
      · refine mem_filter.mpr ⟨hi, ?_⟩
        intro v hv ev
        by_cases eq : v = w
        · exact mem_insert.mpr (.inl eq)
        by_cases eq' : v = j
        · exact mem_insert_of_mem (eq' ▸ hj)
        exact ((cuts u hi).not_gt (two_lt_card.mpr ⟨v, mem_filter.mpr ⟨hv, ev⟩,
          w, mem_filter.mpr ⟨hw, ew⟩, j, mem_filter.mpr ⟨xs hj, e⟩, eq, eq',
          fun h => diff (h ▸ hj)⟩)).elim
      · obtain ⟨m, all⟩ := mem_filter.mp m
        exact mem_filter.mpr ⟨m, fun v hv ev => mem_insert_of_mem (all v hv ev)⟩
    have step := card_le_card inc
    rw [card_insert_of_notMem out] at step
    exact (card_lt_card (ssubset_insert diff)).not_ge (best (insert w X) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hw xs), by rw [card_insert_of_notMem diff]; omega⟩))
  have total : (#X : ℝ) * n = (↑(#(inside X)) : ℝ) * k := calc
    _ = ∑ j ∈ X, ∑ i ∈ range n, a i j := by
      rw [sum_congr rfl (fun j hj => cols j (xs hj))]
      simp
    _ = ∑ i ∈ inside X, ∑ j ∈ X, a i j := by
      rw [sum_comm]
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi out
      exact sum_eq_zero fun j hj => le_antisymm
        (le_of_not_gt fun e => out (closed i hi j hj e)) (pos i hi j (xs hj))
    _ = ∑ i ∈ inside X, (k : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨m, all⟩ := mem_filter.mp hi
      rw [← rows i m]
      exact sum_subset xs fun j hj out => le_antisymm
        (le_of_not_gt fun e => out (all j hj e)) (pos i m j hj)
    _ = _ := by simp
  have eq : #X * n = #(inside X) * k := by exact_mod_cast total
  have lt : #(inside X) < #X := by
    by_contra! le
    exact (Nat.mul_lt_mul_of_pos_left big nonempty).not_ge
      ((Nat.mul_le_mul_right k le).trans_eq eq.symm)
  rw [show #X = #(inside X) + 1 by omega, Nat.succ_mul] at eq
  exact ⟨#(inside X), by rw [Nat.mul_comm, Nat.mul_sub]; omega⟩

public theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ K : Finset ℕ, (∀ k, k ∈ K ↔ Possible n k) ∧ #K = n + #n.divisors := by
  let extra := n.divisors.image (n + ·)
  refine ⟨Icc 1 n ∪ extra, ?_, ?_⟩
  · intro k
    rw [mem_union, mem_Icc]
    constructor
    · rintro (⟨hk, le⟩ | h)
      · exact arrange hk (.inl le)
      obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      exact arrange (by omega) (.inr ⟨d, (Nat.mem_divisors.mp hd).1, rfl⟩)
    · intro h
      by_cases le : k ≤ n
      · exact .inl ⟨h.1, le⟩
      exact .inr (mem_image.mpr ⟨k - n,
        Nat.mem_divisors.mpr ⟨necessary hn (by omega) h, hn.ne'⟩, by omega⟩)
  · have dis : Disjoint (Icc 1 n) extra := by
      refine disjoint_left.mpr fun k hk m => ?_
      obtain ⟨d, hd, rfl⟩ := mem_image.mp m
      exact (mem_Icc.mp hk).2.not_gt (Nat.lt_add_of_pos_right (Nat.pos_of_mem_divisors hd))
    unfold extra at *
    rw [card_union_of_disjoint dis, Nat.card_Icc, card_image_of_injective _ (add_right_injective n)]
    omega

end Bariz.Turkey.MO2001.P3
