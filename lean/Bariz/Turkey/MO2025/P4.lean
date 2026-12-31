module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2025, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3733852p36709947)

## Restatement

Let $a_1,\ldots,a_{2025}$ be real numbers. For each $1\le i<j\le 2025$,
write $1-|a_i-a_j|$ on the first board and $|a_i+a_j|-1$ on the second.
Find all such $2025$-tuples for which the two boards contain the same
numbers with the same multiplicities.

## Solution

**Answer.** All entries are $1$ or $-1$ except possibly one, which may be anywhere in
$[-1,1]$.

We give the proof for any $n\ge5$ in place of $2025$.

Each board lies in $[-1,1]$ since the first is bounded above by $1$ and the
second below by $-1$. Thus $|a_i\pm a_j|\le 2$, so $|a_i|+|a_j|\le 2$.
Also $|x+y|+|x-y|=2\max(|x|,|y|)$. Equality of the sums on the two boards
therefore says that the average of the pairwise maxima of $|a_i|$ is $1$.

If $|a_k|=1+d$ with $d>0$, every other absolute value is at most $1-d$.
Only $n-1$ pairs contain $k$, fewer than half of all pairs, so the average
would be less than $1$. Hence all absolute values are at most $1$ and every
pairwise maximum must equal $1$. Conversely, this last condition makes the
boards agree pair by pair. $\square$
-/

open Finset

namespace Bariz.Turkey.MO2025.P4

variable {n : ℕ} {a : Fin n → ℝ}

@[expose] public def pairs (n : ℕ) : Finset (Fin n × Fin n) := {p | p.1 < p.2}

@[expose] public def first (a : Fin n → ℝ) (p : Fin n × Fin n) := 1 - |a p.1 - a p.2|

@[expose] public def second (a : Fin n → ℝ) (p : Fin n × Fin n) := |a p.1 + a p.2| - 1

/-- Multisets record multiplicities but forget the order of the entries. -/
@[expose] public def Agree (a : Fin n → ℝ) : Prop :=
  (pairs n).val.map (first a) = (pairs n).val.map (second a)

lemma pair_bound (h : Agree a) {i j : Fin n} (hij : i ≠ j) : |a i| + |a j| ≤ 2 := by
  wlog lt : i < j generalizing i j
  · rw [add_comm]
    exact this hij.symm (lt_of_le_of_ne (le_of_not_gt lt) hij.symm)
  have p : (i,j) ∈ (pairs n).val := mem_filter.mpr ⟨mem_univ _, lt⟩
  have u : first a (i,j) ∈ (pairs n).val.map (first a) := Multiset.mem_map.mpr ⟨_, p, rfl⟩
  have v : second a (i,j) ∈ (pairs n).val.map (second a) := Multiset.mem_map.mpr ⟨_, p, rfl⟩
  unfold Agree at h
  rw [h] at u
  rw [← h] at v
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp u
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp v
  simp only [first, second] at hx hy
  have sum : |a i + a j| ≤ 2 := by linarith [abs_nonneg (a y.1 - a y.2)]
  have dif : |a i - a j| ≤ 2 := by linarith [abs_nonneg (a x.1 + a x.2)]
  rw [abs_le] at sum dif
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, max_le_iff]
  simp only [add_max, max_le_iff]
  constructor <;> constructor <;> linarith

lemma abs_identity (x y : ℝ) : |x - y| + |x + y| = 2 * max |x| |y| := by
  wlog h : |y| ≤ |x| generalizing x y
  · rw [abs_sub_comm, add_comm x, max_comm]
    exact this y x (le_of_not_ge h)
  rw [max_eq_left h]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le] at h
    rw [abs_of_nonneg (show 0 ≤ x - y by linarith), abs_of_nonneg (show 0 ≤ x + y by linarith),
      abs_of_nonneg hx]
    ring
  · rw [abs_of_nonpos hx, abs_le] at h
    rw [abs_of_nonpos (show x - y ≤ 0 by linarith), abs_of_nonpos (show x + y ≤ 0 by linarith),
      abs_of_nonpos hx]
    ring

def largest (a : Fin n → ℝ) (p : Fin n × Fin n) := max |a p.1| |a p.2|

lemma average (h : Agree a) : ∑ p ∈ pairs n, largest a p = ∑ _p ∈ pairs n, (1 : ℝ) := by
  have sums : ∑ p ∈ pairs n, first a p = ∑ p ∈ pairs n, second a p := by
    rw [sum_eq_multiset_sum, sum_eq_multiset_sum, show _ = _ from h]
  have eq (p : Fin n × Fin n) :
      2 * largest a p = 2 * 1 + second a p - first a p := by
    unfold largest first second
    linarith [abs_identity (a p.1) (a p.2)]
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  simp_rw [mul_sum, eq, sum_sub_distrib, sum_add_distrib, sums, add_sub_cancel_right]

/-- Fewer than half the pairs contain a given index k. -/
lemma minority (hn : 5 ≤ n) (k : Fin n) :
    2 * #{p ∈ pairs n | p.1 = k ∨ p.2 = k} < #(pairs n) := by
  have bound : #{p ∈ pairs n | p.1 = k ∨ p.2 = k} ≤ #(univ.erase k) := by
    apply card_le_card_of_injOn (fun p => if p.1 = k then p.2 else p.1)
    · intro p hp
      simp only [SetLike.mem_coe, mem_filter, pairs, mem_univ, mem_erase] at hp ⊢
      grind
    · intro p hp q hq e
      simp only [SetLike.mem_coe, mem_filter, pairs, mem_univ] at hp hq
      grind
  rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at bound
  rw [pairs, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]
  unfold pairs at bound
  have := Nat.mul_le_mul_right (n - 1) hn
  omega

lemma bounded (hn : 5 ≤ n) (h : Agree a) (k : Fin n) : |a k| ≤ 1 := by
  by_contra! gt
  let d := |a k| - 1
  have pos : 0 < d := sub_pos.mpr gt
  have small (i : Fin n) (ne : i ≠ k) : |a i| ≤ 1 - d := by
    unfold d
    linarith [pair_bound h ne]
  have bound (p : Fin n × Fin n) :
      largest a p ≤ 1 - d + (if p.1 = k ∨ p.2 = k then 2 * d else 0) := by
    have each (i : Fin n) : |a i| ≤ 1 - d + 2 * d := by
      by_cases e : i = k
      · rw [e]; unfold d; linarith
      · linarith [small i e]
    split_ifs with hp
    · exact max_le (each _) (each _)
    · rw [add_zero]
      exact max_le (small _ (fun e => hp (.inl e))) (small _ (fun e => hp (.inr e)))
  have le := sum_le_sum (s := pairs n) fun p _ => bound p
  rw [average h, sum_add_distrib, ← sum_filter, sum_const, sum_const, sum_const] at le
  simp only [nsmul_eq_mul] at le
  have few : 2 * (#{p ∈ pairs n | p.1 = k ∨ p.2 = k} : ℝ) < #(pairs n) := by
    exact_mod_cast minority hn k
  linarith [mul_lt_mul_of_pos_right few pos]

/-- Each absolute value is at most one and at most one can be strictly smaller. -/
public theorem classification (hn : 5 ≤ n) (a : Fin n → ℝ) :
    Agree a ↔ (∀ i, |a i| ≤ 1) ∧ ∀ i j, i ≠ j → |a i| = 1 ∨ |a j| = 1 := by
  constructor
  · intro h
    have ub := bounded hn h
    have all := (sum_eq_sum_iff_of_le (s := pairs n) (f := largest a) (g := fun _ => 1)
      (fun p _ => max_le (ub p.1) (ub p.2))).mp (average h)
    refine ⟨ub, ?_⟩
    intro i j ne
    wlog lt : i < j generalizing i j
    · exact (this j i ne.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)).symm
    have e := all (i,j) (mem_filter.mpr ⟨mem_univ _, lt⟩)
    exact (max_choice |a i| |a j|).imp (fun eq => eq.symm.trans e) (fun eq => eq.symm.trans e)
  · rintro ⟨ub, one⟩
    apply Multiset.map_congr rfl
    intro p hp
    have lt : p.1 < p.2 := (mem_filter.mp hp).2
    have mx : max |a p.1| |a p.2| = 1 := by
      rcases one _ _ lt.ne with e | e
      · rw [e, max_eq_left (ub _)]
      · rw [e, max_eq_right (ub _)]
    unfold first second
    linarith [abs_identity (a p.1) (a p.2)]

public theorem solution (a : Fin 2025 → ℝ) :
    Agree a ↔ (∀ i, |a i| ≤ 1) ∧ ∀ i j, i ≠ j → |a i| = 1 ∨ |a j| = 1 :=
  classification (by decide) a

end Bariz.Turkey.MO2025.P4
