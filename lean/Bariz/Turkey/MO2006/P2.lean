module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2006, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h127274p722416)

## Restatement

A school has $2006$ students and $14$ teachers, and each student knows at
least one teacher. Find the greatest real number $t$ such that there must
be a student and a teacher who know each other and satisfy
$$
\frac{\text{number of students the teacher knows}}
{\text{number of teachers the student knows}}\ge t.
$$

## Solution

**Answer.** $2006/14$.

Give each student one unit to divide equally among the teachers they know.
Some teacher receives at least $2006/14$ units. If this teacher knows $d$
students, one of them must contribute at least $2006/(14d)$ units. If
that student knows $s$ teachers, this means $1/s\ge2006/(14d)$, as desired.

When every student knows every teacher, all the ratios equal $2006/14$.
$\square$
-/

namespace Bariz.Turkey.MO2006.P2

open Finset

variable {m n : ℕ}

@[expose] public def Guaranteed (m n : ℕ) (t : ℝ) :=
  ∀ f : Fin m → Finset (Fin n), (∀ i, (f i).Nonempty) →
    ∃ i, ∃ j ∈ f i, t ≤ ((univ.filter fun k => j ∈ f k).card : ℝ) / (f i).card

public theorem maximum (hm : 0 < m) (hn : 0 < n) :
    IsGreatest {t | Guaranteed m n t} ((m : ℝ) / n) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro f hf
    let w (i : Fin m) (j : Fin n) := if j ∈ f i then 1 / ((f i).card : ℝ) else 0
    have row (i) : ∑ j, w i j = 1 := by
      unfold w
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      have := card_pos.mpr (hf i)
      field_simp
    have rich : ∃ j, (m : ℝ) / n ≤ ∑ i, w i j := by
      by_contra! h
      have bad := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
      rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)] at bad
      simp [row] at bad
    obtain ⟨j, hj⟩ := rich
    let S := univ.filter fun i => j ∈ f i
    change (m : ℝ) / n ≤ ∑ i, if j ∈ f i then 1 / ((f i).card : ℝ) else 0 at hj
    rw [← sum_filter] at hj
    have ne : S.Nonempty := by
      by_contra! h
      change S = ∅ at h
      change (m : ℝ) / n ≤ ∑ i ∈ S, 1 / ((f i).card : ℝ) at hj
      rw [h, sum_empty] at hj
      exact (not_le.mpr (by positivity)) hj
    obtain ⟨i, hi, largest⟩ := exists_max_image S (fun i => 1 / ((f i).card : ℝ)) ne
    refine ⟨i, j, (mem_filter.mp hi).2, le_trans hj ?_⟩
    have bound := sum_le_sum (s := S) (fun a h => largest a h)
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at bound
    exact bound
  · intro t ht
    obtain ⟨i, j, _, h⟩ := ht (fun _ => univ) (fun _ => univ_nonempty)
    simpa using h

public theorem solution : IsGreatest {t | Guaranteed 2006 14 t} (2006 / 14) := by
  simpa using maximum (m := 2006) (n := 14) (by decide) (by decide)

end Bariz.Turkey.MO2006.P2
