module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2026, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3765174p37136492)

## Restatement

Real numbers with sum zero are written at the vertices of a regular $n$-gon.
For any two distinct vertices with entries $x,y$, let $S,T$ be the sums of
the entries lying strictly on the two sides of the line through them.
The pair is good if $|x-y|\ge|S-T|$. Find the least possible number
of good pairs.

## Solution

**Answer.** $n-1$.

Fix a step $d$ between $1$ and $n-1$. Let $u_i$ be the sum of the $d$
consecutive entries starting at vertex $i$. For the pair $i,i+d$ we have
$u_i=x+S$ and $u_{i+1}=S+y$. Hence $x-y=u_i-u_{i+1}$ and $S-T=u_i+u_{i+1}$.
Since $(S-T)^2-(x-y)^2=4u_i u_{i+1}$, the pair is good exactly when $u_i u_{i+1}\le0$.

The $u_i$ sum to zero. Either they all vanish or there is a transition out
of the positive entries and another out of the negative entries. In either
case we have at least two good ordered pairs per step. Each unordered pair
is counted twice, so at least $n-1$ pairs are good.

Put $1-n$ at one vertex and $1$ everywhere else. Each $u_i$ is either $d$
or $d-n$, and consecutive sums can differ only when the exceptional vertex
enters or leaves the arc. This attains the bound. $\square$
-/

open Finset

namespace Bariz.Turkey.GTST2026.P2

variable {n : ℕ} [NeZero n]

/-- Sum from i up to, but excluding, i+d in cyclic order. -/
@[expose] public noncomputable def arc (x : ZMod n → ℝ) (i d : ZMod n) :=
  ∑ k ∈ range d.val, x (i + k)

/-- For nonzero d the two open arcs have sums S and T, using the zero total. -/
@[expose] public def Good (x : ZMod n → ℝ) (i d : ZMod n) : Prop :=
  let S := arc x i d - x i
  let T := -arc x i d - x (i + d)
  |x i - x (i + d)| ≥ |S - T|

public noncomputable instance (x : ZMod n → ℝ) (i d : ZMod n) : Decidable (Good x i d) :=
  by unfold Good; dsimp only; infer_instance

/-- The ordered pairs (i,i+d) count each unordered pair in both directions. -/
@[expose] public noncomputable def goodPairs (x : ZMod n → ℝ) : ℕ :=
  (∑ d ∈ univ.erase 0, #{i | Good x i d}) / 2

lemma slide (x : ZMod n → ℝ) (i d : ZMod n) :
    arc x (i + 1) d = arc x i d - x i + x (i + d) := by
  have eq := (sum_range_succ' (fun k => x (i + k)) d.val).symm.trans
    (sum_range_succ (fun k => x (i + k)) d.val)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ZMod.natCast_zmod_val,
    show ∀ k : ℕ, i + (k + 1 : ZMod n) = i + 1 + k by
      intro k; rw [add_comm (k : ZMod n), add_assoc]] at eq
  unfold arc
  linarith

lemma good_iff (x : ZMod n → ℝ) (i d : ZMod n) :
    Good x i d ↔ arc x i d * arc x (i + 1) d ≤ 0 := by
  unfold Good
  dsimp only
  rw [ge_iff_le, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, slide]
  constructor <;> intro h <;> linarith

lemma arc_total (x : ZMod n → ℝ) (h : ∑ i, x i = 0) (d : ZMod n) :
    ∑ i, arc x i d = 0 := by
  unfold arc
  rw [sum_comm]
  exact sum_eq_zero fun k _ => (Equiv.sum_comp (Equiv.addRight (k : ZMod n)) x).trans h

/-- A cyclic list of zero sum that is not identically zero must leave its
positive entries at least once. -/
lemma exit_positive (f : ZMod n → ℝ) (total : ∑ i, f i = 0) (nz : ¬ ∀ i, f i = 0) :
    ∃ i, 0 < f i ∧ f (i + 1) ≤ 0 := by
  have pos : ∃ i, 0 < f i := by
    by_contra! nonpos
    exact nz (fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp total i (mem_univ _))
  obtain ⟨i, hi⟩ := pos
  by_contra! stay
  have steps (k : ℕ) : 0 < f (i + k) := by
    induction k with
    | zero => simpa using hi
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact stay _ ih
  have all (j : ZMod n) : 0 < f j := by simpa using steps (j - i).val
  exact (ne_of_gt (sum_pos' (fun j _ => (all j).le) ⟨i, mem_univ _, hi⟩)) total

lemma two_per_step (x : ZMod n → ℝ) (h : ∑ i, x i = 0) {d : ZMod n} (ne : d ≠ 0) :
    2 ≤ #{i | Good x i d} := by
  let f (i) := arc x i d
  have total : ∑ i, f i = 0 := arc_total x h d
  have mem (i) (hi : f i * f (i + 1) ≤ 0) : i ∈ univ.filter (fun j => Good x j d) :=
    mem_filter.mpr ⟨mem_univ _, (good_iff x i d).mpr hi⟩
  apply one_lt_card_iff.mpr
  by_cases zero : ∀ i, f i = 0
  · exact ⟨d, 0, mem _ (by simp [zero]), mem _ (by simp [zero]), ne⟩
  obtain ⟨i, ip, ie⟩ := exit_positive f total zero
  obtain ⟨j, jn, je⟩ := exit_positive (fun k => -f k) (by simp [total]) (by simpa using zero)
  exact ⟨i, j, mem _ (mul_nonpos_of_nonneg_of_nonpos ip.le ie),
    mem _ (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun e => by rw [e] at ip; linarith⟩

lemma pair_count (x : ZMod n → ℝ) (total : ∑ i, x i = 0) : n - 1 ≤ goodPairs x := by
  have h := sum_le_sum (s := univ.erase (0 : ZMod n))
    (fun d hd => two_per_step x total (mem_erase.mp hd).1)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    Nat.cast_id] at h
  unfold goodPairs
  omega

/-- All vertices carry 1, except for one vertex carrying 1-n. -/
noncomputable def exampleWeights (n : ℕ) (i : ZMod n) : ℝ :=
  1 - if i = 0 then (n : ℝ) else 0

lemma balanced (n : ℕ) [NeZero n] : ∑ i, exampleWeights n i = 0 := by
  simp [exampleWeights, sum_sub_distrib, ZMod.card]

lemma arc_ne (i d : ZMod n) (ne : d ≠ 0) : arc (exampleWeights n) i d ≠ 0 := by
  let s := (range d.val).filter fun k : ℕ => i + (k : ZMod n) = 0
  have eq : arc (exampleWeights n) i d = d.val - (s.card : ℝ) * n := by
    unfold arc exampleWeights s
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_range, mul_one]
  rw [eq, sub_ne_zero]
  have lt : (d.val : ℝ) < n := by exact_mod_cast d.val_lt
  rcases Nat.eq_zero_or_pos s.card with empty | nonempty
  · have pos : (0 : ℝ) < d.val := by exact_mod_cast ZMod.val_pos.mpr ne
    rw [empty, Nat.cast_zero, zero_mul]
    exact pos.ne'
  · have one : (1 : ℝ) ≤ s.card := by exact_mod_cast nonempty
    exact (lt.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) one)).ne

lemma at_most_two {d : ZMod n} (ne : d ≠ 0) : #{i | Good (exampleWeights n) i d} ≤ 2 := by
  have sub : univ.filter (fun i => Good (exampleWeights n) i d) ⊆ {0, -d} := by
    intro i hi
    by_contra outside
    simp only [mem_insert, mem_singleton, not_or] at outside
    have hi' : i + d ≠ 0 := fun h => outside.2 (eq_neg_of_add_eq_zero_left h)
    have h := (good_iff _ _ _).mp (mem_filter.mp hi).2
    have e : exampleWeights n i = exampleWeights n (i + d) := by
      simp [exampleWeights, outside.1, hi']
    rw [slide, e, sub_add_cancel] at h
    exact (mul_self_pos.mpr (arc_ne i d ne)).not_ge h
  exact (card_le_card sub).trans (card_le_two)

public theorem solution (n : ℕ) [NeZero n] :
    IsLeast {k | ∃ x : ZMod n → ℝ, ∑ i, x i = 0 ∧ goodPairs x = k} (n - 1) := by
  refine ⟨⟨exampleWeights n, balanced n, le_antisymm ?_ (pair_count _ (balanced n))⟩, ?_⟩
  · have h := sum_le_sum (s := univ.erase (0 : ZMod n))
      (fun d hd => at_most_two (mem_erase.mp hd).1)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    Nat.cast_id] at h
    unfold goodPairs
    omega
  · rintro _ ⟨x, h, rfl⟩
    exact pair_count x h

end Bariz.Turkey.GTST2026.P2
