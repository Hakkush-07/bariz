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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2026, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3765167p37136444)

## Restatement

Let $x_1,\ldots,x_{1001}$ be real numbers in $[0,1]$, with indices taken
cyclically. Find the maximum of
$$
\sum_{i=1}^{1001} x_i-\sum_{i=1}^{1001} x_i x_{i+1}
-\sum_{i=1}^{1001} x_i x_{i+2}.
$$

## Solution

**Answer.** $333$.

For any cycle of length $n\ge3$ the maximum is $\lfloor n/3\rfloor$.
The expression is affine in each variable separately, so moving one variable
to a suitable endpoint never decreases it. Repeat until all entries are binary.

A summand $x_i(1-x_{i+1}-x_{i+2})$ can be positive only at the start of
a block $100$, when it equals one. Such blocks are disjoint, giving the bound.
For equality, repeat the block $100$ exactly $\lfloor n/3\rfloor$ times and fill the
remaining positions with zeros. This
gives $333$ for the original problem. $\square$
-/

open Finset Function

namespace Bariz.Turkey.GTST2026.P4

variable {n : ℕ} [NeZero n]

@[expose] public noncomputable def score (x : ZMod n → ℝ) : ℝ :=
  ∑ i, (x i - x i * x (i + 1) - x i * x (i + 2))

/-- With all other entries fixed, the score is affine in a single coordinate. -/
lemma interpolate (hn : 3 ≤ n) (x : ZMod n → ℝ) (i : ZMod n) :
    score x = (1 - x i) * score (update x i 0) + x i * score (update x i 1) := by
  have step (k : ℕ) (hk : 1 ≤ k) (lt : k < n) : i + (k : ZMod n) ≠ i := by
    intro e
    have z : (k : ZMod n) = 0 := add_left_cancel (e.trans (add_zero i).symm)
    exact lt.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k n).mp z))
  have first : i + 1 ≠ i := by simpa using step 1 (by decide) (by omega)
  have second : i + 2 ≠ i := by simpa using step 2 (by decide) (by omega)
  unfold score
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp only [update_self, update_of_ne first, update_of_ne second]
    ring
  · by_cases f : j + 1 = i <;> by_cases g : j + 2 = i <;>
      simp only [update_of_ne e, update_apply, f, g, ↓reduceIte] <;> ring

/-- Only a 1 followed by two zeros can contribute positively. -/
noncomputable def hit (x : ZMod n → ℝ) (i : ZMod n) : ℕ :=
  if x i = 1 ∧ x (i + 1) = 0 ∧ x (i + 2) = 0 then 1 else 0

omit [NeZero n] in
lemma separated (x : ZMod n → ℝ) (i : ZMod n) :
    hit x i + hit x (i + 1) + hit x (i + 2) ≤ 1 := by
  simp only [hit, add_assoc, one_add_one_eq_two]
  split_ifs <;> grind

lemma binary_bound (x : ZMod n → ℝ) (h : ∀ i, x i = 0 ∨ x i = 1) :
    score x ≤ ↑(n / 3) := by
  have bound := sum_le_sum (s := univ) (fun i _ => separated x i)
  have shift (k : ZMod n) : ∑ i, hit x (i + k) = ∑ i, hit x i :=
    Equiv.sum_comp (Equiv.addRight k) (hit x)
  rw [sum_add_distrib, sum_add_distrib, shift, shift, sum_const, card_univ,
    ZMod.card, smul_eq_mul, mul_one] at bound
  have count : ∑ i, hit x i ≤ n / 3 := by omega
  refine le_trans ?_ (Nat.cast_le.mpr count)
  rw [Nat.cast_sum]
  unfold score
  refine sum_le_sum fun i _ => ?_
  rcases h i with e | e <;> rcases h (i + 1) with f | f <;> rcases h (i + 2) with g | g <;>
    norm_num [hit, e, f, g]

/-- Round all entries in s, using the binary bound once none remain. -/
lemma bound (hn : 3 ≤ n) (s : Finset (ZMod n)) (x : ZMod n → ℝ)
    (box : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (fixed : ∀ i ∉ s, x i = 0 ∨ x i = 1) : score x ≤ ↑(n / 3) := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact binary_bound x fun i => fixed i (notMem_empty i)
  | @insert i s _ ih =>
    have endpoint (a : ℝ) (ha : a = 0 ∨ a = 1) : score (update x i a) ≤ ↑(n / 3) := by
      apply ih
      · intro j
        by_cases e : j = i
        · subst j
          rcases ha with rfl | rfl <;> simp
        · rw [update_of_ne e]
          exact box j
      · intro j hj
        by_cases e : j = i
        · subst j
          rw [update_self]
          exact ha
        · rw [update_of_ne e]
          exact fixed j (by simp [e, hj])
    rw [interpolate hn x i]
    have h₀ := mul_le_mul_of_nonneg_left (endpoint 0 (.inl rfl)) (sub_nonneg.mpr (box i).2)
    have h₁ := mul_le_mul_of_nonneg_left (endpoint 1 (.inr rfl)) (box i).1
    linarith

/-- Put ones in positions 2,5,8,... in zero-based indexing. -/
noncomputable def pattern (n : ℕ) (i : ZMod n) : ℝ := if i.val % 3 = 2 then 1 else 0

lemma after_one (hn : 3 ≤ n) (i : ZMod n) (hi : i.val % 3 = 2)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) : pattern n (i + k) = 0 := by
  unfold pattern
  rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : k < n)]
  apply ite_eq_right
  have lt := ZMod.val_lt i
  by_cases h : i.val + k < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + k),
      Nat.mod_eq_of_lt (by omega : i.val + k - n < n)]
    omega

lemma attained (hn : 3 ≤ n) : ↑(n / 3) ≤ score (pattern n) := by
  have val (j : Fin (n / 3)) : ((↑(3 * j.val + 2) : ZMod n)).val = 3 * j.val + 2 :=
    ZMod.val_natCast_of_lt (by omega)
  have count : n / 3 ≤ #{i : ZMod n | i.val % 3 = 2} := by
    rw [← Fintype.card_fin (n / 3), ← card_univ]
    apply card_le_card_of_injOn (fun j : Fin (n / 3) => ((3 * j.val + 2 : ℕ) : ZMod n))
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _, by rw [val]; omega⟩
    · intro i _ j _ e
      have he := congrArg ZMod.val e
      rw [val, val] at he
      exact Fin.ext (by omega)
  refine le_trans (Nat.cast_le.mpr count) ?_
  rw [← sum_boole]
  unfold score
  refine sum_le_sum fun i _ => ?_
  by_cases e : i.val % 3 = 2
  · have h₁ : pattern n (i + 1) = 0 := by simpa using after_one hn i e 1 le_rfl (by decide)
    have h₂ : pattern n (i + 2) = 0 := by simpa using after_one hn i e 2 (by decide) le_rfl
    rw [h₁, h₂]
    simp [pattern, e]
  · simp [pattern, e]

public theorem maximum (hn : 3 ≤ n) :
    IsGreatest {v | ∃ x : ZMod n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ score x = v}
      ↑(n / 3) := by
  have upper (x : ZMod n → ℝ) (h : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
      score x ≤ ↑(n / 3) := bound hn univ x h (by simp)
  have box (i : ZMod n) : pattern n i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold pattern
    split <;> simp
  exact ⟨⟨pattern n, box, le_antisymm (upper _ box) (attained hn)⟩,
    by rintro _ ⟨x, h, rfl⟩; exact upper x h⟩

public theorem solution :
    IsGreatest {v | ∃ x : ZMod 1001 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ score x = v}
      333 := by
  simpa using maximum (n := 1001) (by decide)

end Bariz.Turkey.GTST2026.P4
