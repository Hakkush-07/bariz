module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2024, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279916p30201663)

## Restatement

Let $a_1,\ldots,a_n$ be real numbers, with indices taken cyclically. Put
$b_i=a_i+\max(a_{i+1},a_{i+2})$. Find the least constant $\lambda$ such that
$$
\lambda\sum_{i=1}^n(a_i-a_{i+1})^{2024}\ge
\sum_{i=1}^n(b_i-b_{i+1})^{2024}
$$
for all positive integers $n$ and all choices of $a_1,\ldots,a_n$.

## Solution

**Answer.** $2^{2024}$.

We prove that the answer is $2^p$ for every positive even integer $p$.
Put $d_i=a_i-a_{i+1}$, $u_i=\max(d_i,0)$ and $v_i=\min(d_i,0)$. Then
$$
b_i-b_{i+1}=d_i+u_{i+1}+v_{i+2}.
$$
Indeed, subtract $a_{i+2}$ from each of the two maxima. As $u_{i+1}$ and
$v_{i+2}$ have opposite signs or one of them vanishes, we have
$$
(u_{i+1}+v_{i+2})^p\le u_{i+1}^p+v_{i+2}^p.
$$
By convexity,
$$
(b_i-b_{i+1})^p\le 2^{p-1}(d_i^p+u_{i+1}^p+v_{i+2}^p).
$$
Summing cyclically and using $u_i^p+v_i^p=d_i^p$ proves the desired bound.

For sharpness take the cyclic list $0,1,\ldots,m-1,m,m-1,\ldots,1$.
All $2m$ differences have absolute value $1$. On each slope, the first $m-2$
differences of the new list have absolute value $2$. Thus
$2m\lambda\ge 2(m-2)2^p$ for every $m\ge 2$. Letting $m$ tend to infinity
gives $\lambda\ge 2^p$. $\square$
-/

namespace Bariz.Turkey.TST2024.P6

open Finset
noncomputable section

@[expose] public def step (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  a i + max (a (i + 1)) (a (i + 2))

@[expose] public def diff (a : ℕ → ℝ) (i : ℕ) : ℝ := a i - a (i + 1)

@[expose] public def energy (p n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, diff a i ^ p

/-- Only three entries of the next period are used, starting at index zero. -/
@[expose] public def Works (p : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : ℕ → ℝ, (∀ i ≤ 2, a (n + i) = a i) →
    energy p n (step a) ≤ c * energy p n a

variable {p n : ℕ} {a : ℕ → ℝ}

lemma split_diff (a : ℕ → ℝ) (i : ℕ) :
    diff (step a) i = diff a i +
      (max (diff a (i + 1)) 0 + min (diff a (i + 2)) 0) := by
  unfold diff step
  simp only [Nat.add_assoc]
  simp only [show 1 + 1 = 2 by rfl, show 1 + 2 = 3 by rfl]
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma parts (hp : 0 < p) (d : ℝ) : max d 0 ^ p + min d 0 ^ p = d ^ p := by
  rcases le_total d 0 with h | h <;> simp [h, zero_pow hp.ne']

lemma opposite (even : Even p) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    (x + y) ^ p ≤ x ^ p + y ^ p := by
  rcases le_total 0 (x + y) with h | h
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ h (by linarith : x + y ≤ x) p)
      (even.pow_nonneg _)
  · exact le_add_of_nonneg_of_le (even.pow_nonneg _)
      (even.pow_le_pow_of_nonpos h (by linarith : y ≤ x + y))

lemma shift (f : ℕ → ℝ) (h : f n = f 0) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ range n, f i := by
  apply add_right_cancel (b := f 0)
  rw [← sum_range_succ', ← h, sum_range_succ]

lemma cyclic (wrap : ∀ i ≤ 2, a (n + i) = a i) (f : ℝ → ℝ) :
    (∑ i ∈ range n, f (diff a (i + 1))) = ∑ i ∈ range n, f (diff a i) ∧
    (∑ i ∈ range n, f (diff a (i + 2))) = ∑ i ∈ range n, f (diff a i) := by
  have h₀ : diff a n = diff a 0 := by
    unfold diff
    rw [show a n = a 0 from wrap 0 (by decide), wrap 1 (by decide)]
  have h₁ : diff a (n + 1) = diff a 1 := by
    unfold diff
    rw [wrap 1 (by decide), show n + 1 + 1 = n + 2 from rfl, wrap 2 (by decide)]
  have e := shift (n := n) (fun i => f (diff a i)) (congrArg f h₀)
  exact ⟨e, (shift (n := n) (fun i => f (diff a (i + 1))) (congrArg f h₁)).trans e⟩

lemma upper (hp : 0 < p) (even : Even p) : Works p (2 ^ p) := by
  intro n _ a wrap
  unfold energy
  calc
    _ ≤ ∑ i ∈ range n, 2 ^ (p - 1) * (diff a i ^ p +
        (max (diff a (i + 1)) 0 ^ p + min (diff a (i + 2)) 0 ^ p)) := by
      refine sum_le_sum fun i _ => ?_
      rw [split_diff]
      exact even.add_pow_le.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (opposite even (le_max_right _ _) (min_le_right _ _))) (by positivity))
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib,
        (cyclic wrap (fun x => max x 0 ^ p)).1, (cyclic wrap (fun x => min x 0 ^ p)).2,
        ← sum_add_distrib]
      simp only [parts hp, ← two_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]

/-- Rise for m steps and fall for m steps. Continue the rising slope after the join. -/
def ramp (m i : ℕ) : ℝ :=
  if i ≤ m then i else if i ≤ m + m then (m : ℝ) + m - i else (i : ℝ) - m - m

variable {m : ℕ}

lemma wrap_ramp (hm : 2 ≤ m) : ∀ i ≤ 2, ramp m (m + m + i) = ramp m i := by
  intro i hi
  simp only [ramp, ite_eq_right (by omega : ¬m + m + i ≤ m), ite_eq_left (by omega : i ≤ m)]
  split
  · obtain rfl : i = 0 := by omega
    push_cast
    ring
  · push_cast
    ring

lemma rise {i : ℕ} (hi : i < m) : diff (ramp m) i = -1 := by
  simp only [diff, ramp, ite_eq_left hi.le, ite_eq_left (show i + 1 ≤ m from hi),
    Nat.cast_add, Nat.cast_one]
  ring

lemma fall {i : ℕ} (hi : i < m) : diff (ramp m) (m + i) = 1 := by
  unfold diff ramp
  split_ifs <;> try omega
  · obtain rfl : i = 0 := by omega
    push_cast
    ring
  · push_cast
    ring

lemma ramp_energy (even : Even p) : energy p (m + m) (ramp m) = 2 * (m : ℝ) := by
  rw [energy, sum_range_add]
  have e₁ (i) (hi : i ∈ range m) : diff (ramp m) i ^ p = 1 := by
    rw [rise (mem_range.mp hi), even.neg_pow, one_pow]
  have e₂ (i) (hi : i ∈ range m) : diff (ramp m) (m + i) ^ p = 1 := by
    rw [fall (mem_range.mp hi), one_pow]
  rw [sum_congr rfl e₁, sum_congr rfl e₂]
  simp [two_mul]

lemma ramp_lower (hm : 2 ≤ m) (even : Even p) :
    2 * ((m : ℝ) - 2) * 2 ^ p ≤ energy p (m + m) (step (ramp m)) := by
  let f (i : ℕ) := diff (step (ramp m)) i ^ p
  have part (j : ℕ) (hj : j = 0 ∨ j = m) :
      ((m : ℝ) - 2) * 2 ^ p ≤ ∑ i ∈ range m, f (j + i) := by
    calc
      _ = ∑ _i ∈ range (m - 2), (2 : ℝ) ^ p := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_ofNat]
      _ = ∑ i ∈ range (m - 2), f (j + i) := by
        refine sum_congr rfl fun i hi => ?_
        have h := mem_range.mp hi
        unfold f
        rw [split_diff]
        rcases hj with rfl | rfl
        · rw [zero_add, rise (by omega), rise (by omega), rise (by omega)]
          norm_num
          rw [even.neg_pow]
        · rw [add_assoc, add_assoc, fall (by omega), fall (by omega), fall (by omega)]
          norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun _ _ _ => even.pow_nonneg _)
  rw [energy, sum_range_add, two_mul, add_mul]
  refine add_le_add ?_ (part m (Or.inr rfl))
  simpa only [zero_add] using part 0 (Or.inl rfl)

public theorem even_power (hp : 0 < p) (even : Even p) :
    IsLeast {c | Works p c} (2 ^ p) := by
  refine ⟨upper hp even, ?_⟩
  intro c hc
  by_contra! small
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (2 : ℝ) ^ p / (2 ^ p - c))
  have gap := (div_lt_iff₀ (sub_pos.mpr small)).mp hk
  let m := k + 2
  have hm : 2 ≤ m := by omega
  have bound := (ramp_lower hm even).trans
    (hc (m + m) (by omega) (ramp m) (wrap_ramp hm))
  rw [ramp_energy even] at bound
  have : (m : ℝ) = k + (2 : ℝ) := by unfold m; push_cast; rfl
  rw [this] at bound
  linarith

public theorem solution : IsLeast {c | Works 2024 c} (2 ^ 2024) :=
  even_power (by decide) ⟨1012, rfl⟩

end

end Bariz.Turkey.TST2024.P6
