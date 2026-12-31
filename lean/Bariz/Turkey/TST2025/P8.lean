module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2025, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529905p34307590)

## Restatement

Let $a_1,a_2,\ldots$ be positive real numbers and $s$ a positive integer. Set
$$
f_n(0)=\frac{a_1+\cdots+a_n}{n},\qquad
f_n(k)=\frac{a_{k+1}+\cdots+a_n}{n-k}-\frac{a_1+\cdots+a_k}{k}
\quad(0<k<n).
$$
Suppose $a_{n+1}=\max_{0\le k<n} f_n(k)$ for every $n\ge s$.
Prove that the sequence is eventually constant.

## Solution

Write $b_n$ for the mean of the first $n$ terms and set $b_0=0$.
We show that the intervals $[b_n,a_{n+1}]$ are nested for $n\ge s$,
and that one of them consists of a single point.

Since $a_{n+1}\ge f_n(0)=b_n$, adding $a_{n+1}$ can only raise the mean.
For the other endpoint, observe that $(n-k)f_n(k)=n(b_n-b_k)$. Hence
$$
(n+1-k)f_{n+1}(k)=(n-k)f_n(k)+a_{n+1}-b_k
\le (n+1-k)a_{n+1}.
$$
For $k=n$ the first term on the right is zero, so the same bound applies.
Taking the maximum gives $a_{n+2}\le a_{n+1}$.

Now put $d_n=b_n/n$ for $n>0$. The same identity gives
$$
f_n(k)\le b_n \iff k b_n\le n b_k \iff d_n\le d_k \qquad (0<k<n).
$$
Thus whenever $n\ge s$ and $d_n$ is at most every earlier value,
$a_{n+1}=b_n$ and all later terms must equal $b_n$.

To see when this happens, choose any integer $N\ge s$ with
$a_{s+1}/N\le d_k$ for every $1\le k<s$. Such an $N$ exists because the
finitely many $d_1,\ldots,d_s$ are positive. Choose $m$ minimizing $d_i$
over $s\le i\le N$. For $1\le k<s$, nesting gives
$$
d_m\le d_N=\frac{b_N}{N}\le\frac{a_{s+1}}{N}\le d_k.
$$
So $d_m$ is a minimum over all indices up to $m$. The interval at $m$
is a single point, and every term from $N+1$ onward equals $b_N$. $\square$
-/

open Finset

namespace Bariz.Turkey.TST2025.P8

noncomputable section

/-- The mean of the first n terms, with the convention that the empty mean is zero. -/
@[expose] public def mean (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Ioc 0 n, a i) / n

@[expose] public def f (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then mean a n
  else (∑ i ∈ Ioc k n, a i) / ((n : ℝ) - k) - mean a k

/-- The maximum is attained at some k < n and bounds all the candidates. -/
@[expose] public def Recurrence (a : ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ n ≥ s, IsGreatest {x | ∃ k < n, f a n k = x} (a (n + 1))

variable {a : ℕ → ℝ} {s n k m N : ℕ}

lemma mean_pos (ha : ∀ i, 0 < i → 0 < a i) (hn : 0 < n) : 0 < mean a n :=
  div_pos (sum_pos (fun i hi => ha i (mem_Ioc.mp hi).1) (nonempty_Ioc.mpr hn))
    (Nat.cast_pos.mpr hn)

lemma mean_nonneg (ha : ∀ i, 0 < i → 0 < a i) (k : ℕ) : 0 ≤ mean a k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [mean]
  · exact (mean_pos ha hk).le

lemma sum_eq_mean (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, a i = n * mean a n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact (mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne').symm

lemma mean_succ (a : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * mean a (n + 1) = n * mean a n + a (n + 1) := by
  rw [← Nat.cast_add_one, ← sum_eq_mean, ← sum_eq_mean, sum_Ioc_succ_top (Nat.zero_le n)]

/-- The weighted formula also holds at k = n, where both sides vanish. -/
lemma weighted_f (a : ℕ → ℝ) (hkn : k ≤ n) :
    ((n : ℝ) - k) * f a n k = n * (mean a n - mean a k) := by
  rcases hkn.eq_or_lt with rfl | lt
  · simp
  by_cases hk : k = 0
  · simp [hk, f, mean]
  have pos : (0 : ℝ) < n - k := sub_pos.mpr (by exact_mod_cast lt)
  have split := sum_Ioc_consecutive a (Nat.zero_le k) lt.le
  rw [sum_eq_mean, sum_eq_mean] at split
  rw [f, ite_eq_right hk, mul_sub, mul_div_cancel₀ _ pos.ne']
  linarith only [split]

/-- The ordinary mean is at least the value at k precisely when the mean
divided by the index is no larger at n than at k. -/
lemma comparison (a : ℕ → ℝ) (hk : 0 < k) (hkn : k < n) :
    f a n k ≤ mean a n ↔ mean a n / n ≤ mean a k / k := by
  have pos : (0 : ℝ) < n - k := sub_pos.mpr (by exact_mod_cast hkn)
  rw [← mul_le_mul_iff_right₀ pos, weighted_f a hkn.le,
    div_le_div_iff₀ (Nat.cast_pos.mpr (hk.trans hkn)) (Nat.cast_pos.mpr hk)]
  constructor <;> intro h <;> linarith only [h]

/-- Appending a term updates every weighted candidate by the new term
minus the mean of the first k terms. -/
lemma weighted_succ (a : ℕ → ℝ) (hkn : k ≤ n) :
    ((n : ℝ) + 1 - k) * f a (n + 1) k =
      ((n : ℝ) - k) * f a n k + a (n + 1) - mean a k := by
  rw [← Nat.cast_add_one, weighted_f a (Nat.le_succ_of_le hkn), weighted_f a hkn,
    Nat.cast_add_one]
  linarith only [mean_succ a n]

namespace Recurrence

variable (h : Recurrence a s)
include h

lemma mean_le (hs : 0 < s) (hn : s ≤ n) : mean a n ≤ a (n + 1) :=
  (h n hn).2 ⟨0, hs.trans_le hn, by simp [f]⟩

/-- A maximizing split for the next step cannot improve on the current maximum. -/
lemma next_le (ha : ∀ i, 0 < i → 0 < a i) (hn : s ≤ n) : a (n + 2) ≤ a (n + 1) := by
  obtain ⟨k, hk, eq⟩ := (h (n + 1) (Nat.le_succ_of_le hn)).1
  have bound : ((n : ℝ) - k) * f a n k ≤ ((n : ℝ) - k) * a (n + 1) := by
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
    · simp
    · exact mul_le_mul_of_nonneg_left ((h n hn).2 ⟨k, lt, rfl⟩)
        (sub_nonneg.mpr (by exact_mod_cast lt.le))
  have pos : (0 : ℝ) < (n : ℝ) + 1 - k := sub_pos.mpr (by exact_mod_cast hk)
  rw [← eq, ← mul_le_mul_iff_right₀ pos, weighted_succ a (Nat.le_of_lt_succ hk)]
  linarith only [bound, mean_nonneg ha k]

/-- The intervals from the running mean to the next term are nested. -/
lemma nested (hs : 0 < s) (ha : ∀ i, 0 < i → 0 < a i) (hn : s ≤ n) (hm : n ≤ m) :
    mean a n ≤ mean a m ∧ a (m + 1) ≤ a (n + 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ m hm ih =>
    have step := h.mean_le hs (hn.trans hm)
    refine ⟨ih.1.trans ?_, (h.next_le ha (hn.trans hm)).trans ih.2⟩
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity)).mp
    linarith only [mean_succ a m, step]

/-- At a new minimum of the mean divided by its index, the interval collapses. -/
lemma at_minimum (hs : 0 < s) (hn : s ≤ n)
    (least : ∀ k, 0 < k → k < n → mean a n / n ≤ mean a k / k) :
    a (n + 1) = mean a n := by
  obtain ⟨k, hk, eq⟩ := (h n hn).1
  apply le_antisymm _ (h.mean_le hs hn)
  rw [← eq]
  rcases k.eq_zero_or_pos with rfl | pos
  · simp [f]
  · exact (comparison a pos hk).mpr (least k pos hk)

/-- Minimize over s through N. The bound at N takes care of the earlier indices. -/
lemma meeting (hs : 0 < s) (ha : ∀ i, 0 < i → 0 < a i) (hN : s ≤ N)
    (bound : ∀ k, 0 < k → k < s → a (s + 1) / N ≤ mean a k / k) :
    ∃ m, s ≤ m ∧ m ≤ N ∧ a (m + 1) = mean a m := by
  have last : N ∈ Icc s N := mem_Icc.mpr ⟨hN, le_rfl⟩
  obtain ⟨m, hm, least⟩ := exists_min_image (Icc s N) (fun i => mean a i / i) ⟨N, last⟩
  obtain ⟨sm, mN⟩ := mem_Icc.mp hm
  refine ⟨m, sm, mN, h.at_minimum hs sm ?_⟩
  intro k hk km
  rcases lt_or_ge k s with early | late
  · have le : mean a N ≤ a (s + 1) := (h.mean_le hs hN).trans (h.nested hs ha le_rfl hN).2
    calc
      mean a m / m ≤ mean a N / N := least N last
      _ ≤ a (s + 1) / N := div_le_div_of_nonneg_right le (Nat.cast_nonneg N)
      _ ≤ mean a k / k := bound k hk early
  · exact least k (mem_Icc.mpr ⟨late, km.le.trans mN⟩)

end Recurrence

/-- An explicit stopping bound determined by the initial data. Once N satisfies
the displayed inequalities, every term after N equals the mean at N. -/
public theorem constant_from (hs : 0 < s) (ha : ∀ i, 0 < i → 0 < a i)
    (h : Recurrence a s) (hN : s ≤ N)
    (bound : ∀ k, 0 < k → k < s → a (s + 1) / N ≤ mean a k / k) :
    ∀ n ≥ N + 1, a n = mean a N := by
  obtain ⟨m, sm, mN, meet⟩ := h.meeting hs ha hN bound
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have Nj : N ≤ j := Nat.succ_le_succ_iff.mp hn
  have inner := h.nested hs ha hN Nj
  have outer := h.nested hs ha sm mN
  apply le_antisymm
  · calc
      a (j + 1) ≤ a (N + 1) := inner.2
      _ ≤ a (m + 1) := outer.2
      _ = mean a m := meet
      _ ≤ mean a N := outer.1
  · exact inner.1.trans (h.mean_le hs (hN.trans Nj))

public theorem solution (a : ℕ → ℝ) (s : ℕ) (hs : 0 < s)
    (ha : ∀ i, 0 < i → 0 < a i) (h : Recurrence a s) :
    ∃ M > 0, ∀ n ≥ M, a n = a M := by
  obtain ⟨k, hk, least⟩ := exists_min_image (Ioc 0 s) (fun i => mean a i / i)
    (nonempty_Ioc.mpr hs)
  have kp := (mem_Ioc.mp hk).1
  have pos : 0 < mean a k / k := div_pos (mean_pos ha kp) (Nat.cast_pos.mpr kp)
  obtain ⟨N, big⟩ := exists_nat_ge (max (s : ℝ) (a (s + 1) / (mean a k / k)))
  obtain ⟨le, large⟩ := max_le_iff.mp big
  have hN : s ≤ N := by exact_mod_cast le
  have bound : a (s + 1) / N ≤ mean a k / k :=
    (div_le_iff₀' (Nat.cast_pos.mpr (hs.trans_le hN))).mpr ((div_le_iff₀ pos).mp large)
  have stable := constant_from hs ha h hN fun i hi lt =>
    bound.trans (least i (mem_Ioc.mpr ⟨hi, lt.le⟩))
  exact ⟨N + 1, Nat.succ_pos N, fun n hn => (stable n hn).trans (stable _ le_rfl).symm⟩

end

end Bariz.Turkey.TST2025.P8
