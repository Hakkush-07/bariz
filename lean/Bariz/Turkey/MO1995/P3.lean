module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 1995, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112710p640341)

## Restatement

Let $A$ be real and let $(a_n)$ be a real sequence unbounded above, with
$a_1=1$ and
$$
1<\frac{a_{n+1}}{a_n}\le A\qquad(n\ge1).
$$

(a) Show that there is a unique nondecreasing surjection $k$ from the
positive integers to the positive integers such that
$$
1<\frac{A^{k(n)}}{a_n}\le A\qquad(n\ge1).
$$

(b) If $k$ takes every value at most $m$ times, prove that there is a
real $C>1$ such that $Aa_n\ge C^n$ for every positive integer $n$.

## Solution

(a) We have $A>1$ and the sequence increases from $1$. The intervals
$[A^{j-1},A^j)$ for $j\ge1$ partition $[1,\infty)$. Let $k(n)$ be the
index of the interval containing $a_n$. This is exactly the given
condition, so $k$ is unique and nondecreasing.

To see that $k$ is onto, fix $j$ and take the first $n$ such that
$a_n\ge A^{j-1}$. Such an $n$ exists by unboundedness. If $n=1$, then
$a_n=1<A^j$. Otherwise $a_n\le Aa_{n-1}<A^j$. Thus $k(n)=j$.

(b) The first $n$ values of $k$ are all at most $k(n)$, so $n\le m k(n)$.
Taking $C=A^{1/m}>1$ gives
$$
C^n\le C^{m k(n)}=A^{k(n)}\le Aa_n.
$$
$\square$
-/

namespace Bariz.Turkey.MO1995.P3

open Finset

public def Good (a : ℕ+ → ℝ) (A : ℝ) (k : ℕ+ → ℕ+) : Prop :=
  Monotone k ∧ Function.Surjective k ∧
    ∀ n, 1 < A ^ (k n : ℕ) / a n ∧ A ^ (k n : ℕ) / a n ≤ A

private lemma compare {A x y : ℝ} (ha : 1 < A) {i j : ℕ+}
    (hi : A ^ (i : ℕ) ≤ A * x) (hj : y < A ^ (j : ℕ)) (h : x ≤ y) : i ≤ j := by
  have hp := zero_lt_one.trans ha
  have e : A ^ (i : ℕ) < A ^ ((j : ℕ) + 1) := by
    rw [pow_succ']
    exact hi.trans_lt (mul_lt_mul_of_pos_left (h.trans_lt hj) hp)
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ ha).mp e)

private lemma levels {A : ℝ} (ha : 1 < A) (a : ℕ+ → ℝ) (first : a 1 = 1)
    (pos : ∀ n, 0 < a n) (mono : Monotone a)
    (step : ∀ n, a (n + 1) ≤ A * a n) (large : ∀ M, ∃ n, M < a n) :
    ∃! k, Good a A k := by
  have hp := zero_lt_one.trans ha
  have band (n) : ∃ j : ℕ+, a n < A ^ (j : ℕ) ∧ A ^ (j : ℕ) ≤ A * a n := by
    have hn : 1 ≤ a n := first.symm.trans_le (mono one_le)
    obtain ⟨r, lo, hi⟩ := exists_nat_pow_near hn ha
    refine ⟨r.succPNat, hi, ?_⟩
    rw [Nat.succPNat_coe, pow_succ']
    exact mul_le_mul_of_nonneg_left lo hp.le
  choose k upper lower using band
  refine ⟨k, ⟨fun i j hij => compare ha (lower i) (upper j) (mono hij), ?_, ?_⟩, ?_⟩
  · intro j
    have hit (n : ℕ+) (hn : A ^ (j : ℕ) ≤ A * a n) : ∃ i, k i = j := by
      induction n with
      | one =>
        have hj : a 1 < A ^ (j : ℕ) := first.symm ▸ one_lt_pow₀ ha j.pos.ne'
        exact ⟨1, le_antisymm (compare ha (lower 1) hj le_rfl)
          (compare ha hn (upper 1) le_rfl)⟩
      | succ n ih =>
        by_cases h : A ^ (j : ℕ) ≤ A * a n
        · exact ih h
        have hj := (step n).trans_lt (not_le.mp h)
        exact ⟨n + 1, le_antisymm (compare ha (lower _) hj le_rfl)
          (compare ha hn (upper _) le_rfl)⟩
    obtain ⟨n, hn⟩ := large (A ^ (j : ℕ) / A)
    exact hit n ((div_lt_iff₀' hp).mp hn).le
  · intro n
    exact ⟨(one_lt_div (pos n)).mpr (upper n), (div_le_iff₀ (pos n)).mpr (lower n)⟩
  · intro l hl
    funext n
    obtain ⟨p, q⟩ := hl.2.2 n
    exact le_antisymm (compare ha ((div_le_iff₀ (pos n)).mp q) (upper n) le_rfl)
      (compare ha (lower n) ((one_lt_div (pos n)).mp p) le_rfl)

private lemma count {k : ℕ+ → ℕ+} (mono : Monotone k) {m : ℕ}
    (few : ∀ n j, #{i ∈ Icc 1 n | k i = j} ≤ m) (n : ℕ+) :
    (n : ℕ) ≤ (k n : ℕ) * m := by
  have maps (i) (hi : i ∈ Icc 1 n) : k i ∈ Icc 1 (k n) :=
    mem_Icc.mpr ⟨one_le, mono (mem_Icc.mp hi).2⟩
  by_contra! h
  obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show #(Icc 1 (k n)) * m < #(Icc 1 n) by simpa using h)
  exact (few n j).not_gt hj

public theorem solution {A : ℝ} (a : ℕ+ → ℝ) (first : a 1 = 1)
    (ratio : ∀ n, 1 < a (n + 1) / a n ∧ a (n + 1) / a n ≤ A)
    (large : ∀ M, ∃ n, M < a n) :
    (∃! k, Good a A k) ∧ ∀ k, Good a A k → ∀ m : ℕ,
      (∀ n j, #{i ∈ Icc 1 n | k i = j} ≤ m) →
      ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ+, C ^ (n : ℕ) ≤ A * a n := by
  have ha := (ratio 1).1.trans_le (ratio 1).2
  have pos (n) : 0 < a n := by
    induction n with
    | one => rw [first]; exact one_pos
    | succ n ih => exact ih.trans ((one_lt_div ih).mp (ratio n).1)
  have step (n) := (div_le_iff₀ (pos n)).mp (ratio n).2
  have mono : Monotone a := by
    intro i j hij
    induction j with
    | one => rw [le_one_iff_eq_one.mp hij]
    | succ j ih =>
      rcases hij.eq_or_lt with e | e
      · exact le_of_eq (congrArg a e)
      · exact (ih (PNat.lt_add_one_iff.mp e)).trans ((one_lt_div (pos j)).mp (ratio j).1).le
  refine ⟨levels ha a first pos mono step large, ?_⟩
  intro k hk m few
  have bound := count hk.1 few
  have hm : m ≠ 0 := by
    intro e
    have := bound 1
    simp [e] at this
  have hc := Real.one_lt_rpow ha (show 0 < (m : ℝ)⁻¹ by positivity)
  refine ⟨_, hc, fun n => ?_⟩
  calc
    _ ≤ (A ^ (m : ℝ)⁻¹) ^ ((k n : ℕ) * m) :=
      pow_le_pow_right₀ hc.le (bound n)
    _ = A ^ (k n : ℕ) := by
      rw [Nat.mul_comm, pow_mul, Real.rpow_inv_natCast_pow (zero_lt_one.trans ha).le hm]
    _ ≤ A * a n := (div_le_iff₀ (pos n)).mp (hk.2.2 n).2

end Bariz.Turkey.MO1995.P3
