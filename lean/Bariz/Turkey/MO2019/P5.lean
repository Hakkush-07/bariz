module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Turkey Mathematical Olympiad 2019, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974667p13698459)

## Restatement

Let $f:\{1,\ldots,2019\}\to\{-1,1\}$. For each $k$ in the domain there
is an $\ell$ in the domain such that the sum of $f$ over the interval
with endpoints $k,\ell$, including both endpoints, is nonpositive.
Find the maximum possible value of $\sum_{i=1}^{2019}f(i)$.

## Solution

**Answer.** $673$. For $n=3m$ terms, repeating $+1,-1,+1$ in blocks
of three gives sum $m$. Each $+1$ can be paired with the adjacent
$-1$ in its block, and a $-1$ works by itself.

For an arbitrary length $n$, put $s_0=0$ and $s_i=f(1)+\cdots+f(i)$.
Consider
$$
A_i=\max_{0\le j\le i}s_j,\qquad B_i=\min_{i\le j\le n}s_j.
$$
At a negative step neither quantity increases. At a positive step each
can increase by at most one, and they cannot both increase. Indeed, if
the nonpositive interval ends at $i$, then $s_i\le A_{i-1}$. If it
starts at $i$, then $B_i\le s_{i-1}$. In either case one of the two
quantities stays unchanged.

Thus $A_n+B_n-A_0-B_0$ is at most the number of positive steps,
which is $(n+s_n)/2$. But $A_0=0$, $B_0\le0$, $A_n\ge s_n$ and
$B_n=s_n$. It follows that $2s_n\le(n+s_n)/2$, giving $3s_n\le n$.
$\square$
-/

namespace Bariz.Turkey.MO2019.P5

open Finset

/-- The entries are indexed from 0 to n−1. -/
@[expose] public def Valid (n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i < n, (f i = 1 ∨ f i = -1) ∧
    ∃ j < n, ∑ x ∈ Ico (min i j) (max i j + 1), f x ≤ 0

private def partialSum (f : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range i, f j

private lemma next (f : ℕ → ℤ) (i : ℕ) :
    partialSum f (i+1) = partialSum f i + f i := sum_range_succ _ _

/-- Pick the indices attaining the running maximum and the remaining minimum. -/
public theorem upper {n : ℕ} {f : ℕ → ℤ} (h : Valid n f) :
    3 * ∑ i ∈ range n, f i ≤ (n : ℤ) := by
  let s := partialSum f
  have maxima (i : ℕ) : ∃ a ≤ i, ∀ j ≤ i, s j ≤ s a := by
    obtain ⟨a, ha, best⟩ := exists_max_image (range (i+1)) s nonempty_range_add_one
    exact ⟨a, Nat.le_of_lt_succ (mem_range.mp ha), fun j hj => best j (mem_range.mpr (by omega))⟩
  have minima (i : ℕ) (hi : i ≤ n) : ∃ b ∈ Icc i n, ∀ j ∈ Icc i n, s b ≤ s j :=
    exists_min_image _ s ⟨i, mem_Icc.mpr ⟨le_rfl, hi⟩⟩
  choose a ha high using maxima
  choose! b hb low using minima
  have step (i : ℕ) (hi : i < n) :
      2 * (s (a (i+1)) + s (b (i+1))) ≤ 2 * (s (a i) + s (b i)) + f i + 1 := by
    have up : s (a (i+1)) ≤ s (a i) ∨ s (a (i+1)) = s (i+1) := by
      by_cases le : a (i+1) ≤ i
      · exact Or.inl (high _ _ le)
      · have := ha (i+1)
        exact Or.inr (congrArg s (by omega))
    have down : s (b (i+1)) ≤ s (b i) ∨ s (b i) = s i := by
      obtain ⟨l, r⟩ := mem_Icc.mp (hb i hi.le)
      by_cases le : i+1 ≤ b i
      · exact Or.inl (low _ hi _ (mem_Icc.mpr ⟨le, r⟩))
      · exact Or.inr (congrArg s (by omega))
    have hi' := high i i le_rfl
    have lo' := low (i+1) hi (i+1) (mem_Icc.mpr ⟨le_rfl, hi⟩)
    obtain ⟨sign, j, hj, interval⟩ := h i hi
    have diff : s (i+1) = s i + f i := next _ _
    rw [sum_Ico_eq_sub _ (by omega)] at interval
    have interval' : s (max i j + 1) ≤ s (min i j) := by
      change partialSum f (max i j + 1) ≤ partialSum f (min i j)
      unfold partialSum
      omega
    rcases le_total j i with left | right
    · rw [max_eq_left left, min_eq_right left] at interval'
      have := high i j left
      omega
    · rw [max_eq_right right, min_eq_left right] at interval'
      have := low (i+1) hi (j+1) (mem_Icc.mpr ⟨by omega, hj⟩)
      omega
  have zero : s 0 = 0 := by simp [s, partialSum]
  have bound (i : ℕ) (hi : i ≤ n) :
      2 * (s (a i) + s (b i)) ≤ s i + i := by
    induction i with
    | zero =>
      have a0 := ha 0
      have b0 := low 0 hi 0 (mem_Icc.mpr ⟨le_rfl, hi⟩)
      rw [show a 0 = 0 by omega]
      omega
    | succ i ih =>
      have := step i hi
      have diff : s (i+1) = s i + f i := next _ _
      specialize ih (by omega)
      omega
  have last := bound n le_rfl
  have bn := mem_Icc.mp (hb n le_rfl)
  rw [show b n = n by omega] at last
  have := high n n le_rfl
  change 3 * s n ≤ (n : ℤ)
  omega

private def blocks (i : ℕ) : ℤ := if i % 3 = 1 then -1 else 1

private lemma works (m : ℕ) : Valid (3*m) blocks := by
  intro i hi
  refine ⟨by unfold blocks; split <;> simp, ?_⟩
  by_cases zero : i % 3 = 0
  · refine ⟨i+1, by omega, ?_⟩
    rw [min_eq_left (by omega), max_eq_right (by omega), sum_Ico_eq_sub _ (by omega)]
    rw [sum_range_succ, sum_range_succ]
    unfold blocks
    split_ifs <;> omega
  by_cases one : i % 3 = 1
  · refine ⟨i, hi, ?_⟩
    simp [blocks, one]
  · refine ⟨i-1, by omega, ?_⟩
    rw [min_eq_right (by omega), max_eq_left (by omega), sum_Ico_eq_sub _ (by omega)]
    rw [sum_range_succ, show (∑ j ∈ range i, blocks j) =
      (∑ j ∈ range (i-1), blocks j) + blocks (i-1) by
        exact (show i - 1 + 1 = i by omega) ▸ sum_range_succ blocks (i-1)]
    unfold blocks
    split_ifs <;> omega

private lemma value (m : ℕ) : ∑ i ∈ range (3*m), blocks i = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    unfold blocks
    split_ifs <;> omega

public theorem maximum (m : ℕ) :
    IsGreatest {k | ∃ f, Valid (3*m) f ∧ ∑ i ∈ range (3*m), f i = k} (m : ℤ) := by
  refine ⟨⟨_, works m, value m⟩, ?_⟩
  rintro _ ⟨f, h, rfl⟩
  have := upper h
  omega

public theorem solution :
    IsGreatest {k | ∃ f, Valid 2019 f ∧ ∑ i ∈ range 2019, f i = k} 673 :=
  maximum 673

end Bariz.Turkey.MO2019.P5
