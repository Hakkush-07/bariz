module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Mathematical Olympiad 2004, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h381954p2115264)

## Restatement

For nonnegative integers $n,m$, define $K(n,0)=\varnothing$ and
$$
K(n,m+1)=\{k:1\le k\le n,\ K(k,m)\cap K(n-k,m)=\varnothing\}.
$$
Find $|K(2004,2004)|$.

## Solution

We claim that for $m\ge n$, the elements of $K(n,m)$ are precisely the
positive integers obtained by changing some (possibly none) of the ones
in the binary expansion of $n$ to zeros.

Induct on $m$. The case $m=0$ is clear, and $n$ itself always belongs
to $K(n,m+1)$ for $n>0$. For $1\le k<n\le m+1$, the induction hypothesis
applies to both $k$ and $n-k$. Thus their two sets have a common element
if and only if they have a common one in binary, since a single shared
power of two suffices. So $k$ is admitted exactly when the addition
$k+(n-k)$ has no carries. This is just the claimed condition.

Since $2004=(11111010100)_2$ has seven ones, there are
$2^7-1=\boxed{127}$ choices. $\square$
-/

namespace Bariz.Turkey.MO2004.P6

open Finset

public def K (n : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 => (Icc 1 n).filter (fun k ↦ K k m ∩ K (n - k) m = ∅)

private lemma no_carries {a b : ℕ} (h : a &&& b = 0) : a + b = a ^^^ b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have top := ih ha (b := b / 2) (by rw [← Nat.and_div_two, h])
    rw [← Nat.xor_div_two] at top
    have lo := @Nat.and_mod_two_eq_one a b
    have bit := @Nat.xor_mod_two_eq_one a b
    rw [h] at lo
    omega

private lemma bits {k n : ℕ} (h : k ≤ n) :
    k &&& (n - k) = 0 ↔ k &&& n = k := by
  constructor
  · intro hz
    have sum := no_carries hz
    rw [Nat.add_sub_of_le h] at sum
    conv => lhs; rhs; rw [sum]
    rw [Nat.and_xor_distrib_left, Nat.and_self, hz, Nat.xor_zero]
  · intro eq
    have hz : k &&& (k ^^^ n) = 0 := by
      rw [Nat.and_xor_distrib_left, Nat.and_self, eq, Nat.xor_self]
    have sum := no_carries hz
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at sum
    rwa [← sum, Nat.add_sub_cancel_left]

private lemma empty (m : ℕ) : K 0 m = ∅ := by
  cases m <;> simp [K]

private lemma stable (m : ℕ) : ∀ n ≤ m,
    K n m = (Icc 1 n).filter (fun k ↦ k &&& n = k) := by
  induction m with
  | zero =>
    intro n hn
    rw [show n = 0 by omega]
    simp [K]
  | succ m ih =>
    intro n hn
    ext k
    rw [K, mem_filter, mem_filter, and_congr_right_iff]
    intro hk
    obtain ⟨lo, hi⟩ := mem_Icc.mp hk
    by_cases he : k = n
    · simp [he, empty]
    rw [ih k (by omega), ih (n - k) (by omega), ← bits hi]
    constructor
    · intro dis
      by_contra! bad
      let a := k &&& (n - k)
      have pos : 1 ≤ a := Nat.pos_of_ne_zero bad
      have left : a &&& k = a := by
        rw [Nat.and_comm a]
        unfold a
        rw [← Nat.and_assoc, Nat.and_self]
      have right : a &&& (n - k) = a := by
        unfold a
        rw [Nat.and_assoc, Nat.and_self]
      apply notMem_empty a
      rw [← dis]
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos, Nat.and_le_left⟩, left⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨pos, Nat.and_le_right⟩, right⟩⟩
    · intro hz
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨h₁, h₂⟩ := mem_inter.mp ha
      obtain ⟨i, e⟩ := mem_filter.mp h₁
      have eq := (mem_filter.mp h₂).2
      have z : a = 0 := by
        calc
          a = a &&& (n - k) := eq.symm
          _ = (a &&& k) &&& (n - k) := by rw [e]
          _ = 0 := by rw [Nat.and_assoc, hz, Nat.and_zero]
      exact (Nat.ne_of_gt (mem_Icc.mp i).1) z

public theorem solution : #(K 2004 2004) = 127 := by
  rw [stable 2004 2004 le_rfl]
  decide +kernel

end Bariz.Turkey.MO2004.P6
