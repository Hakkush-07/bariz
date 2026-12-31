module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2020, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2029926p14303699)

## Restatement

For $f:\mathbb Z_{>0}\to\mathbb Z_{>0}$, let $f_\ell$ denote its
$\ell$-fold iterate. Find all such functions satisfying
$$
(n-1)^{2020}<\prod_{\ell=1}^{2020} f_\ell(n)<n^{2020}+n^{2019}
$$
for every positive integer $n$.

## Solution

We show by induction that $f(n)=n$. The argument works with any
positive integer $m$ in place of $2020$.

Assume $f(i)=i$ for $1\le i<n$. We claim that $f(t)\ge n$ whenever
$t\ge n$. Otherwise, for some $t\ge n$ we have $f(t)=i<n$, so
$f_\ell(t)=i$ for all $\ell\ge1$. Hence
$$
(t-1)^m<i^m\le(n-1)^m,
$$
a contradiction.

In particular, all iterates of $n$ are at least $n$. If $f(n)>n$,
then their product is at least $(n+1)n^{m-1}=n^m+n^{m-1}$, again a
contradiction. Thus $f(n)=n$, completing the induction.
The identity function clearly works. $\square$
-/

namespace Bariz.Turkey.TST2020.P4

open Finset Function

/-- We use only the values of f on positive integers. -/
@[expose] public def Valid (m : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → 0 < f n ∧
    (n - 1) ^ m < ∏ i ∈ range m, f^[i + 1] n ∧
    (∏ i ∈ range m, f^[i + 1] n) < n ^ m + n ^ (m - 1)

private lemma fixed_product {f : ℕ → ℕ} {t : ℕ} (h : f (f t) = f t) (m : ℕ) :
    (∏ i ∈ range m, f^[i + 1] t) = (f t) ^ m := by
  simp only [iterate_succ_apply, iterate_fixed h, prod_const, card_range]

public theorem classification (m : ℕ) (hm : 0 < m) (f : ℕ → ℕ) :
    Valid m f ↔ ∀ n, 0 < n → f n = n := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      -- No orbit beginning at n or above can fall below n.
      have closed (t : ℕ) (ht : n ≤ t) : n ≤ f t := by
        by_contra! lt
        obtain ⟨pos, low, _⟩ := h t (hn.trans_le ht)
        rw [fixed_product (ih _ lt pos)] at low
        exact low.not_ge (Nat.pow_le_pow_left (by omega) _)
      have orbit (i : ℕ) : n ≤ f^[i] n := by
        induction i with
        | zero => exact le_rfl
        | succ i hi => rw [iterate_succ_apply']; exact closed _ hi
      apply le_antisymm _ (closed _ le_rfl)
      by_contra! big
      have high := (h n hn).2.2
      obtain _ | k := m
      · omega
      rw [prod_range_succ', iterate_one, Nat.succ_sub_one] at high
      have tail : n ^ k ≤ ∏ i ∈ range k, f^[i + 1 + 1] n := by
        simpa using (prod_le_prod (s := range k) (f := fun _ => n)
          (g := fun i => f^[i + 1 + 1] n) (fun i _ => orbit _))
      apply high.not_ge
      rw [pow_succ, ← Nat.mul_succ]
      exact Nat.mul_le_mul tail big
  · intro id n hn
    have eq : (∏ i ∈ range m, f^[i + 1] n) = n ^ m := by
      simp only [iterate_fixed (id n hn), prod_const, card_range]
    rw [eq, id n hn]
    exact ⟨hn, Nat.pow_lt_pow_left (by omega) hm.ne', Nat.lt_add_of_pos_right (pow_pos hn _)⟩

public theorem solution (f : ℕ → ℕ) : Valid 2020 f ↔ ∀ n, 0 < n → f n = n :=
  classification 2020 (by decide) f

end Bariz.Turkey.TST2020.P4
