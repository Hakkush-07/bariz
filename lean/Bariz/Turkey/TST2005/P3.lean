module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Nat

/-!
# Turkey Team Selection Test 2005, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433448p2449277)

## Restatement

Initially the integers from $1$ to $2005$ are marked. A block is a maximal
run of consecutive marked integers. In one step, we select some marked
integers, none of which is the first or last element of a block. We unmark
them and mark the same number of consecutive integers starting two greater
than the largest marked integer. What is the minimum number of steps
needed to obtain $2005$ singleton blocks?

## Solution

The answer is $10$. If there are $b$ blocks, put $e=2005-b$. Thus $e$
counts the adjacent pairs of marked integers.

Consider a step backwards, starting with excess $e$. The last block,
of length $k$ say, contributes $k-1$ to $e$, so $k\le e+1$. On deleting
it and putting back the $k$ marks we can merge at most $k$ gaps.
The number of blocks decreases by at most $k+1$, and the new excess
is at most $e+k+1\le2e+2$.

Starting from the final position, after $t$ backward steps we therefore
have $e\le2^{t+1}-2$. Reaching $e=2004$ takes at least $10$ steps.

For the construction, always leave isolated marks in the last block
of length $m$ and send $\lfloor m/2\rfloor$ marks to the end. To do
this, keep both endpoints and put a gap of one between successive
survivors, increasing one gap to two if $m$ is even. The successive
lengths of the last block are
$$
2005,1002,501,250,125,62,31,15,7,3,1.
$$
All earlier blocks are singletons, so this works. $\square$

## Formalization

The position is recorded by its block lengths in order. In each original
block the surviving runs alternate with positive gaps, starting and ending
with a surviving run. The distances between different blocks never affect
the legal moves.
-/

namespace Bariz.Turkey.TST2005.P3

open List

/-- Process each old block. The third argument counts the marks removed in all. -/
public inductive Trim : List ℕ → List ℕ → ℕ → Prop
  | nil : Trim [] [] 0
  | cons {old new : List ℕ} {k m : ℕ} (runs gaps : List ℕ)
      (hr : ∀ x ∈ runs, 0 < x) (hg : ∀ y ∈ gaps, 0 < y)
      (alternate : runs.length = gaps.length + 1)
      (size : runs.sum + gaps.sum = m) (tail : Trim old new k) :
      Trim (m :: old) (runs ++ new) (gaps.sum + k)

/-- After each removal, append the new block beyond the old right endpoint. -/
public inductive Finish (N : ℕ) : ℕ → List ℕ → Prop
  | done : Finish N 0 (replicate N 1)
  | step {old new : List ℕ} {k t : ℕ} (hk : 0 < k)
      (cut : Trim old new k) (later : Finish N t (new ++ [k])) :
      Finish N (t + 1) old

private lemma positive_sum {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih fun y hy => h y (by simp [hy])
    rw [length_cons, sum_cons]
    omega

private lemma bookkeeping {old new : List ℕ} {k} (h : Trim old new k) :
    old.sum = new.sum + k ∧ new.length ≤ new.sum ∧ new.length ≤ old.length + k := by
  induction h with
  | nil => simp
  | cons runs gaps hr hg alternate size _ ih =>
    have := positive_sum hr
    have := positive_sum hg
    simp only [sum_cons, sum_append, length_append, length_cons]
    omega

private lemma ones (n : ℕ) : (replicate n 1 : List ℕ).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ, sum_cons, ih, Nat.add_comm]

private lemma bound {N t : ℕ} {blocks : List ℕ} (h : Finish N t blocks) :
    blocks.sum = N ∧ N + 2 ≤ blocks.length + 2 ^ (t + 1) := by
  induction h with
  | done => exact ⟨ones N, by rw [length_replicate]; omega⟩
  | @step old new k t hk cut _ ih =>
    have stats := bookkeeping cut
    simp only [sum_append, sum_cons, sum_nil, length_append, length_cons, length_nil] at ih
    have last : k + 1 ≤ 2 ^ (t + 1) := by omega
    rw [pow_succ]
    omega

/-- Leave $m-k$ singletons, with one gap of size one or two and all others of size one. -/
private lemma split_last {m : ℕ} (hm : 3 ≤ m) :
    Trim [m] (replicate (m - m / 2) 1) (m / 2) := by
  let r := m - m / 2
  let gaps := (m / 2 - (r - 2)) :: replicate (r - 2) 1
  have hr : 2 ≤ r := by unfold r; omega
  have total : gaps.sum = m / 2 := by
    rw [show gaps = _ from rfl, sum_cons, ones]
    unfold r
    omega
  have cut : Trim [m] (replicate r 1 ++ []) (gaps.sum + 0) := by
    refine Trim.cons _ _ ?_ ?_ ?_ ?_ Trim.nil
    · intro x hx
      rw [(mem_replicate.mp hx).2]
      decide
    · intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · unfold r
        omega
      · rw [(mem_replicate.mp hx).2]
        decide
    · simp only [gaps, length_cons, length_replicate]
      omega
    · rw [ones, total]
      unfold r
      omega
  simpa only [append_nil, total, add_zero] using cut

private lemma keep_prefix (s : ℕ) {old new : List ℕ} {k : ℕ} (h : Trim old new k) :
    Trim (replicate s 1 ++ old) (replicate s 1 ++ new) k := by
  induction s with
  | zero => exact h
  | succ s ih =>
    simpa only [replicate_succ, cons_append, nil_append, sum_nil, zero_add] using
      Trim.cons [1] [] (by simp) (by simp) rfl (show [1].sum + [].sum = (1 : ℕ) by simp) ih

private lemma halve {s m t N : ℕ} (hm : 3 ≤ m)
    (rest : Finish N t (replicate (s + (m - m / 2)) 1 ++ [m / 2])) :
    Finish N (t + 1) (replicate s 1 ++ [m]) := by
  refine Finish.step (by omega : 0 < m / 2) (keep_prefix s (split_last hm)) ?_
  rwa [← replicate_add]

private lemma construct : Finish 2005 10 [2005] := by
  change Finish 2005 10 (replicate 0 1 ++ [2005])
  iterate 10 refine halve (by decide) ?_
  change Finish 2005 0 (replicate 2004 1 ++ [1])
  rw [← replicate_succ']
  exact Finish.done

public theorem solution : IsLeast {t | Finish 2005 t [2005]} 10 := by
  refine ⟨construct, fun t ht => ?_⟩
  have h := (bound ht).2
  by_contra! lt
  have small : 2 ^ (t + 1) ≤ (2 : ℕ) ^ 10 := Nat.pow_le_pow_right (by decide) lt
  simp only [length_cons, length_nil] at h
  omega

end Bariz.Turkey.TST2005.P3
