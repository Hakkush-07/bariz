module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2003, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h260675p1418119)

## Restatement

In a rally $n\ge2$ cars start at distinct times and finish at distinct
times. Each car overtakes any particular other car at most once. The numbers
of cars overtaken by the different cars are all distinct, and every car is
overtaken the same number of times. Determine all possible $n$.

## Solution

The numbers of overtakes are $0,1,\ldots,n-1$ in some order. Their sum
is $n(n-1)/2$, so each car is overtaken $(n-1)/2$ times and $n$ is odd.

Let $n=2m+1$. Label the cars $0,1,\ldots,2m$ in starting order, with
$0$ in front. Arrange for the following two successive orders, again
written from front to back.
$$
0,2m,1,2m-1,\ldots,m-1,m+1,m
$$
$$
m,m-1,\ldots,0,2m,2m-1,\ldots,m+1.
$$
Each rearrangement can be made by bringing the next desired car forward
past the cars ahead of it, leaving the part already arranged fixed.
Precisely the pairs whose order changes pass each other once.

In the first stage only the cars $m+k$ with $1\le k\le m$ overtake
anyone. Car $m+k$ passes $k$ cars in the first group and $k-1$ in
its own group. In the second stage only the cars $i\le m$ overtake
anyone, and car $i$ passes all $2i$ cars ahead of it. Thus each
ordered pair is used at most once, and all required counts occur.

Car $i\le m$ is passed by $i$ cars in the first stage and $m-i$
in the second. Car $m+k$ is passed by $m-k$ cars in the first stage
and $k$ in the second. Thus every car is passed $m$ times. $\square$
-/

namespace Bariz.Turkey.MO2003.P1

open Finset

variable {n : ℕ}

/-- Each stage is a change of order, with one crossing for each inversion. -/
public abbrev Orders (n : ℕ) := ℕ → Fin n → ℕ

@[expose] public def passes (r : Orders n) (k : ℕ) (i j : Fin n) :=
  (range k).filter fun t => r t j < r t i ∧ r (t + 1) i < r (t + 1) j

@[expose] public def won (r : Orders n) (k : ℕ) (i : Fin n) :=
  #(univ.filter fun j => (passes r k i j).Nonempty)

@[expose] public def lost (r : Orders n) (k : ℕ) (i : Fin n) :=
  #(univ.filter fun j => (passes r k j i).Nonempty)

public def Possible (n : ℕ) := ∃ (r : Orders n) (k m : ℕ),
  (∀ t ≤ k, Function.Injective (r t)) ∧ (∀ i j, #(passes r k i j) ≤ 1) ∧
    Function.Injective (won r k) ∧ ∀ i, lost r k i = m

private lemma necessary (hn : 2 ≤ n) (h : Possible n) : Odd n := by
  obtain ⟨r, k, m, _, _, inj, same⟩ := h
  have small (i : Fin n) : won r k i < n := by
    have sub : (univ.filter fun j => (passes r k i j).Nonempty) ⊆ univ.erase i := by
      intro j hj
      obtain ⟨t, ht⟩ := (mem_filter.mp hj).2
      exact mem_erase.mpr ⟨fun eq => by subst j; simp [passes] at ht, mem_univ _⟩
    have := card_le_card sub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    unfold won; omega
  let f := fun i => (⟨won r k i, small i⟩ : Fin n)
  have fi : Function.Injective f := fun _ _ e => inj (congrArg Fin.val e)
  have sum : ∑ i, won r k i = ∑ i : Fin n, i.val :=
    Fintype.sum_bijective f ⟨fi, Finite.surjective_of_injective fi⟩ _ _ (fun _ => rfl)
  have count : ∑ i, won r k i = ∑ i, lost r k i := by
    simp only [won, lost, card_filter]
    exact sum_comm
  rw [sum] at count
  simp only [same, sum_const, card_univ, Fintype.card_fin] at count
  change ∑ i : Fin n, i.val = n * m at count
  have twice (d : ℕ) : 2 * (∑ i : Fin d, i.val) + d = d * d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  have eq := twice n
  rw [count] at eq
  exact ⟨m, Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by nlinarith)⟩

private def race (m : ℕ) : Orders (2 * m + 1) := fun t i =>
  if t = 0 then i.val
  else if t = 1 then if i.val ≤ m then 2 * i.val else 4 * m + 1 - 2 * i.val
  else if i.val ≤ m then m - i.val else 3 * m + 1 - i.val

variable {m : ℕ}

private lemma crossing (i j : Fin (2 * m + 1)) :
    (passes (race m) 2 i j).Nonempty ↔
      (if i.val ≤ m then j.val < i.val ∨ 2 * m < i.val + j.val
        else j.val < i.val ∧ 2 * m < i.val + j.val) := by
  rw [passes, filter_nonempty_iff]
  constructor
  · rintro ⟨t, ht, first, second⟩
    have : t = 0 ∨ t = 1 := by rw [mem_range] at ht; omega
    rcases this with rfl | rfl <;> simp [race] at * <;> split_ifs at * <;> omega
  · intro h
    by_cases a : i.val ≤ m
    · refine ⟨1, by decide, ?_⟩
      simp [race, a] at h ⊢
      split_ifs <;> omega
    · refine ⟨0, by decide, ?_⟩
      simp [race, a] at h ⊢
      split_ifs <;> omega

private def mirror (i : Fin (2 * m + 1)) : Fin (2 * m + 1) := ⟨2 * m - i.val, by omega⟩

private lemma score (i : Fin (2 * m + 1)) :
    won (race m) 2 i = if i.val ≤ m then 2 * i.val else 2 * (i.val - m) - 1 := by
  unfold won
  split
  · have eq : (univ.filter fun j => (passes (race m) 2 i j).Nonempty) =
        Iio i ∪ Ioi (mirror i) := by
      ext j; simp only [mem_filter, mem_univ, true_and, crossing, mem_union,
        mem_Iio, mem_Ioi, Fin.lt_def, mirror]; split <;> omega
    have dis : Disjoint (Iio i) (Ioi (mirror i)) := by
      rw [disjoint_left]
      simp only [mem_Iio, mem_Ioi, Fin.lt_def, mirror]
      intros; omega
    rw [eq, card_union_of_disjoint dis, Fin.card_Iio, Fin.card_Ioi]
    simp only [mirror]; omega
  · have eq : (univ.filter fun j => (passes (race m) 2 i j).Nonempty) =
        Ioo (mirror i) i := by
      ext j; simp only [mem_filter, mem_univ, true_and, crossing,
        mem_Ioo, Fin.lt_def, mirror]; split <;> omega
    rw [eq, Fin.card_Ioo]
    simp only [mirror]; omega

private lemma losses (i : Fin (2 * m + 1)) : lost (race m) 2 i = m := by
  let middle : Fin (2 * m + 1) := ⟨m, by omega⟩
  let lo := min i (mirror i)
  let hi := max i (mirror i)
  have eq : (univ.filter fun j => (passes (race m) 2 j i).Nonempty) =
      Ioc lo middle ∪ Ioi hi := by
    ext j
    simp only [mem_filter, mem_univ, true_and, crossing, mem_union, mem_Ioc, mem_Ioi,
      lo, hi, min_lt_iff, max_lt_iff, Fin.lt_def, Fin.le_def, mirror, middle]
    split <;> omega
  have dis : Disjoint (Ioc lo middle) (Ioi hi) := by
    rw [disjoint_left]
    simp only [mem_Ioc, mem_Ioi, hi, max_lt_iff, Fin.lt_def, Fin.le_def, mirror, middle]
    intros; omega
  rw [lost, eq, card_union_of_disjoint dis, Fin.card_Ioc, Fin.card_Ioi]
  unfold lo hi
  simp only [middle, min_def, max_def, mirror]
  split_ifs <;> simp only [Fin.le_def] at * <;> omega

public theorem solution (n : ℕ) (hn : 2 ≤ n) : Possible n ↔ Odd n := by
  refine ⟨necessary hn, ?_⟩
  rintro ⟨m, rfl⟩
  refine ⟨race m, 2, m, ?_, ?_, ?_, losses⟩
  · intro t _ i j eq
    unfold race at eq
    split_ifs at eq <;> omega
  · intro i j
    apply card_le_one_iff.mpr
    intro t u ht hu
    simp only [passes, mem_filter, mem_range] at ht hu
    by_contra ne
    have cases : (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Nat.zero_add] at ht hu <;> omega
  · intro i j eq
    rw [score, score] at eq
    split_ifs at eq <;> omega

end Bariz.Turkey.MO2003.P1
