module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey EGMO Team Selection Test 2018, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2053999p14608676)

## Restatement

There are $n$ piles of $2018$ stones each. Each stone has an integer weight from $1$ to $25$.
All piles have different total weights. Whenever we take two piles and remove a lightest
and a heaviest stone from each, the heavier pile becomes the lighter one.
Find the greatest possible value of $n$.

## Solution

**Answer.** $12$.

Order the piles by increasing total weight. The totals increase by at least $n-1$
from the first pile to the last, while the weights left after the removals decrease
by at least $n-1$. Hence the sum of the two removed weights increases by at least
$2(n-1)$.

Suppose $n>1$. The heaviest stone of the first pile is heavier than the lightest
stone of the last pile, since even the average of the remaining stones is larger
in the first pile. Thus the increase in the sum of the two removed weights is at
most $25-1-1=23$. It follows that $n\le12$.

For $k=1,\ldots,12$, take one stone of weight $2k$, $2004+k$ stones of weight
$24$ and $13-k$ stones of weight $25$. The total increases by one at each step,
while the remaining weight $2016\cdot24+12-k$ decreases by one. $\square$
-/

namespace Bariz.Turkey.GTST2018.P4

open Finset

/-- Set aside one stone at each extreme, allowing ties. -/
public structure Pile where
  light : ℕ
  heavy : ℕ
  middle : Fin 2016 → ℕ
  pos : 1 ≤ light
  cap : heavy ≤ 25
  bounds : ∀ i, light ≤ middle i ∧ middle i ≤ heavy

@[expose] public def Pile.rest (p : Pile) : ℕ := ∑ i, p.middle i

@[expose] public def Pile.total (p : Pile) : ℕ := p.rest + p.light + p.heavy

@[expose] public def Possible (n : ℕ) : Prop :=
  ∃ p : Fin n → Pile, Function.Injective (fun i => (p i).total) ∧
    ∀ i j, (p i).total < (p j).total → (p j).rest < (p i).rest

private lemma spread {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) (a b : ℕ)
    (h : ∀ i, a ≤ f i ∧ f i ≤ b) : n ≤ b + 1 - a := by
  have c := card_le_card_of_injOn (s := univ) (t := Icc a b) f
    (fun i _ => mem_Icc.mpr (h i)) hf.injOn
  simpa [Nat.card_Icc] using c

private lemma overlap (x y : Pile) (h : y.rest < x.rest) : y.light < x.heavy := by
  by_contra! he
  exact h.not_ge (sum_le_sum fun i _ =>
    (x.bounds i).2.trans (he.trans (y.bounds i).1))

private lemma upper {n : ℕ} (h : Possible n) : n ≤ 12 := by
  obtain ⟨p, inj, rev⟩ := h
  by_contra! large
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨a, _, ha⟩ := univ.exists_min_image (fun i => (p i).total) ne
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun i => (p i).total) ne
  have t := spread (fun i => (p i).total) inj (p a).total (p b).total
    fun i => ⟨ha i (mem_univ _), hb i (mem_univ _)⟩
  have strict := overlap (p a) (p b) (rev a b (by omega))
  have mono (i j : Fin n) (hle : (p i).total ≤ (p j).total) : (p j).rest ≤ (p i).rest := by
    rcases hle.eq_or_lt with he | hl
    · rw [inj he]
    · exact (rev i j hl).le
  have ri : Function.Injective (fun i => (p i).rest) := by
    intro i j hij
    apply inj
    exact le_antisymm (le_of_not_gt fun h => (rev j i h).ne hij)
      (le_of_not_gt fun h => (rev i j h).ne hij.symm)
  have r := spread (fun i => (p i).rest) ri (p b).rest (p a).rest
    fun i => ⟨mono i b (hb i (mem_univ _)), mono a i (ha i (mem_univ _))⟩
  have hp := (p a).pos
  have := (p b).cap
  unfold Pile.total at t
  omega

private lemma example_pile (k : Fin 12) :
    ∃ p : Pile, p.rest = 2016 * 24 + (11 - k.val) ∧ p.total = 2016 * 24 + 38 + k.val := by
  obtain ⟨S, _, hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 2016))) (n := 11 - k.val)
    (by rw [card_univ, Fintype.card_fin]; omega)
  let p : Pile := {
    light := 2 * k.val + 2
    heavy := 25
    middle := fun i => 24 + if i ∈ S then 1 else 0
    pos := by omega
    cap := by decide
    bounds := by intro i; split <;> omega }
  have hr : p.rest = 2016 * 24 + (11 - k.val) := by
    simp [Pile.rest, p, sum_add_distrib, sum_ite_mem, hc]
  refine ⟨p, hr, ?_⟩
  rw [Pile.total, hr]
  change _ + (2 * k.val + 2) + 25 = _
  omega

public theorem solution : Possible 12 ∧ ∀ n, Possible n → n ≤ 12 := by
  refine ⟨?_, fun _ h => upper h⟩
  choose p hp using example_pile
  refine ⟨p, ?_, ?_⟩
  · intro i j hij
    dsimp at hij
    rw [(hp i).2, (hp j).2] at hij
    exact Fin.ext (by omega)
  · intro i j h
    rw [(hp i).2, (hp j).2] at h
    rw [(hp i).1, (hp j).1]
    omega

end Bariz.Turkey.GTST2018.P4
