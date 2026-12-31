module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max

/-!
# Turkey JBMO Team Selection Test 2013, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536629p3082230)

## Restatement

Between every two of $2013$ cities there is a direct flight in exactly one
direction. At least one flight departs from each city. Find the largest $k$
such that, however the flights are arranged, there are $k$ cities each of
which can be reached from every city using at most two flights. A passenger
already at the destination needs no flights.

## Solution

**Answer.** $3$.

Call a city a hub if it is reachable from every city in at most two flights.
We claim that from each city $X$ there is a direct flight to a hub.

Among the cities to which $X$ flies, choose $Y$ with the largest number of
incoming flights. Suppose some city $Z$ cannot reach $Y$ in at most two
flights. Then $Y$ flies to $Z$. Moreover, every city flying to $Y$ also
flies to $Z$, since otherwise $Z$ could use that city to reach $Y$.
In particular $X$ flies to $Z$, and $Z$ has more incoming flights than $Y$,
a contradiction.

Now take a hub $A$, a hub $B$ to which $A$ flies and a hub $C$ to which
$B$ flies. These three hubs are distinct, since $A$ cannot fly to $B$ and
$B$ to $A$.

Conversely, arrange three cities in a directed cycle, with all flights
between these cities and the others directed into the cycle. Orient the
remaining flights arbitrarily. No city outside the cycle can be reached
from inside it, so there are just three hubs. $\square$
-/

namespace Bariz.Turkey.JTST2013.P8

open Finset

/-- Cities are numbered from 0 to n − 1. -/
@[expose] public def Flights (n : ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  (∀ x < n, ¬ E x x) ∧
  (∀ x < n, ∀ y < n, x ≠ y → (E x y ↔ ¬ E y x)) ∧
  ∀ x < n, ∃ y < n, E x y

@[expose] public def Hub (n : ℕ) (E : ℕ → ℕ → Prop) (y : ℕ) : Prop :=
  ∀ x < n, x = y ∨ E x y ∨ ∃ z < n, E x z ∧ E z y

@[expose] public def Guaranteed (n k : ℕ) : Prop :=
  ∀ E, Flights n E → ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ y ∈ S, y < n ∧ Hub n E y

variable {n x : ℕ} {E : ℕ → ℕ → Prop}

private lemma next (h : Flights n E) (hx : x < n) : ∃ y < n, E x y ∧ Hub n E y := by
  classical
  let out := (range n).filter (E x)
  let incoming (y : ℕ) := (range n).filter (fun i => E i y)
  obtain ⟨u, hu, xu⟩ := h.2.2 x hx
  have nonempty : out.Nonempty := ⟨u, mem_filter.mpr ⟨mem_range.mpr hu, xu⟩⟩
  obtain ⟨y, hy, best⟩ := exists_max_image out (fun i => (incoming i).card) nonempty
  obtain ⟨ny, xy⟩ := mem_filter.mp hy
  have ly := mem_range.mp ny
  refine ⟨y, ly, xy, fun z hz => ?_⟩
  by_contra! bad
  have yz : E y z := (h.2.1 y ly z hz bad.1.symm).mpr bad.2.1
  have send (i : ℕ) (hi : i < n) (iy : E i y) : E i z := by
    have ne : i ≠ z := by rintro rfl; exact bad.2.1 iy
    exact (h.2.1 i hi z hz ne).mpr (fun zi => bad.2.2 i hi zi iy)
  have xz : z ∈ out := mem_filter.mpr ⟨mem_range.mpr hz, send x hx xy⟩
  have sub : incoming y ⊆ incoming z := by
    intro i hi
    obtain ⟨a, b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a, send i (mem_range.mp a) b⟩
  have strict : incoming y ⊂ incoming z := (ssubset_iff_of_subset sub).mpr
    ⟨y, mem_filter.mpr ⟨ny, yz⟩, fun e => h.1 y ly (mem_filter.mp e).2⟩
  exact (card_lt_card strict).not_ge (best z xz)

private lemma three (hn : 3 ≤ n) : Guaranteed n 3 := by
  intro E h
  obtain ⟨a, ha, _, A⟩ := next h (by omega : 0 < n)
  obtain ⟨b, hb, ab, B⟩ := next h ha
  obtain ⟨c, hc, bc, C⟩ := next h hb
  have nab : a ≠ b := by rintro rfl; exact h.1 a ha ab
  have nbc : b ≠ c := by rintro rfl; exact h.1 b hb bc
  have nac : a ≠ c := by rintro rfl; exact (h.2.1 a ha b hb nab).mp ab bc
  refine ⟨{a, b, c}, ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [nab, nac]), card_pair nbc]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

private def cycle (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (3 ≤ i ∧ j < i)

private lemma terminal (hn : 3 ≤ n) : Flights n cycle := by
  unfold Flights cycle
  refine ⟨by intros; omega, by intros; omega, fun i hi => ?_⟩
  by_cases h : i < 2
  · exact ⟨i + 1, by omega, by omega⟩
  · exact ⟨0, by omega, by omega⟩

public theorem tournament (n : ℕ) (hn : 3 ≤ n) : IsGreatest {k | Guaranteed n k} 3 := by
  refine ⟨three hn, ?_⟩
  intro k hk
  obtain ⟨S, bound, good⟩ := hk cycle (terminal hn)
  have sub : S ⊆ range 3 := by
    intro y hy
    apply mem_range.mpr
    rcases (good y hy).2 0 (by omega) with e | e | ⟨z, _, a, b⟩
    · omega
    · unfold cycle at e
      omega
    · unfold cycle at a b
      omega
  exact bound.trans ((card_le_card sub).trans_eq (card_range 3))

public theorem solution : IsGreatest {k | Guaranteed 2013 k} 3 := tournament 2013 (by decide)

end Bariz.Turkey.JTST2013.P8
