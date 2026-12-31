module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Turkey Mathematical Olympiad 2011, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h450643p2535052)

## Restatement

Two countries have $2011$ cities each. There is exactly one two-way flight
between each pair of cities in different countries and no domestic flight.
At most $19$ airlines serve any one city. Find the largest $k$ for which we
can always choose one airline and $k$ cities so that it is possible to travel
between any two of the chosen cities using only that airline.

## Solution

**Answer.** $212$.

For each flight $xy$, count the cities served from $x$ by its airline and the
cities served from $y$ by the same airline. These two sets are disjoint,
and we can travel between any two of their cities using that airline via
$x$ and $y$.

At a fixed city, let $d_1,\ldots,d_{19}$ be the numbers of flights of the
different airlines, allowing zeros. This city contributes
$$
d_1^2+\cdots+d_{19}^2\ge\frac{2011^2}{19}
$$
to the sum of our counts over all flights. There are $2\cdot2011$ cities and
$2011^2$ flights, so the average count is at least $2\cdot2011/19>211$.

Conversely, divide the cities of each country into $19$ groups of at most
$106$ cities. Assign a different airline to each pair of groups from opposite
countries. Each city is served by $19$ airlines and each airline serves at
most $212$ cities. $\square$
-/

namespace Bariz.Turkey.MO2011.P6

open Finset Relation

public abbrev City := Fin 2011 ⊕ Fin 2011
public abbrev Airline := ℕ × ℕ
public abbrev Schedule := Fin 2011 → Fin 2011 → Airline

@[expose] public def Allowed (f : Schedule) : Prop :=
  (∀ x, (univ.image (f x)).card ≤ 19) ∧ (∀ y, (univ.image fun x => f x y).card ≤ 19)

public inductive Flight (f : Schedule) (c : Airline) : City → City → Prop where
  | out {x y} (h : f x y = c) : Flight f c (.inl x) (.inr y)
  | back {x y} (h : f x y = c) : Flight f c (.inr y) (.inl x)

@[expose] public def Guaranteed (k : ℕ) : Prop :=
  ∀ f : Schedule, Allowed f → ∃ (c : Airline) (S : Finset City), k ≤ S.card ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → TransGen (Flight f c) x y

private def neighbours (g : Fin 2011 → Airline) (c : Airline) :=
  univ.filter fun i => g i = c

private lemma contribution (g : Fin 2011 → Airline) (h : (univ.image g).card ≤ 19) :
    2011 ^ 2 ≤ 19 * ∑ i, (neighbours g (g i)).card := by
  let C := univ.image g
  let d := fun c => (neighbours g c).card
  have mem (i) (hi : i ∈ univ) : g i ∈ C := mem_image_of_mem g hi
  have total : ∑ c ∈ C, d c = 2011 :=
    (card_eq_sum_card_fiberwise (f := g) (s := univ) (t := C) mem).symm.trans (by simp)
  have cs := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℕ)) d
  simp only [one_mul, total, one_pow, sum_const, smul_eq_mul, mul_one] at cs
  refine cs.trans (Nat.mul_le_mul h ?_)
  rw [← sum_fiberwise_of_maps_to mem (fun i => (neighbours g (g i)).card)]
  apply sum_le_sum
  intro c _
  rw [sq, show d c * d c = ∑ _i ∈ neighbours g c, d c by simp [d]]
  exact sum_le_sum fun i hi => le_of_eq (by rw [(mem_filter.mp hi).2])

private lemma good_flight (f : Schedule) (h : Allowed f) :
    ∃ x y, 212 ≤ (neighbours (fun i => f i y) (f x y)).card +
      (neighbours (f x) (f x y)).card := by
  by_contra! small
  let a (x y) := (neighbours (fun i => f i y) (f x y)).card
  let b (x y) := (neighbours (f x) (f x y)).card
  have ha : (∑ _y : Fin 2011, 2011 ^ 2) ≤ 19 * ∑ x, ∑ y, a x y := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun y _ => contribution (fun i => f i y) (h.2 y)
  have hb : (∑ _x : Fin 2011, 2011 ^ 2) ≤ 19 * ∑ x, ∑ y, b x y := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => contribution (f x) (h.1 x)
  have hc : (∑ x, ∑ y, (a x y + b x y)) ≤ ∑ _x : Fin 2011, ∑ _y : Fin 2011, 211 :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => Nat.le_of_lt_succ (small x y)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib] at ha hb hc
  omega

private lemma lower : Guaranteed 212 := by
  intro f h
  obtain ⟨x, y, count⟩ := good_flight f h
  let A := neighbours (fun i => f i y) (f x y)
  let B := neighbours (f x) (f x y)
  refine ⟨f x y, A.disjSum B, by rw [card_disjSum]; exact count, ?_⟩
  intro u hu v hv _
  rcases mem_disjSum.mp hu with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    rcases mem_disjSum.mp hv with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact .head (.out (mem_filter.mp hi).2) (.single (.back (mem_filter.mp hj).2))
  · exact .head (.out (mem_filter.mp hi).2)
      (.head (.back rfl) (.single (.out (mem_filter.mp hj).2)))
  · exact .head (.back (mem_filter.mp hi).2)
      (.head (.out rfl) (.single (.back (mem_filter.mp hj).2)))
  · exact .head (.back (mem_filter.mp hi).2) (.single (.out (mem_filter.mp hj).2))

private def group (x : Fin 2011) := x.val / 106
private def blocks : Schedule := fun x y => (group x, group y)

private lemma valid : Allowed blocks := by
  have le : (univ.image group).card ≤ 19 := by
    apply le_trans (card_le_card (t := range 19) ?_) (card_range _).le
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rw [mem_range]
    unfold group
    omega
  constructor
  · intro x
    change (univ.image ((fun j => (group x, j)) ∘ group)).card ≤ _
    rw [← image_image]
    exact card_image_le.trans le
  · intro y
    change (univ.image ((fun i => (i, group y)) ∘ group)).card ≤ _
    rw [← image_image]
    exact card_image_le.trans le

private def served (c : Airline) : City → Prop
  | .inl x => group x = c.1
  | .inr y => group y = c.2

private lemma departure {c : Airline} {x y : City} (h : TransGen (Flight blocks c) x y) :
    served c x := by
  induction h with
  | single e =>
    cases e with
    | out eq => exact congrArg Prod.fst eq
    | back eq => exact congrArg Prod.snd eq
  | tail _ _ ih => exact ih

private lemma capacity (i : ℕ) : (univ.filter fun x => group x = i).card ≤ 106 := by
  apply le_trans (card_le_card_of_injOn (fun x => x.val % 106) (t := range 106) ?_ ?_)
    (card_range _).le
  · exact fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro x hx y hy he
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    unfold group at eq
    change x.val % 106 = y.val % 106 at he
    exact Fin.ext (by omega)

public theorem solution : IsGreatest {k | Guaranteed k} 212 := by
  refine ⟨lower, ?_⟩
  intro k hk
  obtain ⟨c, S, size, routes⟩ := hk blocks valid
  by_contra! h
  let A := univ.filter fun x => group x = c.1
  let B := univ.filter fun y => group y = c.2
  have sub : S ⊆ A.disjSum B := by
    intro x hx
    obtain ⟨y, hy, ne⟩ := exists_mem_ne (s := S) (by omega) x
    have h₁ := departure (routes x hx y hy ne.symm)
    cases x with
    | inl i => exact mem_disjSum.mpr (.inl ⟨i, mem_filter.mpr ⟨mem_univ _, h₁⟩, rfl⟩)
    | inr j => exact mem_disjSum.mpr (.inr ⟨j, mem_filter.mpr ⟨mem_univ _, h₁⟩, rfl⟩)
  have cnt := card_le_card sub
  rw [card_disjSum] at cnt
  exact (Nat.not_le_of_lt h) (size.trans (cnt.trans (Nat.add_le_add (capacity _) (capacity _))))

end Bariz.Turkey.MO2011.P6
