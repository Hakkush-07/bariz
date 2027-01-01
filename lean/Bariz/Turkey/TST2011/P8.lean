module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Turkey Team Selection Test 2011, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419819p2370456)

## Restatement

Between each pair of the $2011$ cities of Graphistan there is exactly one
flight, in one direction. Find the largest integer $k$ such that if the
numbers of departures and arrivals at each city differ by at most $k$,
then one can travel from any city to any other.

## Solution

**Answer.** $1005$.

Suppose some city cannot reach all the others. Put the cities it can reach,
including itself, in $A$ and the remaining cities in $B$. All flights
between the two groups go from $B$ to $A$. In each group, departures and
arrivals within the group cancel in the sum. The average excess of arrivals
in $A$ is therefore $|B|$, and the average excess of departures in $B$
is $|A|$. One of these is at least $1006$.

For equality take groups of $1005$ and $1006$ cities with the same one-way
rule between groups. Arrange $1005$ cities of each group in a circle, with
a flight from each to the next $502$. In the larger group let the extra
city send $503$ flights and receive $502$. The difference at each city
is at most $1006$, but the smaller group cannot reach the larger. $\square$

## Formalization

Each flight contributes $1$ at its origin and $-1$ at its destination.
The signed row sum is the number of departures minus the number of arrivals.
-/

namespace Bariz.Turkey.TST2011.P8

open Finset Relation

variable {V : Type} [Fintype V]

public structure Tournament (f : V → V → ℤ) : Prop where
  reverse : ∀ x y, f x y = -f y x
  unit : ∀ x y, x ≠ y → f x y = 1 ∨ f x y = -1

@[expose] public def Guarantees (k : ℤ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = 2011 →
    ∀ f : V → V → ℤ, Tournament f → (∀ x, |∑ y, f x y| ≤ k) →
      ∀ x y, ReflTransGen (fun i j => f i j = 1) x y

private lemma cut [DecidableEq V] {f : V → V → ℤ} (rev : ∀ x y, f x y = -f y x)
    (small : ∀ x, |∑ y, f x y| ≤ 1005) (S : Finset V) (ne : S.Nonempty)
    (lost : ∀ x ∈ S, ∀ y ∈ Sᶜ, f x y = -1) : Sᶜ.card ≤ 1005 := by
  have zero : ∑ x ∈ S, ∑ y ∈ S, f x y = 0 := by
    have e : ∑ x ∈ S, ∑ y ∈ S, f x y = -(∑ x ∈ S, ∑ y ∈ S, f x y) := by
      conv_rhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => rev x y
    omega
  obtain ⟨x, hx, h⟩ : ∃ x ∈ S, ∑ y ∈ S, f x y ≤ 0 := by
    by_contra! no
    exact (sum_pos no ne).ne' zero
  have t := sum_add_sum_compl S (f x)
  rw [sum_congr (s₁ := Sᶜ) rfl (lost x hx), sum_const, nsmul_eq_mul] at t
  have := (abs_le.mp (small x)).1
  omega

private lemma lower : Guarantees 1005 := by
  classical
  intro V _ count f tour h x y
  by_contra no
  let S := univ.filter (ReflTransGen (fun i j => f i j = 1) x)
  have out (a) (ha : a ∈ S) (b) (hb : b ∈ Sᶜ) : f a b = -1 := by
    have ne : a ≠ b := by rintro rfl; exact mem_compl.mp hb ha
    exact (tour.unit a b ne).resolve_left fun step => mem_compl.mp hb
      (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.tail step⟩)
  have a := cut tour.reverse h S ⟨x, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩ out
  have b := cut (f := fun i j => f j i) (fun i j => tour.reverse j i)
    (fun i => by
      simp only [fun j => tour.reverse j i, sum_neg_distrib, abs_neg]
      exact h i)
    Sᶜ ⟨y, mem_compl.mpr fun hy => no (mem_filter.mp hy).2⟩
    (fun i hi j hj => out j (by simpa using hj) i hi)
  rw [compl_compl] at b
  have := card_add_card_compl S
  omega

private abbrev Z := ZMod 1005
private def sign (t : Z) : ℤ := if t = 0 then 0 else if t.val ≤ 502 then 1 else -1

private lemma neg (t : Z) : sign (-t) = -sign t := by
  by_cases h : t = 0
  · simp [h, sign]
  have : NeZero t := ⟨h⟩
  simp only [sign, neg_eq_zero, h, ite_false, ZMod.val_neg_of_ne_zero]
  split_ifs <;> omega

private lemma balanced (x : Z) : ∑ y : Z, sign (y - x) = 0 := by
  have h := Fintype.sum_equiv (Equiv.subLeft (x + x)) (fun y => sign (y - x))
    (fun y => -sign (y - x)) (by
      intro y
      change sign (y - x) = -sign (x + x - y - x)
      rw [show x + x - y - x = -(y - x) by abel, neg, neg_neg])
  rw [sum_neg_distrib] at h
  omega

private abbrev Cities := Z ⊕ Option Z

private def extra (x : Z) : ℤ := if x = 0 then 1 else sign x

private def schedule : Cities → Cities → ℤ
  | .inl x, .inl y => sign (y - x)
  | .inr (some x), .inr (some y) => sign (y - x)
  | .inl _, .inr _ => -1
  | .inr _, .inl _ => 1
  | .inr none, .inr (some x) => extra x
  | .inr (some x), .inr none => -extra x
  | .inr none, .inr none => 0

private lemma example_ok : Tournament schedule := by
  have rev (x y : Z) : sign (y - x) = -sign (x - y) := by rw [← neg, neg_sub]
  have e (x : Z) : extra x = 1 ∨ extra x = -1 := by
    unfold extra sign
    split_ifs <;> simp_all
  have u (x y : Z) (h : x ≠ y) : sign (y - x) = 1 ∨ sign (y - x) = -1 := by
    simp only [sign, sub_ne_zero.mpr h.symm, ite_false]
    split <;> simp
  constructor
  · rintro (x | (_ | x)) (y | (_ | y)) <;> simp only [schedule] <;> first | exact rev _ _ | simp
  · rintro (x | (_ | x)) (y | (_ | y)) ne <;>
      simp only [schedule, ne_eq, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq] at ne ⊢
    all_goals
      first
      | exact u _ _ ne
      | exact e _
      | solve | simp
      | exact (ne trivial).elim
      | have := e x; omega

private lemma example_bound (x : Cities) : |∑ y, schedule x y| ≤ 1006 := by
  have es : ∑ i : Z, extra i = 1 := by
    have h (i : Z) : extra i = sign i + if i = 0 then 1 else 0 := by
      by_cases hz : i = 0 <;> simp [extra, hz, sign]
    have b := balanced 0
    simp only [sub_zero] at b
    simp [h, sum_add_distrib, b]
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  rcases x with x | (_ | x) <;>
    simp only [schedule, balanced, es, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  all_goals first | decide | unfold extra sign; split_ifs <;> decide

public theorem solution : IsGreatest {k | Guarantees k} 1005 := by
  refine ⟨lower, fun k hk => ?_⟩
  by_contra! h
  have r := hk Cities (by simp [Cities, Z, ZMod.card]) schedule example_ok
    (fun x => (example_bound x).trans (by omega)) (.inl 0) (.inr none)
  have stay (y : Cities) (p : ReflTransGen (fun i j => schedule i j = 1) (.inl 0) y) :
      ∃ i, y = .inl i := by
    induction p with
    | refl => exact ⟨_, rfl⟩
    | @tail a b _ step ih =>
      obtain ⟨i, rfl⟩ := ih
      cases b with
      | inl j => exact ⟨j, rfl⟩
      | inr j => simp [schedule] at step
  obtain ⟨_, e⟩ := stay _ r
  contradiction

end Bariz.Turkey.TST2011.P8
