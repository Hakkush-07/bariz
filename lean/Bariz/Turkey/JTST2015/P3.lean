module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Turkey JBMO Team Selection Test 2015, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261875p6553976)

## Restatement

There are $2015$ cities. Exactly one airline operates a direct two-way flight
between each pair of cities. For every three cities, the three flights between
them are operated by three different airlines. What is the smallest possible
number of airlines?

## Solution

**Answer.** $2015$.

The $2014$ flights from any one city must all use different airlines. If there
were only $2014$ airlines, each one would serve every city exactly once. Its
flights would then partition the $2015$ cities into pairs, which is impossible.

Number the cities and airlines from $0$ to $2014$. Give the flight between
$i$ and $j$ to airline $i+j$ modulo $2015$. For fixed $i$ these sums are
distinct as $j$ varies, so the condition holds. $\square$
-/

namespace Bariz.Turkey.JTST2015.P3

open Finset

/-- At a fixed city, the airline determines the other endpoint uniquely. -/
@[expose] public def Possible (n k : ℕ) : Prop :=
  ∃ f : Fin n → Fin n → Fin k, (∀ i j, f i j = f j i) ∧
    ∀ i j l, j ≠ i → l ≠ i → f i j = f i l → j = l

private lemma pairs {n : ℕ} (p : Fin n → Fin n) (h : Function.Involutive p)
    (ne : ∀ i, p i ≠ i) : ∃ a, n = a + a := by
  let w (i : Fin n) : ℕ := if i < p i then 1 else 0
  have double : (∑ i, w (p i)) = ∑ i, w i := Equiv.sum_comp (h.toPerm p) w
  have one (i) : w i + w (p i) = 1 := by
    unfold w
    rw [h i]
    rcases (ne i).lt_or_gt with e | e <;> simp [e, e.not_gt]
  refine ⟨∑ i, w i, ?_⟩
  have total := sum_const_nat (s := univ) (fun i _ => one i)
  rw [sum_add_distrib, double, card_univ, Fintype.card_fin, mul_one] at total
  exact total.symm

public theorem minimum (n : ℕ) (hn : 3 ≤ n) (odd : n % 2 = 1) :
    Possible n n ∧ ∀ k, Possible n k → n ≤ k := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨⟨(· + ·), add_comm, fun _ _ _ _ _ h => add_left_cancel h⟩, ?_⟩
  rintro k ⟨f, sym, inj⟩
  by_contra! small
  have all (i : Fin n) : (univ.erase i).image (f i) = univ := by
    have hi : Set.InjOn (f i) ↑(univ.erase i) :=
      fun j hj l hl => inj i j l (mem_erase.mp hj).1 (mem_erase.mp hl).1
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hi, card_erase_of_mem (mem_univ _), card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let c := f 0 1
  have partner (i : Fin n) : ∃ j, j ≠ i ∧ f i j = c := by
    obtain ⟨j, hj, eq⟩ := mem_image.mp
      (show c ∈ (univ.erase i).image (f i) by rw [all]; exact mem_univ _)
    exact ⟨j, (mem_erase.mp hj).1, eq⟩
  choose p ne hp using partner
  have invol : Function.Involutive p := fun i =>
    inj (p i) _ _ (ne (p i)) (ne i).symm (by rw [hp, sym (p i) i, hp])
  obtain ⟨a, ha⟩ := pairs p invol ne
  omega

public theorem solution : Possible 2015 2015 ∧ ∀ k, Possible 2015 k → 2015 ≤ k :=
  minimum 2015 (by decide) (by decide)

end Bariz.Turkey.JTST2015.P3
