module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2015, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1285741p6777975)

## Restatement

At a party with $2015$ guests, each pair of guests shakes hands at most once.
Among any five guests there are at most six handshakes. What is the greatest
possible total number of handshakes?

## Solution

**Answer.** $1007\cdot1008$.

We prove that the maximum for $n\ge5$ guests is $\lfloor n^2/4\rfloor$.
Split the guests into two groups as equal in size as possible and have
everyone shake hands with everyone in the other group. This works, since
the five guests split into groups of sizes $r$ and $5-r$, and $r(5-r)\le6$.

For the upper bound we use induction, the case $n=5$ being immediate.
We claim that some guest shakes hands with at most $\lfloor n/2\rfloor$
others. Removing that guest and using induction will give the bound since
$$
\left\lfloor\frac{(n-1)^2}4\right\rfloor+\left\lfloor\frac n2\right\rfloor
=\left\lfloor\frac{n^2}4\right\rfloor.
$$

Suppose otherwise. Any two guests have a common neighbour, so we can find
three guests who all shook hands with one another. For each remaining
guest $x$ let $d_x$ be the number of these three who shook hands with $x$.
For distinct $x,y$ we have $d_x+d_y\le3$ by the five-guest condition.

Thus $\sum d_x\le n-2$. Indeed, if one term is $3$ all others are zero,
and otherwise at most one term is $2$ and the others are at most $1$.
The sum of the degrees of our three guests is therefore at most $6+n-2=n+4$.
But $3(\lfloor n/2\rfloor+1)>n+4$ for $n\ge6$, a contradiction. $\square$
-/

namespace Bariz.Turkey.GTST2015.P6

open Finset

public abbrev Graph := ℕ → ℕ → ℕ

public structure Simple (G : Graph) : Prop where
  sym : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = 0
  bit : ∀ i j, G i j ≤ 1

@[expose] public def degree (G : Graph) (S : Finset ℕ) (i : ℕ) := ∑ j ∈ S, G i j

/-- Each handshake contributes twice. -/
@[expose] public def total (G : Graph) (S : Finset ℕ) := ∑ i ∈ S, degree G S i

@[expose] public def Valid (G : Graph) (S : Finset ℕ) : Prop :=
  Simple G ∧ ∀ T ⊆ S, T.card = 5 → total G T ≤ 12

variable {G : Graph} {S T : Finset ℕ} {i j k : ℕ}

private lemma addGuest (g : Simple G) (hi : i ∉ S) :
    total G (insert i S) = total G S + 2 * degree G S i := by
  have step (j) : degree G (insert i S) j = G i j + degree G S j := by
    rw [degree, sum_insert hi, g.sym j i]
    rfl
  unfold total
  rw [sum_insert hi, step, g.loop, zero_add]
  simp_rw [step, sum_add_distrib]
  unfold degree
  omega

private lemma limit (f : ℕ → ℕ) (h : 2 ≤ T.card) (h₃ : ∀ x ∈ T, f x ≤ 3)
    (pair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x + f y ≤ 3) :
    ∑ x ∈ T, f x ≤ T.card + 1 := by
  by_cases large : ∃ x ∈ T, 2 ≤ f x
  · obtain ⟨x,hx,ge⟩ := large
    rw [← sum_erase_add _ f hx]
    have each (y) (hy : y ∈ T.erase x) :=
      pair y (mem_erase.mp hy).2 x hx (mem_erase.mp hy).1
    rcases le_or_gt (f x) 2 with lo | hi
    · have le : ∑ y ∈ T.erase x, f y ≤ ∑ _y ∈ T.erase x, 1 :=
        sum_le_sum fun y hy => by have := each y hy; omega
      simp at le
      have := card_erase_add_one hx
      omega
    · rw [sum_eq_zero (fun y hy => by have := each y hy; omega)]
      have := h₃ x hx
      omega
  · push Not at large
    have le : ∑ x ∈ T, f x ≤ ∑ _x ∈ T, 1 :=
      sum_le_sum fun x hx => Nat.le_of_lt_succ (large x hx)
    exact le.trans (show (∑ _x ∈ T, 1) ≤ T.card + 1 by simp)

private lemma triangle (h : Valid G S) (size : 6 ≤ S.card)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ij : G i j = 1) (ik : G i k = 1) (jk : G j k = 1) :
    degree G S i + degree G S j + degree G S k ≤ S.card + 4 := by
  have g := h.1
  have ne (u v) (e : G u v = 1) : u ≠ v := by
    rintro rfl
    rw [g.loop] at e
    contradiction
  have jk' : j ∉ ({k} : Finset ℕ) := by simp [ne _ _ jk]
  have ij' : i ∉ ({j,k} : Finset ℕ) := by simp [ne _ _ ij, ne _ _ ik]
  let A : Finset ℕ := {i,j,k}
  have sub : A ⊆ S := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have card : A.card = 3 := by
    unfold A
    rw [card_insert_of_notMem ij', card_insert_of_notMem jk', card_singleton]
  let d x := degree G A x
  have six : total G A = 6 := by
    unfold A
    rw [addGuest g ij', addGuest g jk']
    simp [total, degree, g.loop, sum_insert jk', ij, ik, jk]
  have sum : (∑ x ∈ S, d x) = degree G S i + degree G S j + degree G S k := by
    have term (x) : d x = G i x + G j x + G k x := by
      unfold d degree A
      rw [sum_insert ij', sum_insert jk', sum_singleton, g.sym x i, g.sym x j, g.sym x k,
        add_assoc]
    simp_rw [term, sum_add_distrib]
    rfl
  have small (x) (_ : x ∈ S \ A) : d x ≤ 3 := by
    unfold d degree A
    rw [sum_insert ij', sum_insert jk', sum_singleton]
    have := g.bit x i
    have := g.bit x j
    have := g.bit x k
    omega
  have pair (x) (hx : x ∈ S \ A) (y) (hy : y ∈ S \ A) (xy : x ≠ y) :
      d x + d y ≤ 3 := by
    obtain ⟨xs, xa⟩ := mem_sdiff.mp hx
    obtain ⟨ys, ya⟩ := mem_sdiff.mp hy
    have miss : x ∉ insert y A := by simp [xa, xy]
    have cap := h.2 _ (insert_subset xs (insert_subset ys sub)) (by
      rw [card_insert_of_notMem miss, card_insert_of_notMem ya, card])
    rw [addGuest g miss, addGuest g ya, six] at cap
    unfold degree at cap
    rw [sum_insert ya] at cap
    unfold d degree
    omega
  have count := card_sdiff_add_card_eq_card sub
  have le := limit d (T := S \ A) (by omega) small pair
  have split := sum_sdiff sub (f := d)
  rw [sum, show (∑ x ∈ A, d x) = 6 from six] at split
  omega

private lemma lowDegree (h : Valid G S) (size : 6 ≤ S.card) :
    ∃ v ∈ S, degree G S v ≤ S.card / 2 := by
  by_contra! high
  have common (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      ∃ k ∈ S, G i k = 1 ∧ G j k = 1 := by
    by_contra! none
    have le : ∑ k ∈ S, (G i k + G j k) ≤ ∑ _k ∈ S, 1 := by
      refine sum_le_sum fun k hk => ?_
      have := h.1.bit i k
      have := h.1.bit j k
      have ex := none k hk
      omega
    rw [sum_add_distrib] at le
    have a := high i hi
    have b := high j hj
    unfold degree at a b
    simp at le
    omega
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j, hj, ij, _⟩ := common i hi i hi
  obtain ⟨k, hk, ik, jk⟩ := common i hi j hj
  have := triangle h size hi hj hk ij ik jk
  have := high i hi
  have := high j hj
  have := high k hk
  omega

private lemma next (n : ℕ) :
    2 * (n / 2) * ((n + 1) / 2) + 2 * ((n + 1) / 2) =
      2 * ((n + 1) / 2) * ((n + 2) / 2) := by
  rw [show (n + 2) / 2 = n / 2 + 1 by omega]
  ring

public theorem bound (G : Graph) (S : Finset ℕ) (h : Valid G S) (size : 5 ≤ S.card) :
    total G S ≤ 2 * (S.card / 2) * ((S.card + 1) / 2) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases five : S.card = 5
    · rw [five]
      exact h.2 S (Subset.refl _) five
    obtain ⟨v, hv, low⟩ := lowDegree h (by omega)
    have smaller : Valid G (S.erase v) :=
      ⟨h.1, fun T sub => h.2 T (sub.trans (erase_subset _ _))⟩
    have count := card_erase_add_one hv
    have ind := ih _ (erase_ssubset hv) smaller (by omega)
    have split := addGuest h.1 (notMem_erase v S)
    rw [insert_erase hv] at split
    have eq : degree G (S.erase v) v = degree G S v := by
      simpa [h.1.loop, degree] using sum_erase_add S (G v) hv
    rw [split, eq, ← count, ← next]
    exact Nat.add_le_add ind (Nat.mul_le_mul_left 2 (by rwa [count]))

-- In the bipartite construction a guest shakes hands with the whole other group.
private def across (m i j : ℕ) : ℕ :=
  if i < m then (if j < m then 0 else 1) else (if j < m then 1 else 0)

private lemma bipartite (m : ℕ) (S : Finset ℕ) :
    total (across m) S =
      2 * (S.filter fun i => i < m).card * (S.filter fun i => ¬i < m).card := by
  let L := S.filter fun i => i < m
  let R := S.filter fun i => ¬i < m
  have left (i) (hi : i ∈ L) : degree (across m) S i = R.card := by
    simp [degree, across, (mem_filter.mp hi).2, R, sum_ite]
  have right (i) (hi : i ∈ R) : degree (across m) S i = L.card := by
    simp [degree, across, (mem_filter.mp hi).2, L]
  have eq : total (across m) S = L.card * R.card + R.card * L.card := by
    unfold total
    rw [← sum_filter_add_sum_filter_not S (fun i => i < m), sum_const_nat left,
      sum_const_nat right]
  rw [eq]
  change L.card * R.card + R.card * L.card = 2 * L.card * R.card
  ring

private lemma allowed (m : ℕ) (S : Finset ℕ) : Valid (across m) S := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    unfold across
    split_ifs <;> rfl
  · intro i
    unfold across
    split_ifs <;> rfl
  · intro i j
    unfold across
    split_ifs <;> decide
  · intro T _ ht
    rw [bipartite]
    have size := card_filter_add_card_filter_not (s := T) fun i => i < m
    rw [ht] at size
    generalize (T.filter fun i => i < m).card = a at *
    generalize (T.filter fun i => ¬i < m).card = b at *
    have cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

public theorem maximum (n : ℕ) (hn : 5 ≤ n) :
    (∀ G, Valid G (range n) → total G (range n) ≤ 2 * (n / 2) * ((n + 1) / 2)) ∧
    ∃ G, Valid G (range n) ∧ total G (range n) = 2 * (n / 2) * ((n + 1) / 2) := by
  refine ⟨fun G h => ?_, across (n / 2), allowed _ _, ?_⟩
  · simpa only [card_range] using bound G _ h (by rwa [card_range])
  · rw [bipartite]
    have eq : (range n).filter (fun i => i < n / 2) = range (n / 2) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    have split := card_filter_add_card_filter_not (s := range n) fun i => i < n / 2
    rw [eq, card_range, card_range] at split
    rw [eq, card_range, show ((range n).filter fun i => ¬i < n / 2).card = (n + 1) / 2 by omega]

public theorem solution :
    (∀ G, Valid G (range 2015) → total G (range 2015) ≤ 2 * (1007 * 1008)) ∧
    ∃ G, Valid G (range 2015) ∧ total G (range 2015) = 2 * (1007 * 1008) :=
  maximum 2015 (by decide)

end Bariz.Turkey.GTST2015.P6
