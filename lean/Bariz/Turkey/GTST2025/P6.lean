module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2025, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3496651p33954206)

## Restatement

In a chess tournament with $200$ participants, $700$ matches are arranged so that
among any $100$ participants at least $N$ matches are played. Determine the largest
possible value of $N$.

## Solution

**Answer.** $150$.

More generally, with $2gk$ players and $g\binom{2k}{2}$ matches,
we can guarantee exactly $g\binom{k}{2}$ matches among any $gk$ players.

**Upper bound.** Let $h(A)$ count the games played within $A$. Choose a half $A$
minimizing $h(A)$ and call the other half $B$. For any player $x$, write $d(x)$ for
the number of games they play against members of $A$.

For $a\in A$ and $b\in B$, swapping them loses $d(a)$ games and gains at most
$d(b)$ games. By minimality, $d(a)\le d(b)$.

If every player in $A$ has degree at most $k-1$, then
$$
2h(A)=\sum_{a\in A}d(a)\le gk(k-1).
$$
Otherwise every player in $B$ plays at least $k$ games against $A$. This accounts
for at least $gk^2$ games between the halves. Since $h(A)\le h(B)$,
$$
2h(A)\le h(A)+h(B)\le g\binom{2k}{2}-gk^2=2g\binom{k}{2}.
$$

**Construction.** Divide the players into $g$ groups of $2k$. Each pair in the same
group plays once, and there are no other games. If we select $r_i$ players from
group $i$ with $\sum r_i=gk$, then $\sum (r_i-k)^2\ge 0$ gives
$$
\sum_i\binom{r_i}{2}
=\frac{\sum_i r_i^2-gk}{2}\ge\frac{gk^2-gk}{2}=g\binom{k}{2}.
$$
Taking $g=25$ and $k=4$ gives $25$ groups of eight, $25\cdot28=700$ games,
and a guarantee of $25\cdot6=150$. The upper bound allows rematches.
The construction uses none. $\square$
-/

namespace Bariz.Turkey.GTST2025.P6

open Finset

/-- Each entry counts games between two players. The diagonal is zero. -/
public structure Schedule (n : ℕ) where
  games : Fin n → Fin n → ℕ
  symm : ∀ a b, games a b = games b a
  noLoops : ∀ a, games a a = 0

variable {n g k : ℕ} {A : Finset (Fin n)} {a b : Fin n}

/-- Number of matches played by $a$ against members of $A$. -/
@[expose] public def Schedule.degree (G : Schedule n) (A : Finset (Fin n)) (a : Fin n) : ℕ :=
  ∑ b ∈ A, G.games a b

/-- Summing degrees counts each internal match from both ends. -/
@[expose] public def Schedule.inside (G : Schedule n) (A : Finset (Fin n)) : ℕ :=
  (∑ a ∈ A, G.degree A a) / 2

/-- Some schedule of m games among n players gives every s players at least N games. -/
@[expose] public def Achievable (n m s N : ℕ) : Prop :=
  ∃ G : Schedule n, G.inside univ = m ∧ ∀ A, #A = s → N ≤ G.inside A

namespace Schedule

variable (G : Schedule n)

lemma degree_insert (ha : a ∉ A) (x : Fin n) :
    G.degree (insert a A) x = G.games x a + G.degree A x :=
  sum_insert ha

/-- When a joins A, each new game contributes once at a and once at its opponent. -/
lemma sum_insert_player (ha : a ∉ A) :
    ∑ x ∈ insert a A, G.degree (insert a A) x =
      2 * G.degree A a + ∑ x ∈ A, G.degree A x := by
  rw [sum_insert ha, G.degree_insert ha, G.noLoops, zero_add]
  simp_rw [G.degree_insert ha]
  rw [sum_add_distrib, two_mul, add_assoc]
  have other : ∑ x ∈ A, G.games x a = G.degree A a :=
    sum_congr rfl fun x _ => G.symm x a
  rw [other]

/-- The degree sum is exactly twice the internal match count. -/
lemma handshake (A : Finset (Fin n)) : ∑ a ∈ A, G.degree A a = 2 * G.inside A := by
  have even : 2 ∣ ∑ a ∈ A, G.degree A a := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [G.sum_insert_player ha]
      exact dvd_add (dvd_mul_right _ _) ih
  exact (Nat.mul_div_cancel' even).symm

lemma inside_insert (ha : a ∉ A) :
    G.inside (insert a A) = G.degree A a + G.inside A := by
  have h := G.sum_insert_player ha
  rw [G.handshake, G.handshake] at h
  omega

/-- Separate games within each half from games between the two halves. -/
lemma split_games (A : Finset (Fin n)) :
    G.inside univ = G.inside A + G.inside Aᶜ + ∑ b ∈ Aᶜ, G.degree A b := by
  have split (x : Fin n) : G.degree univ x = G.degree A x + G.degree Aᶜ x :=
    (sum_add_sum_compl A (G.games x)).symm
  have cross : ∑ a ∈ A, G.degree Aᶜ a = ∑ b ∈ Aᶜ, G.degree A b := by
    unfold degree
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => G.symm a b
  have total := G.handshake univ
  rw [← sum_add_sum_compl A] at total
  simp_rw [split] at total
  rw [sum_add_distrib, sum_add_distrib, G.handshake, G.handshake, cross] at total
  omega

/-- Replacing a member of a minimizing set A cannot decrease the count.
We lose the degree of a in A and gain at most the degree of b into A. -/
lemma exchange (least : ∀ S, #S = #A → G.inside A ≤ G.inside S)
    (ha : a ∈ A) (hb : b ∉ A) : G.degree A a ≤ G.degree A b := by
  have missing : b ∉ A.erase a := fun h => hb (mem_of_mem_erase h)
  have size : #(insert b (A.erase a)) = #A := by
    rw [card_insert_of_notMem missing, card_erase_add_one ha]
  have swap := least _ size
  have restore := G.inside_insert (notMem_erase a A)
  rw [insert_erase ha] at restore
  rw [G.inside_insert missing] at swap
  rw [← insert_erase ha, G.degree_insert (notMem_erase a A), G.degree_insert (notMem_erase a A),
    G.noLoops]
  omega

end Schedule

lemma twice_pairs (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm] at h
  exact h.symm

lemma pairs_and_singles (g k : ℕ) : 2 * (g * k.choose 2) + g * k = g * k ^ 2 := by
  rw [mul_left_comm 2 g, twice_pairs, ← mul_add]
  cases k with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel]; ring

/-- In each group of 2k, split the pairs into two halves and the pairs across them. -/
lemma pairs_in_halves (g k : ℕ) :
    g * (2 * k).choose 2 = 2 * (g * k.choose 2) + g * k * k := by
  linarith only [pairs_and_singles g k, pairs_and_singles g (2 * k)]

/-- No schedule, even with rematches, can guarantee more games in every half. -/
public theorem upper_bound (g k : ℕ) (G : Schedule (g * (2 * k)))
    (total : G.inside univ = g * (2 * k).choose 2) :
    ∃ A, #A = g * k ∧ G.inside A ≤ g * k.choose 2 := by
  have size : g * (2 * k) = g * k + g * k := by ring
  obtain ⟨A, ha, least⟩ := exists_min_image (powersetCard (g * k) univ) G.inside
    (powersetCard_nonempty.mpr (by rw [card_univ, Fintype.card_fin, size]; omega))
  have cardA := (mem_powersetCard.mp ha).2
  have cardB : #Aᶜ = g * k := by rw [card_compl, Fintype.card_fin, cardA, size]; omega
  have minimal (S) (hs : #S = #A) : G.inside A ≤ G.inside S :=
    least S (mem_powersetCard.mpr ⟨subset_univ _, hs.trans cardA⟩)
  refine ⟨A, cardA, ?_⟩
  by_cases low : ∀ a ∈ A, G.degree A a ≤ k - 1
  · -- All degrees in A are at most k−1.
    have bound := sum_le_card_nsmul A (G.degree A) (k - 1) low
    rw [G.handshake, nsmul_eq_mul, Nat.cast_id, cardA, mul_assoc, ← twice_pairs,
      mul_left_comm g 2 (k.choose 2)] at bound
    omega
  · -- A single degree of at least k forces at least k games into A from each outsider.
    push Not at low
    obtain ⟨a, ha, high⟩ := low
    have cross := card_nsmul_le_sum Aᶜ (fun b => G.degree A b) k fun b hb =>
      le_trans (by omega) (G.exchange minimal ha (mem_compl.mp hb))
    rw [nsmul_eq_mul, Nat.cast_id, cardB] at cross
    have other := minimal Aᶜ (cardB.trans cardA.symm)
    rw [G.split_games A, pairs_in_halves] at total
    omega

/-- Label the players by a group number and a seat within that group. -/
@[expose] public def groupOf (g k : ℕ) (a : Fin (g * (2 * k))) : Fin g :=
  (finProdFinEquiv.symm a).1

/-- Everyone plays every other member of their group once. -/
@[expose] public def roundRobin (g k : ℕ) : Schedule (g * (2 * k)) where
  games a b := if groupOf g k a = groupOf g k b ∧ a ≠ b then 1 else 0
  symm a b := by simp only [eq_comm (a := groupOf g k a), ne_comm (a := a)]
  noLoops a := by simp

public theorem no_rematches (g k : ℕ) (a b : Fin (g * (2 * k))) :
    (roundRobin g k).games a b ≤ 1 := by
  simp only [roundRobin]
  split <;> decide

/-- Number of selected players from group i. -/
def selected (A : Finset (Fin (g * (2 * k)))) (i : Fin g) : ℕ :=
  #{a ∈ A | groupOf g k a = i}

lemma full_group (i : Fin g) : selected (k := k) univ i = 2 * k := by
  have size : #(univ : Finset (Fin (2 * k))) = 2 * k := by simp
  refine Eq.trans ?_ size
  symm
  apply card_bij (fun j _ => finProdFinEquiv (i, j))
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))⟩
  · intro j _ l _ eq
    exact congrArg Prod.snd (finProdFinEquiv.injective eq)
  · intro a ha
    have hi := (mem_filter.mp ha).2
    refine ⟨(finProdFinEquiv.symm a).2, mem_univ _, ?_⟩
    apply finProdFinEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Prod.ext hi.symm rfl

lemma sum_selected (A : Finset (Fin (g * (2 * k)))) : ∑ i, selected A i = #A :=
  (card_eq_sum_card_fiberwise (f := groupOf g k) (t := univ) fun _ _ => mem_univ _).symm

/-- A selected player meets every selected member of their group except themselves. -/
lemma grouped_degree {A : Finset (Fin (g * (2 * k)))} {a : Fin (g * (2 * k))}
    (ha : a ∈ A) : (roundRobin g k).degree A a + 1 = selected A (groupOf g k a) := by
  simp only [Schedule.degree, roundRobin, sum_boole, Nat.cast_id, selected,
    eq_comm (a := groupOf g k a)]
  rw [← filter_filter, filter_ne]
  exact card_erase_add_one (mem_filter.mpr ⟨ha, rfl⟩)

/-- A group with r selected players contributes r(r−1) to the degree sum, or r² after adding r. -/
lemma sum_squares (A : Finset (Fin (g * (2 * k)))) :
    2 * (roundRobin g k).inside A + #A = ∑ i, (selected A i) ^ 2 := by
  calc
    _ = ∑ a ∈ A, ((roundRobin g k).degree A a + 1) := by
      rw [sum_add_distrib, Schedule.handshake]
      simp
    _ = ∑ a ∈ A, selected A (groupOf g k a) := sum_congr rfl fun _ ha => grouped_degree ha
    _ = ∑ i, (selected A i) ^ 2 := by
      rw [← sum_fiberwise A (groupOf g k)]
      apply sum_congr rfl
      intro i _
      rw [sq]
      exact sum_const_nat fun a ha => congrArg (selected A) (mem_filter.mp ha).2

/-- Summing (rᵢ − k)² ≥ 0 shows that an even split minimizes the sum of squares. -/
lemma balanced (r : Fin g → ℕ) (total : ∑ i, r i = g * k) :
    g * k ^ 2 ≤ ∑ i, (r i) ^ 2 := by
  have pointwise (i : Fin g) : 2 * k * r i ≤ (r i) ^ 2 + k ^ 2 := by
    nlinarith [sq_nonneg ((r i : ℤ) - k)]
  have bound := sum_le_sum (s := univ) fun i _ => pointwise i
  rw [← mul_sum, total, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    card_univ, Fintype.card_fin] at bound
  linarith only [bound]

public theorem total_games (g k : ℕ) : (roundRobin g k).inside univ = g * (2 * k).choose 2 := by
  have h := sum_squares (g := g) (k := k) univ
  simp only [full_group, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  have := pairs_and_singles g (2 * k)
  omega

public theorem games_in_half (A : Finset (Fin (g * (2 * k)))) (size : #A = g * k) :
    g * k.choose 2 ≤ (roundRobin g k).inside A := by
  have bound := balanced (selected A) ((sum_selected A).trans size)
  rw [← sum_squares, size, ← pairs_and_singles] at bound
  omega

/-- For g groups of 2k players, the optimal guarantee in a half is g times k choose 2. -/
public theorem half_tournament (g k : ℕ) :
    IsGreatest {N | Achievable (g * (2 * k)) (g * (2 * k).choose 2) (g * k) N}
      (g * k.choose 2) := by
  refine ⟨⟨roundRobin g k, total_games g k, games_in_half⟩, ?_⟩
  rintro N ⟨G, total, guarantee⟩
  obtain ⟨A, size, bound⟩ := upper_bound g k G total
  exact (guarantee A size).trans bound

public theorem solution : IsGreatest {N | Achievable 200 700 100 N} 150 :=
  half_tournament 25 4

end Bariz.Turkey.GTST2025.P6
