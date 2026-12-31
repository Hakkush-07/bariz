module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2014, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614311p3655305)

## Restatement

A bag contains $1007$ black balls and $1007$ white balls, numbered from $1$
to $2014$ in some order. At each step you draw one ball and put it on the
table. You may then remove one black ball and one white ball from the
table, scoring the absolute difference of their numbers. What is the
greatest score you can guarantee after $2014$ steps?

## Solution

**Answer.** $1007^2$.

Write $m=1007$. Call the numbers from $1$ to $m$ low and the others high.
Wait for the first $m$ draws. After each subsequent draw, remove a low ball
and a high ball of different colours.

To see why this is possible, suppose $r$ pairs have been removed. Among all
the balls still in play there are $m-r$ of each colour and $m-r$ of each
kind, low and high. Right after the next draw there are $m-r+1$ balls on the
table. So both colours and both kinds are present. Take a low ball and a high
one. If they have the same colour, take a third ball of the other colour and
pair it with the one of the opposite kind.

Each ball numbered $i$ can contribute at most $|i-m|$ to the bound
$$
|i-j|\le |i-m|+|j-m|.
$$
Our pairs attain equality and use all the balls. Thus the greatest possible
score is
$$
(1+\cdots+(m-1))+(1+\cdots+m)=m^2.
$$
$\square$

## Formalization

We subtract one from every label and take distances from $m$. The two
sets in the game are the balls still in the bag and all balls still in play.
The strategy chooses a move after seeing each draw.
-/

namespace Bariz.Turkey.MO2014.P1

open Finset

@[expose] public def Half (c : ℕ → Bool) (S : Finset ℕ) : Prop :=
  2 * (∑ i ∈ S, if c i then 1 else 0) = S.card

private def cut (m i : ℕ) := decide (i < m)
private def value (m : ℕ) (S : Finset ℕ) := ∑ i ∈ S, Nat.dist i m

/-- A guaranteed score, with the choice of pair allowed to depend on the draw. -/
@[expose] public def Win (c : ℕ → Bool) (B S : Finset ℕ) (goal : ℕ) : Prop :=
  if B.Nonempty then
    ∀ x ∈ B, Win c (B.erase x) S goal ∨
      ∃ a ∈ S \ B.erase x, ∃ b ∈ S \ B.erase x,
        c a ≠ c b ∧ Win c (B.erase x) ((S.erase a).erase b) (goal - Nat.dist a b)
  else goal = 0
termination_by B.card
decreasing_by all_goals exact card_erase_lt_of_mem (by assumption)

variable {S B : Finset ℕ} {a b m : ℕ} {c : ℕ → Bool}

private lemma eraseTwo (f : ℕ → ℕ) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    (∑ i ∈ (S.erase a).erase b, f i) + f b + f a = ∑ i ∈ S, f i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm, hb⟩), sum_erase_add _ _ ha]

private lemma remove (h : Half c S) (ha : a ∈ S) (hb : b ∈ S) (ne : c a ≠ c b) :
    Half c ((S.erase a).erase b) := by
  have ab : a ≠ b := fun e => ne (congrArg _ e)
  have count := eraseTwo (fun i => if c i then 1 else 0) ha hb ab
  unfold Half at *
  have size := card_erase_add_one (mem_erase.mpr ⟨ab.symm, hb⟩)
  have size' := card_erase_add_one ha
  cases ea : c a <;> cases eb : c b <;> simp [ea, eb] at ne count <;> omega

private lemma both (h : Half c S) (T : Finset ℕ) (sub : T ⊆ S) (big : S.card < 2 * T.card) :
    ∃ a ∈ T, ∃ b ∈ T, c a ≠ c b := by
  have ha : 0 < T.card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp ha
  by_contra! mono
  have same := mono a ha
  let f (i : ℕ) : ℕ := if c i then 1 else 0
  have total := sum_sdiff sub (f := f)
  have outside : ∑ i ∈ S \ T, f i ≤ (S \ T).card := by
    simpa using sum_le_sum (s := S \ T) (f := f) (g := fun _ => 1) (by
      intro i _
      unfold f
      split <;> decide)
  have size := card_sdiff_add_card_eq_card sub
  change 2 * (∑ i ∈ S, f i) = S.card at h
  have t : ∑ i ∈ T, f i = T.card * f a :=
    sum_const_nat fun i hi => by unfold f; rw [same i hi]
  have bit : f a = 0 ∨ f a = 1 := by unfold f; split <;> simp
  rcases bit with e | e <;> rw [e] at t <;> omega

private lemma available (hc : Half c S) (hd : Half (cut m) S) (sub : B ⊆ S)
    (small : 2 * B.card < S.card) :
    ∃ a ∈ S \ B, ∃ b ∈ S \ B, c a ≠ c b ∧ cut m a ≠ cut m b := by
  have big : S.card < 2 * (S \ B).card := by
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨a, ha, b, hb, nab⟩ := both hc _ sdiff_subset big
  obtain ⟨u, hu, v, hv, nuv⟩ := both hd _ sdiff_subset big
  by_contra! bad
  have h := bad a ha b hb nab
  have same (x) (hx : x ∈ S \ B) : cut m a = cut m x := by
    by_cases e : c a = c x
    · exact h.trans (bad b hb x hx (e ▸ nab.symm))
    exact bad a ha x hx e
  exact nuv ((same u hu).symm.trans (same v hv))

private lemma achieve (hc : Half c S) (hd : Half (cut m) S)
    (sub : B ⊆ S) (size : S.card ≤ 2 * B.card) : Win c B S (value m S) := by
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    rw [Win]
    split
    · intro x hx
      have lt := erase_ssubset hx
      have sub' : B.erase x ⊆ S := (erase_subset _ _).trans sub
      rcases le_or_gt S.card (2 * (B.erase x).card) with small | big
      · exact .inl (ih _ lt hc hd sub' small)
      obtain ⟨a, ha, b, hb, diff, side⟩ := available hc hd sub' big
      refine .inr ⟨a, ha, b, hb, diff, ?_⟩
      obtain ⟨ha, na⟩ := mem_sdiff.mp ha
      obtain ⟨hb, nb⟩ := mem_sdiff.mp hb
      have ne : a ≠ b := fun e => diff (congrArg _ e)
      have gain : value m S - Nat.dist a b = value m ((S.erase a).erase b) := by
        unfold value
        rw [← eraseTwo (fun i => Nat.dist i m) ha hb ne]
        simp only [cut, Nat.dist, ne_eq, decide_eq_decide] at side ⊢
        omega
      rw [gain]
      refine ih _ lt (remove hc ha hb diff) (remove hd ha hb side) ?_ ?_
      · intro y hy
        exact mem_erase.mpr ⟨fun e => nb (e ▸ hy),
          mem_erase.mpr ⟨fun e => na (e ▸ hy), sub' hy⟩⟩
      · have := card_erase_add_one hx
        have := card_erase_add_one ha
        have := card_erase_add_one (mem_erase.mpr ⟨ne.symm, hb⟩)
        omega
    · rename_i empty
      rw [not_nonempty_iff_eq_empty.mp empty, card_empty] at size
      have e : S = ∅ := card_eq_zero.mp (by omega)
      simp [value, e]

private lemma upper (m : ℕ) {t : ℕ} (w : Win c B S t) : t ≤ value m S := by
  induction B using Finset.strongInductionOn generalizing S t with
  | _ B ih =>
    rw [Win] at w
    split at w
    · rename_i nonempty
      obtain ⟨x, hx⟩ := nonempty
      rcases w x hx with wait | ⟨a, ha, b, hb, diff, move⟩
      · exact ih _ (erase_ssubset hx) wait
      have le := ih _ (erase_ssubset hx) move
      have ne : a ≠ b := fun e => diff (congrArg _ e)
      unfold value at le ⊢
      rw [← eraseTwo (fun i => Nat.dist i m) (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ne]
      unfold Nat.dist at le ⊢
      omega
    · omega

private lemma initial (m : ℕ) : Half (cut m) (range (m + m)) := by
  unfold Half
  rw [sum_range_add, card_range]
  have lo : (∑ i ∈ range m, if cut m i then 1 else 0) = m := by
    rw [sum_const_nat (m := 1) (by intro i hi; simp [cut, mem_range.mp hi]), card_range, mul_one]
  rw [lo]
  simp [cut, two_mul]

private lemma score (m : ℕ) : value m (range (m + m)) = m ^ 2 := by
  unfold value
  rw [sum_range_add]
  have lo : (∑ i ∈ range m, Nat.dist i m) + (∑ i ∈ range m, i) = m ^ 2 := by
    rw [← sum_add_distrib]
    have h (i) (hi : i ∈ range m) : Nat.dist i m + i = m := by
      rw [Nat.dist_eq_sub_of_le (mem_range.mp hi).le, Nat.sub_add_cancel (mem_range.mp hi).le]
    rw [sum_const_nat h, card_range, sq]
  have hi (i : ℕ) : Nat.dist (m + i) m = i := by simp [Nat.dist]
  simpa only [hi] using lo

@[expose] public def Guaranteed (m t : ℕ) : Prop :=
  ∀ c, Half c (range (m + m)) → Win c (range (m + m)) (range (m + m)) t

public theorem optimum (m : ℕ) :
    Guaranteed m (m ^ 2) ∧ ∀ t, Guaranteed m t → t ≤ m ^ 2 := by
  rw [← score]
  exact ⟨fun _ h => achieve h (initial m) (Subset.refl _) (by omega),
    fun _ h => upper m (h _ (initial m))⟩

public theorem solution :
    Guaranteed 1007 (1007 ^ 2) ∧ ∀ t, Guaranteed 1007 t → t ≤ 1007 ^ 2 :=
  optimum 1007

end Bariz.Turkey.MO2014.P1
