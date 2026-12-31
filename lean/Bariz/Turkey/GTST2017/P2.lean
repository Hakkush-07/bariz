module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey EGMO Team Selection Test 2017, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455793p8375097)

## Restatement

Initially each of $1000$ boxes contains $2017$ marbles. In one move, Aybike takes one
or more marbles from a single box and distributes them among the other boxes.
Each box may receive at most one marble per move. What is the least number of moves
needed to make the numbers of marbles in all the boxes pairwise distinct?

## Solution

**Answer.** $500$.

After $t$ moves there are at least $1000-t$ boxes from which no marble has been
taken. Each of them contains between $2017$ and $2017+t$ marbles, giving only
$t+1$ possible values. Thus $1000-t\le t+1$, so $t\ge500$.

Label the boxes $A_1,\ldots,A_{500}$ and $B_1,\ldots,B_{500}$. On move $i$
take $i$ marbles from $A_i$ and give one to each of $B_1,\ldots,B_i$.
Then $A_i$ has $2017-i$ marbles and $B_i$ has $2017+501-i$. All these
numbers are distinct. $\square$
-/

namespace Bariz.Turkey.GTST2017.P2

open Finset

variable {n m t : ℕ}

public abbrev Boxes (n : ℕ) := Fin n → ℕ

@[expose] public def Move (x y : Boxes n) : Prop :=
  ∃ (a : Fin n) (s : Finset (Fin n)), s.Nonempty ∧ a ∉ s ∧ s.card ≤ x a ∧
    y a = x a - s.card ∧ ∀ b, b ≠ a → y b = x b + if b ∈ s then 1 else 0

public inductive Play (m : ℕ) : ℕ → Boxes n → Prop
  | start : Play m 0 (fun _ => m)
  | step {t : ℕ} {x y : Boxes n} : Play m t x → Move x y → Play m (t + 1) y

private lemma untouched {x : Boxes n} (h : Play m t x) :
    ∃ u : Finset (Fin n), n ≤ u.card + t ∧ ∀ i ∈ u, m ≤ x i ∧ x i ≤ m + t := by
  induction h with
  | start => exact ⟨univ, by simp, fun _ _ => by simp⟩
  | @step t x y _ mv ih =>
    obtain ⟨u, hu, bounds⟩ := ih
    obtain ⟨a, s, _, _, _, _, others⟩ := mv
    refine ⟨u.erase a, ?_, ?_⟩
    · by_cases ha : a ∈ u
      · rw [card_erase_of_mem ha]
        omega
      · rw [erase_eq_of_notMem ha]
        omega
    · intro i hi
      obtain ⟨ne, mem⟩ := mem_erase.mp hi
      have := bounds i mem
      rw [others i ne]
      split <;> omega

private lemma lower {x : Boxes n} (h : Play m t x) (inj : Function.Injective x) :
    n ≤ 2 * t + 1 := by
  obtain ⟨u, hu, bounds⟩ := untouched h
  have count := card_le_card_of_injOn (s := u) (t := Icc m (m + t)) x
    (fun i hi => mem_Icc.mpr (bounds i hi)) inj.injOn
  rw [Nat.card_Icc] at count
  omega

/-- The first k boxes give marbles. The last k boxes receive them. -/
private def stage (m k t : ℕ) : Boxes (2 * k) := fun i =>
  if i.val < k then (if i.val < t then m - (i.val + 1) else m)
  else m + (t - (i.val - k))

private lemma construct {k : ℕ} (hm : k ≤ m) (ht : t ≤ k) :
    Play m t (stage m k t) := by
  induction t with
  | zero =>
    have eq : stage m k 0 = fun _ => m := by funext i; simp [stage]
    rw [eq]
    exact .start
  | succ t ih =>
    apply Play.step (ih (by omega))
    let a : Fin (2 * k) := ⟨t, by omega⟩
    let u : Fin (2 * k) := ⟨k, by omega⟩
    let v : Fin (2 * k) := ⟨k + t, by omega⟩
    have size : (Icc u v).card = t + 1 := by
      rw [Fin.card_Icc]
      dsimp [u, v]
      omega
    refine ⟨a, Icc u v, ⟨u, mem_Icc.mpr ⟨le_rfl, by change k ≤ k + t; omega⟩⟩, ?_, ?_, ?_, ?_⟩
    · simp only [mem_Icc, Fin.le_def, u, v, a]
      omega
    · rw [size]
      simp only [stage, a]
      split_ifs <;> omega
    · rw [size]
      simp only [stage, a]
      split_ifs <;> omega
    · intro b hb
      have ne : b.val ≠ t := fun e => hb (Fin.ext e)
      simp only [stage, mem_Icc, Fin.le_def, u, v]
      split_ifs <;> omega

public theorem minimum (k m : ℕ) (hm : k ≤ m) :
    (∀ t (x : Boxes (2 * k)), Play m t x → Function.Injective x → k ≤ t) ∧
    ∃ x : Boxes (2 * k), Play m k x ∧ Function.Injective x := by
  refine ⟨fun _ _ h inj => by have := lower h inj; omega, stage m k k, construct hm le_rfl, ?_⟩
  intro i j eq
  unfold stage at eq
  split_ifs at eq <;> omega

public theorem solution :
    (∀ t (x : Boxes 1000), Play 2017 t x → Function.Injective x → 500 ≤ t) ∧
    ∃ x : Boxes 1000, Play 2017 500 x ∧ Function.Injective x :=
  minimum 500 2017 (by decide)

end Bariz.Turkey.GTST2017.P2
