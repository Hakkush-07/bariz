module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1990, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553553p3215957)

## Restatement

Let $k$ be an integer with $n=2k-1>11$. Let $T$ be the set of all
binary strings of length $n$. For $x,y\in T$, let $d(x,y)$ be the number of
positions in which they differ. Suppose that $S\subseteq T$ has
$2^k$ elements and that for every $x\in T$ there is exactly one
$y\in S$ with $d(x,y)\le3$. Prove that $n=23$.

## Solution

The balls of radius three about the strings in $S$ partition $T$.
For a fixed center we can choose up to three positions to change,
and these choices determine the string. Writing $t=k-1$, we get
$$
B_t=\sum_{i=0}^3\binom{2t+1}{i}
=\frac{2^{2t+1}}{2^{t+1}}=2^t.
$$
Now $3B_t=(t+1)(4t^2+2t+6)$. We have $B_{11}=2048=2^{11}$,
and for $t\ge6$,
$$
3(2B_t-B_{t+1})=4t^3-6t^2-16t-12>0.
$$
Thus $B_t/2^t$ decreases strictly throughout the range in question.
Equality is possible only at $t=11$, giving $n=23$. $\square$
-/

namespace Bariz.Turkey.TST1990.P3

open Finset

variable {n : ℕ}

private def layer (y : Fin n → Bool) (r : ℕ) : Finset (Fin n → Bool) :=
  {x : Fin n → Bool | hammingDist x y = r}

private lemma sizeLayer (y : Fin n → Bool) (r : ℕ) :
    #(layer y r) = n.choose r := by
  let diff := fun x : Fin n → Bool => univ.filter (fun i => x i ≠ y i)
  have cardinal := card_powersetCard r (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at cardinal
  rw [← cardinal]
  refine card_bij (fun x _ => diff x) ?_ ?_ ?_
  · exact fun x h => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp h).2⟩
  · intro x _ z _ eq
    funext i
    have h := Finset.ext_iff.mp eq i
    simp only [diff, mem_filter, mem_univ, true_and] at h
    cases hx : x i <;> cases hz : z i <;> cases hy : y i <;> simp [hx, hz, hy] at h ⊢
  · intro s hs
    let x := fun i => if i ∈ s then !(y i) else y i
    have eq : diff x = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [diff, x, hi]
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩
    change #(diff x) = r
    rw [eq, (mem_powersetCard.mp hs).2]

private def ball (y : Fin n → Bool) : Finset (Fin n → Bool) :=
  {x : Fin n → Bool | hammingDist x y ≤ 3}

private lemma sizeBall (y : Fin n → Bool) :
    #(ball y) = ∑ i ∈ range 4, n.choose i := by
  have eq : ball y = (range 4).biUnion (layer y) := by
    ext x
    simp [ball, layer, Nat.lt_succ_iff]
  rw [eq, card_biUnion]
  · exact sum_congr rfl (fun r _ => sizeLayer y r)
  intro i _ j _ ne
  refine disjoint_left.mpr ?_
  intro x hx hz
  exact ne (((mem_filter.mp hx).2 : hammingDist x y = i).symm.trans (mem_filter.mp hz).2)

private lemma partition (S : Finset (Fin n → Bool))
    (cover : ∀ x : Fin n → Bool, ∃! y, y ∈ S ∧ hammingDist x y ≤ 3) :
    2 ^ n = #S * ∑ i ∈ range 4, n.choose i := by
  have eq : S.biUnion ball = univ := by
    refine eq_univ_of_forall ?_
    intro x
    obtain ⟨y, ⟨hy, d⟩, _⟩ := cover x
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, d⟩⟩
  have dis : (S : Set (Fin n → Bool)).PairwiseDisjoint ball := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro x hx hz
    exact ne ((cover x).unique ⟨hi, (mem_filter.mp hx).2⟩ ⟨hj, (mem_filter.mp hz).2⟩)
  have count := card_biUnion dis
  rw [eq] at count
  simpa [Fintype.card_fun, sizeBall] using count

private def B (t : ℕ) := ∑ i ∈ range 4, (2 * t + 1).choose i

private lemma formula (t : ℕ) (ht : 1 ≤ t) :
    3 * B t = (t + 1) * (4 * t ^ 2 + 2 * t + 6) := by
  let m := 2 * t + 1
  have two := Nat.descFactorial_eq_factorial_mul_choose m 2
  have three := Nat.descFactorial_eq_factorial_mul_choose m 3
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have a : m - 1 = 2 * u + 2 := by unfold m; omega
  have b : m - 2 = 2 * u + 1 := by unfold m; omega
  norm_num [Nat.descFactorial_succ, a, b, Nat.factorial] at two three
  change 3 * (∑ i ∈ range 4, m.choose i) = _
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, Nat.choose_zero_right,
    Nat.choose_one_right]
  unfold m at *
  linarith

private lemma growth (t : ℕ) (ht : 5 ≤ t) : B (t + 1) < 2 * B t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h : 3 * (2 * B (5 + u)) =
      3 * B (5 + u + 1) + (4 * u ^ 3 + 54 * u ^ 2 + 224 * u + 258) := by
    rw [mul_left_comm, formula _ (by omega), formula _ (by omega)]
    ring
  omega

private lemma index (t : ℕ) (ht : 5 ≤ t) (eq : B t = 2 ^ t) : t = 11 := by
  have atEleven : B 11 = 2 ^ 11 := by
    have := formula 11 (by decide)
    norm_num at this ⊢
    omega
  have later (i j : ℕ) (hi : 5 ≤ i) (ij : i < j) (base : B i = 2 ^ i) :
      B j < 2 ^ j := by
    induction j, ij using Nat.le_induction with
    | base => simpa only [base, pow_succ'] using growth i hi
    | succ j _ ih =>
      rw [pow_succ']
      have := growth j (by omega)
      omega
  rcases lt_trichotomy t 11 with h | h | h
  · exact ((later _ _ ht h eq).ne atEleven).elim
  · exact h
  exact ((later _ _ (by decide) h atEleven).ne eq).elim

public theorem solution (n k : ℕ) (large : 11 < n) (length : n = 2 * k - 1)
    (S : Finset (Fin n → Bool)) (size : #S = 2 ^ k)
    (cover : ∀ x : Fin n → Bool, ∃! y, y ∈ S ∧ hammingDist x y ≤ 3) :
    n = 23 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have count := partition S cover
  rw [size, show n = (t + 1) + t by omega, pow_add] at count
  have eq := Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by decide)) count
  rw [show t + 1 + t = 2 * t + 1 by omega] at eq
  have := index t (by omega) eq.symm
  omega

end Bariz.Turkey.TST1990.P3
