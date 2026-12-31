module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2019, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810266p12055685)

## Restatement

A positive integer $d$ is called a subdivisor of a positive integer $n$ if
$d$ divides the number represented by some nonempty block of consecutive
digits of $n$ in decimal notation. For example, the subdivisors of $143$ are
$1,2,3,4,7,11,13,14,43,143$.

For an integer $d$, let $A_d$ be the set of positive integers that do not
have $d$ as a subdivisor. Find all $d$ for which $A_d$ is finite.

## Solution

**Answer.** The positive integers $d$ coprime to $10$.

Suppose $\gcd(d,10)=1$ and $n$ has at least $d$ digits. For $0\le i\le d$
let $r_i$ be the number formed by the last $i$ digits of $n$, with $r_0=0$.
Two of these numbers, say $r_i$ and $r_j$ with $i<j$, are congruent modulo
$d$. Removing the last $i$ digits from the block of length $j$ leaves the
number $(r_j-r_i)/10^i$. This is divisible by $d$.

Conversely, take a number consisting entirely of nines. Every nonempty
block gives a number of the form $10^s-1$, coprime to $10$. Thus if $d$
has a common prime factor with $10$, all such numbers belong to $A_d$.
For $d\le0$, every positive integer belongs to $A_d$. $\square$
-/

namespace Bariz.Turkey.TST2019.P4

open Finset

/-- The block runs from place i up to, but excluding, place j.
The units digit has place 0. -/
@[expose] public def Subdivisor (b : ℕ) (d : ℤ) (n : ℕ) : Prop :=
  0 < d ∧ ∃ i j : ℕ, i < j ∧ b ^ (j - 1) ≤ n ∧ d.toNat ∣ n % b ^ j / b ^ i

variable {b n i j : ℕ} {d : ℤ}

private lemma block (co : d.toNat.Coprime b) (lt : i < j)
    (same : n % b ^ i ≡ n % b ^ j [MOD d.toNat]) : d.toNat ∣ n % b ^ j / b ^ i := by
  have split := Nat.mod_add_div (n % b ^ j) (b ^ i)
  rw [Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow b lt.le)] at split
  have sub := (Nat.modEq_iff_dvd' (by omega : n % b ^ i ≤ n % b ^ j)).mp same
  apply (co.pow_right i).dvd_of_dvd_mul_left
  rwa [show b ^ i * (n % b ^ j / b ^ i) = n % b ^ j - n % b ^ i by omega]

private lemma long (hb : 1 < b) (hd : 0 < d) (co : d.toNat.Coprime b)
    (hn : b ^ (d.toNat - 1) ≤ n) : Subdivisor b d n := by
  have size : (range d.toNat).card < (range (d.toNat + 1)).card := by simp
  obtain ⟨i, hi, j, hj, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (f := fun i => n % b ^ i % d.toNat) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
  have len {k : ℕ} (hk : k ∈ range (d.toNat + 1)) : b ^ (k - 1) ≤ n := by
    have := mem_range.mp hk
    exact (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k - 1 ≤ d.toNat - 1)).trans hn
  refine ⟨hd, ?_⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i, j, lt, len hj, block co lt same⟩
  · exact ⟨j, i, gt, len hi, block co gt (Eq.symm same)⟩

/-- Every block of a string of maximal digits is again a string of maximal digits. -/
private lemma nines (hb : 1 < b) (h : Subdivisor b d (b ^ n - 1)) :
    0 < d ∧ d.toNat.Coprime b := by
  obtain ⟨hd, i, j, lt, size, dvd⟩ := h
  have pos : 0 < b := by omega
  have jn : j ≤ n := by
    by_contra bad
    have le := Nat.pow_le_pow_right pos (by omega : n ≤ j - 1)
    have := pow_pos pos n
    omega
  have bj := pow_pos pos j
  have tail : (b ^ n - 1) % b ^ j = b ^ j - 1 := by
    apply Nat.mod_eq_iff.mpr
    refine Or.inr ⟨by omega, b ^ (n - j) - 1, ?_⟩
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le jn]
    have := Nat.pow_le_pow_right pos jn
    omega
  have cut : (b ^ j - 1) / b ^ i = b ^ (j - i) - 1 := by
    have := pow_pos pos (j - i)
    have := pow_pos pos i
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel lt.le]
      omega
    · rw [Nat.sub_add_cancel (by omega), ← pow_add, Nat.sub_add_cancel lt.le]
      omega
  rw [tail, cut] at dvd
  have cop : (b ^ (j - i) - 1).Coprime (b ^ (j - i)) :=
    (Nat.coprime_self_sub_left (pow_pos pos _)).mpr (Nat.coprime_one_left _)
  exact ⟨hd, (cop.of_dvd_left dvd).of_dvd_right (dvd_pow_self b (by omega))⟩

public theorem base (hb : 1 < b) (d : ℤ) :
    {n : ℕ | 0 < n ∧ ¬Subdivisor b d n}.Finite ↔ 0 < d ∧ d.toNat.Coprime b := by
  constructor
  · intro finite
    obtain ⟨N, bound⟩ := finite.bddAbove
    have big := Nat.lt_pow_self (n := N + 1) hb
    apply nines (n := N + 1) hb
    by_contra h
    have := bound (show b ^ (N + 1) - 1 ∈ {n : ℕ | 0 < n ∧ ¬Subdivisor b d n}
      from ⟨by omega, h⟩)
    change b ^ (N + 1) - 1 ≤ N at this
    omega
  · rintro ⟨hd, co⟩
    apply (Set.finite_Iio (b ^ (d.toNat - 1))).subset
    exact fun _ h => lt_of_not_ge (fun le => h.2 (long hb hd co le))

public theorem solution (d : ℤ) :
    {n : ℕ | 0 < n ∧ ¬Subdivisor 10 d n}.Finite ↔ 0 < d ∧ d.toNat.Coprime 10 :=
  base (by decide) d

end Bariz.Turkey.TST2019.P4
