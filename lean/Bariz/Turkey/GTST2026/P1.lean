module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# Turkey EGMO Team Selection Test 2026, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3765173p37136488)

## Restatement

Let $a_1,\ldots,a_n$ be positive integers and set $a_{n+1}=a_1$.
For each $1\le i\le n$, the number $a_{i+1}$ equals the number of
indices $1\le j\le n$ for which $\gcd(a_i,a_j)=1$.
Determine all possible positive integers $n$.

## Solution

**Answer.** $n=1,2$.

Equal terms have equal successors. Shifting the sequence by any fixed number
of steps therefore sends all occurrences of one value to occurrences of a
single value. The reverse shift does the same, so every value occurs the same
number $d$ of times.

Each term counts whole classes of equal entries, hence is divisible by $d$.
Some pair of entries is coprime because the counts are positive. Thus $d=1$.
The $n$ distinct entries all lie between $1$ and $n$, so they are precisely
$1,\ldots,n$.

For $n\ge3$ every entry has at least two coprime partners, counting indices.
One is $1$. Another is $3$ for $1,2$, and $a_i-1$ for $a_i\ge3$. This makes
the required count $1$ impossible. Both $(1)$ and $(1,2)$ work. $\square$
-/

open Finset

namespace Bariz.Turkey.GTST2026.P1

variable {n : ℕ} [NeZero n] {a : ZMod n → ℕ}

/-- Indices are taken modulo n, so the last term is followed by the first. -/
@[expose] public def Valid (a : ZMod n → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ i, a (i + 1) = #{j | (a i).Coprime (a j)}

lemma shift (h : Valid a) {i j : ZMod n} (e : a i = a j) (d : ZMod n) :
    a (i + d) = a (j + d) := by
  suffices ∀ k : ℕ, a (i + k) = a (j + k) by simpa using this d.val
  intro k
  induction k with
  | zero => simpa using e
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, h.2, h.2, ih]

def frequency (a : ZMod n → ℕ) (x : ℕ) := #{i | a i = x}

/-- Shifting positions sends the occurrences of one value injectively to
the occurrences of another. Shifting back gives the reverse inequality. -/
lemma same_frequency (h : Valid a) (i j : ZMod n) :
    frequency a (a i) = frequency a (a j) := by
  have le (u v : ZMod n) : frequency a (a u) ≤ frequency a (a v) := by
    apply card_le_card_of_injOn (fun k => k + (v - u))
    · intro k hk
      have eq := shift h (mem_filter.mp hk).2 (v - u)
      rw [add_sub_cancel] at eq
      exact mem_filter.mpr ⟨mem_univ _, eq⟩
    · exact (add_left_injective _).injOn
  exact le_antisymm (le i j) (le j i)

omit [NeZero n] in
lemma partition (a : ZMod n → ℕ) (s : Finset (ZMod n)) :
    #s = ∑ x ∈ s.image a, #{i ∈ s | a i = x} :=
  card_eq_sum_card_fiberwise (fun _ hi => mem_image_of_mem a hi)

/-- Each count of coprime entries is a sum of whole frequency classes. -/
lemma divides_entries (h : Valid a) (i : ZMod n) : frequency a (a 0) ∣ a i := by
  let s := univ.filter (fun j => (a (i - 1)).Coprime (a j))
  have eq : a i = #s := by simpa [s] using h.2 (i - 1)
  rw [eq, partition a s]
  apply dvd_sum
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have full : s.filter (fun k => a k = a j) = univ.filter (fun k => a k = a j) := by
    ext k
    simp only [s, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro e
    rw [e]
    exact (mem_filter.mp hj).2
  rw [full]
  exact (same_frequency h 0 j).dvd

lemma all_values (h : Valid a) : univ.image a = Icc 1 n := by
  have pos : 0 < #{j | (a 0).Coprime (a j)} := (h.2 0) ▸ h.1 _
  obtain ⟨j, hj⟩ := card_pos.mp pos
  have dvd := Nat.dvd_gcd (divides_entries h 0) (divides_entries h j)
  rw [(mem_filter.mp hj).2.gcd_eq_one] at dvd
  have one := Nat.eq_one_of_dvd_one dvd
  have count (x) (hx : x ∈ univ.image a) : #{i | a i = x} = 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (same_frequency h i 0).trans one
  have size := partition a univ
  rw [sum_congr rfl count] at size
  simp only [card_univ, ZMod.card, sum_const, smul_eq_mul, mul_one] at size
  apply eq_of_subset_of_card_le _ (by rw [Nat.card_Icc]; omega)
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  refine mem_Icc.mpr ⟨h.1 i, ?_⟩
  have upper := (h.2 (i - 1)).le.trans (card_le_univ _)
  simpa [ZMod.card] using upper

omit [NeZero n] in
/-- In 1,...,n for n ≥ 3 there is always a coprime partner other than 1. -/
lemma partner (hn : 3 ≤ n) {x : ℕ} (hx : x ∈ Icc 1 n) :
    ∃ y ∈ Icc 1 n, y ≠ 1 ∧ x.Coprime y := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hx
  by_cases small : x ≤ 2
  · refine ⟨3, mem_Icc.mpr ⟨by decide, hn⟩, by decide, ?_⟩
    rcases (show x = 1 ∨ x = 2 by omega) with rfl | rfl <;> decide
  refine ⟨x - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
  have dvd := Nat.dvd_sub (Nat.gcd_dvd_left x (x - 1)) (Nat.gcd_dvd_right x (x - 1))
  rw [show x - (x - 1) = 1 by omega] at dvd
  exact Nat.eq_one_of_dvd_one dvd

lemma one : ∃ a : ZMod 1 → ℕ, Valid a := ⟨fun _ => 1, by unfold Valid; decide⟩

lemma two : ∃ a : ZMod 2 → ℕ, Valid a := ⟨fun i => i.val + 1, by unfold Valid; decide⟩

public theorem solution (n : ℕ) [NeZero n] :
    (∃ a : ZMod n → ℕ, Valid a) ↔ n = 1 ∨ n = 2 := by
  constructor
  · rintro ⟨a, h⟩
    have pos := NeZero.pos n
    by_contra ne
    have hn : 3 ≤ n := by omega
    have all := all_values h
    obtain ⟨i, _, hi⟩ := mem_image.mp (show 1 ∈ univ.image a by
      rw [all]; exact mem_Icc.mpr ⟨le_rfl, pos⟩)
    have mem : a (i - 1) ∈ Icc 1 n := all ▸ mem_image_of_mem a (mem_univ _)
    obtain ⟨y, hy, ny, co⟩ := partner hn mem
    rw [← all] at hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have two : 1 < #{j | (a (i - 1)).Coprime (a j)} := by
      apply one_lt_card_iff.mpr
      refine ⟨j, i, mem_filter.mpr ⟨mem_univ _, co⟩, ?_, ?_⟩
      · simp [hi]
      · exact fun e => ny (e ▸ hi)
    rw [← h.2, sub_add_cancel, hi] at two
    exact (lt_irrefl _ two)
  · rintro (rfl | rfl)
    · exact one
    · exact two

end Bariz.Turkey.GTST2026.P1
