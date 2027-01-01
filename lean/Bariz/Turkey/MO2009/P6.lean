module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Mathematical Olympiad 2009, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364547p2003336)

## Restatement

Suppose $1<k_1<\cdots<k_n$ and $a_1,\ldots,a_n$ are integers such that
every integer $N$ satisfies $N\equiv a_i\pmod{k_i}$ for some $i$.
Find the smallest possible value of $n$.

## Solution

**Answer.** $5$.

The classes $1\bmod2$, $0\bmod3$, $0\bmod4$, $2\bmod6$ and
$10\bmod12$ cover all integers, as one checks modulo $12$.

Suppose at most four classes suffice. If the smallest modulus is at least
$3$, then in any $60$ consecutive integers they cover at most
$20+15+12+10=57$ numbers. Thus one modulus is $2$.

Consider $12$ consecutive terms of the opposite parity. If no modulus is
$4$, each remaining class covers at most four terms, since two hits differ
by at least three steps. Only moduli $3$ and $6$ can give hits exactly
three steps apart, so we cover at most $4+4+3=11$ terms.

Thus $2$ and $4$ both occur. Choose a residue modulo $4$ avoiding both
classes. Among six consecutive terms of this progression, the two
remaining classes each cover at most three. Only modulus $8$ permits two
hits exactly two steps apart, so together they cover at most $3+2=5$.
This contradiction proves the result. $\square$
-/

namespace Bariz.Turkey.MO2009.P6

open Finset

@[expose] public def Covers (K : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ k ∈ K, 1 < k) ∧ ∀ x : ℤ, ∃ k ∈ K, (k : ℤ) ∣ x - a k

private def hits (b : ℤ) (s N k : ℕ) :=
  (range N).filter fun i : ℕ => (k : ℤ) ∣ b + s * (i : ℤ)

/-- At most one hit in each block of d consecutive positions. -/
private lemma bound {b : ℤ} {s N k d q : ℕ} (hd : 0 < d) (size : N = d * q)
    (gap : ∀ i, 0 < i → i < d → ¬ k ∣ s * i) :
    (hits b s N k).card ≤ q := by
  have sep (x y) (hx : x ∈ hits b s N k) (hy : y ∈ hits b s N k)
      (lt : x < y) (eq : x / d = y / d) : False := by
    have hxy : y - x < d := by
      have h₁ := Nat.mod_add_div x d
      have h₂ := Nat.mod_add_div y d
      rw [eq] at h₁
      have := Nat.mod_lt y hd
      omega
    apply gap (y - x) (by omega) hxy
    have h := dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2
    rw [← Int.ofNat_dvd, Nat.cast_mul, Nat.cast_sub lt.le]
    convert h using 1
    ring
  apply le_trans (card_le_card_of_injOn (fun i => i / d) (t := range q) ?_ ?_) (card_range q).le
  · intro x hx
    have h := mem_range.mp (mem_filter.mp hx).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm, ← size]))
  · intro x hx y hy he
    rcases lt_trichotomy x y with lt | eq | gt
    · exact (sep x y hx hy lt he).elim
    · exact eq
    · exact (sep y x hy hx gt he.symm).elim

variable {K : Finset ℕ} {a : ℕ → ℤ}

private lemma count (N s : ℕ) (b : ℤ) (h : Covers K a) (w : ℕ → ℕ)
    (est : ∀ k ∈ K, (hits (b - a k) s N k).card ≤ w k) : N ≤ ∑ k ∈ K, w k := by
  let sets := fun k => hits (b - a k) s N k
  have sub : range N ⊆ K.biUnion sets := by
    intro i hi
    obtain ⟨k, hk, hd⟩ := h.2 (b + s * (i : ℤ))
    refine mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hi, ?_⟩⟩
    rwa [sub_add_eq_add_sub]
  exact (card_range N).symm.le.trans ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum est)))

private lemma first (h : Covers K a) (small : K.card ≤ 4) : 2 ∈ K := by
  by_contra no
  have e := count 60 1 0 h (fun k => 10 + (if k = 3 then 10 else 0) +
      (if k = 4 then 5 else 0) + (if k = 5 then 2 else 0)) (by
    intro k hk
    have := h.1 k hk
    have ne : k ≠ 2 := by rintro rfl; contradiction
    by_cases a₃ : k = 3
    · subst k
      exact bound (d := 3) (by decide) (by decide) (by intro i hi lt; simp; omega)
    by_cases a₄ : k = 4
    · subst k
      exact bound (d := 4) (by decide) (by decide) (by intro i hi lt; simp; omega)
    by_cases a₅ : k = 5
    · subst k
      exact bound (d := 5) (by decide) (by decide) (by intro i hi lt; simp; omega)
    simp only [ite_eq_right a₃, ite_eq_right a₄, ite_eq_right a₅, add_zero]
    apply bound (d := 6) (by decide) (by decide)
    intro i hi lt d
    rw [one_mul] at d
    have := Nat.le_of_dvd hi d
    omega)
  simp only [sum_add_distrib, sum_ite_eq', sum_const, smul_eq_mul] at e
  split_ifs at e <;> omega

private lemma second (h : Covers K a) (small : K.card ≤ 4) (two : 2 ∈ K) : 4 ∈ K := by
  by_contra no
  have e := count 12 2 (a 2 + 1) h (fun k =>
      (if k = 2 then 0 else 3) + (if k = 3 then 1 else 0) + (if k = 6 then 1 else 0)) (by
    intro k hk
    have := h.1 k hk
    have ne : k ≠ 4 := by rintro rfl; contradiction
    by_cases a₂ : k = 2
    · subst k
      have hh : hits (a 2 + 1 - a 2) 2 12 2 = ∅ := by
        ext i; simp [hits]
      rw [hh]
      decide
    by_cases a₃ : k = 3
    · subst k
      exact bound (d := 3) (by decide) (by decide) (by intro i hi lt; omega)
    by_cases a₆ : k = 6
    · subst k
      exact bound (d := 3) (by decide) (by decide) (by intro i hi lt; omega)
    simp only [ite_eq_right a₂, ite_eq_right a₃, ite_eq_right a₆, add_zero]
    apply bound (d := 4) (by decide) (by decide)
    intro i hi lt d
    have := Nat.le_of_dvd (show 0 < 2 * i by omega) d
    have km : k ≤ 6 := by omega
    interval_cases k <;> omega)
  simp only [sum_add_distrib, sum_ite_eq', sum_ite, sum_const, smul_eq_mul] at e
  have h₂ : K.filter (fun i => ¬i = 2) = K.erase 2 := by ext; simp [and_comm]
  simp [h₂, card_erase_of_mem two] at e
  split_ifs at e <;> omega

private lemma lower (h : Covers K a) : 5 ≤ K.card := by
  by_contra! low
  have two := first h (by omega)
  have four := second h (by omega) two
  obtain ⟨b, b₂, b₄⟩ : ∃ b : ℤ, ¬ 2 ∣ b - a 2 ∧ ¬ 4 ∣ b - a 4 := by
    by_cases ht : 4 ∣ a 2 + 1 - a 4
    · exact ⟨a 2 + 3, by omega, by omega⟩
    · exact ⟨a 2 + 1, by omega, ht⟩
  have e := count 6 4 b h (fun k =>
      (if k = 2 then 0 else if k = 4 then 0 else 2) + (if k = 8 then 1 else 0)) (by
    intro k hk
    have := h.1 k hk
    by_cases a₂ : k = 2
    · subst k
      have hh : hits (b - a 2) 4 6 2 = ∅ := by ext i; simp [hits]; omega
      rw [hh]
      decide
    by_cases a₄ : k = 4
    · subst k
      have hh : hits (b - a 4) 4 6 4 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have ht := (mem_filter.mp hi).2
        norm_num at ht
        exact b₄ ht
      rw [hh]
      decide
    by_cases a₈ : k = 8
    · subst k
      exact bound (d := 2) (by decide) (by decide) (by intro i hi lt; omega)
    simp only [ite_eq_right a₂, ite_eq_right a₄, ite_eq_right a₈, add_zero]
    apply bound (d := 3) (by decide) (by decide)
    intro i hi lt d
    have := Nat.le_of_dvd (show 0 < 4 * i by omega) d
    have km : k ≤ 8 := by omega
    interval_cases k <;> omega)
  simp only [sum_add_distrib, sum_ite_eq', sum_ite, sum_const, smul_eq_mul] at e
  have h₂ (S : Finset ℕ) (k : ℕ) : S.filter (fun i => ¬i = k) = S.erase k := by
    ext; simp [and_comm]
  have h₄ : 4 ∈ K.erase 2 := mem_erase.mpr ⟨by decide, four⟩
  simp [h₂, card_erase_of_mem h₄, card_erase_of_mem two] at e
  split_ifs at e <;> omega

public theorem solution : IsLeast {n | ∃ K a, Covers K a ∧ K.card = n} 5 := by
  constructor
  · let K : Finset ℕ := {2, 3, 4, 6, 12}
    let a : ℕ → ℤ
      | 2 => 1
      | 6 => 2
      | 12 => 10
      | _ => 0
    refine ⟨K, a, ⟨by decide, ?_⟩, by decide⟩
    intro x
    have hits : ∀ t : Fin 12, ∃ k ∈ K, (k : ℤ) ∣ (t.val : ℤ) - a k := by decide
    have div : ∀ k ∈ K, (k : ℤ) ∣ 12 := by decide
    let t : Fin 12 := ⟨(x % 12).toNat, by omega⟩
    obtain ⟨k, hk, hd⟩ := hits t
    refine ⟨k, hk, ?_⟩
    have eq : (t.val : ℤ) = x % 12 := by unfold t; dsimp; omega
    rw [eq] at hd
    have hw : (k : ℤ) ∣ 12 * (x / 12) := dvd_mul_of_dvd_left (div k hk) _
    convert dvd_add hd hw using 1
    omega
  · rintro _ ⟨K, a, h, rfl⟩
    exact lower h

end Bariz.Turkey.MO2009.P6
