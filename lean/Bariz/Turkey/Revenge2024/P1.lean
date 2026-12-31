module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Logic.Equiv.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2024, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3373532p31407999)

## Restatement

Let $m,n$ be positive integers. Number the rows and columns of an $n\times n$
board from $1$ to $n$. The cell in row $i$ and column $j$ has color
$r_{i+j-1}$, where the subscripts of the $m$ colors $r_1,\ldots,r_m$
are taken modulo $m$. Find all pairs $(m,n)$ for which Ahmet can place
$n$ stones, one in each row and column, so that each color receives the
same number of stones.

Proposed by Sena Başaran

## Solution

**Answer.** We need $n=km$ with either $m$ odd or $k$ even.

Number the rows, columns and colors starting at $0$. Then the color of
$(i,j)$ is $i+j$ modulo $m$. If each color occurs $k$ times among the
stones, clearly $n=km$. Summing the colors in two ways gives
$$
k\frac{m(m-1)}2\equiv 2\frac{n(n-1)}2\equiv0\pmod m.
$$
Hence $k(m-1)$ is even, proving necessity.

If $m$ is odd, put the stones on the main diagonal. In each block of $m$
consecutive rows the colors are $0,2,\ldots,2m-2$ modulo $m$, all distinct.

If $k$ is even, write $n=2h$ so that $m\mid h$. Keep the first $h$ stones
on the diagonal and shift the remaining $h$ stones one column to the right,
cyclically within the last $h$ columns. Thus, for each $0\le j<h$, we have
one stone of color $2j$ and one of color $2j+1$ modulo $m$. Each color occurs
exactly $k$ times, as desired. $\square$
-/

namespace Bariz.Turkey.Revenge2024.P1

/-- Label the stones of each color by 0,...,k−1. Bijections to the rows and
columns express that each row and column receives exactly one stone. -/
@[expose] public def Possible (m n : ℕ) :=
  ∃ (k : ℕ) (row col : Fin k × Fin m ≃ Fin n),
    ∀ s, (row s).val + (col s).val ≡ s.2.val [MOD m]

variable {m n k : ℕ}

lemma twice_sum (n : ℕ) : (∑ i : Fin n, i.val) * 2 = n * (n - 1) := by
  rw [← Finset.sum_range_id_mul_two, Finset.sum_fin_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun i hi => dite_eq_left (Finset.mem_range.mp hi)

lemma necessary (hm : 0 < m) (row col : Fin k × Fin m ≃ Fin n)
    (colors : ∀ s, (row s).val + (col s).val ≡ s.2.val [MOD m]) :
    n = k * m ∧ (Odd m ∨ Even k) := by
  have count : n = k * m := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr row).symm
  have total : (∑ s, ((row s).val + (col s).val)) ≡
      ∑ s : Fin k × Fin m, s.2.val [MOD m] :=
    Nat.ModEq.sum fun s _ => colors s
  rw [Finset.sum_add_distrib, row.sum_comp Fin.val, col.sum_comp Fin.val,
    ← mul_two, twice_sum, Fintype.sum_prod_type] at total
  dsimp only at total
  rw [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at total
  have zero : n * (n - 1) ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ⟨k, count.trans (Nat.mul_comm k m)⟩ _)
  obtain ⟨z, eq⟩ := Nat.modEq_zero_iff_dvd.mp (total.symm.trans zero)
  have parity : Even (k * (m - 1)) := by
    refine ⟨z, Nat.mul_left_cancel hm ?_⟩
    calc
      m * (k * (m - 1)) = k * (m * (m - 1)) := by ring
      _ = k * (∑ i : Fin m, i.val) * 2 := by rw [← twice_sum, mul_assoc]
      _ = m * (z + z) := by rw [eq]; ring
  refine ⟨count, ?_⟩
  rcases Nat.even_mul.mp parity with e | e
  · exact Or.inr e
  · rw [Nat.even_iff] at e
    exact Or.inl (Nat.odd_iff.mpr (by omega))

/-- For odd m, the row within a block belonging to color c. -/
def half (c : Fin m) : Fin m :=
  ⟨if c.val % 2 = 0 then c.val / 2 else (m + c.val) / 2, by split <;> omega⟩

lemma double_half (hm : Odd m) (c : Fin m) :
    (half c).val + (half c).val ≡ c.val [MOD m] := by
  rw [Nat.odd_iff] at hm
  dsimp [half, Nat.ModEq]
  split
  · rw [show c.val / 2 + c.val / 2 = c.val by omega]
  · rw [show (m + c.val) / 2 + (m + c.val) / 2 = c.val + m by omega, Nat.add_mod_right]

lemma half_bijective (hm : Odd m) : Function.Bijective (@half m) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x y h
  have eq := double_half hm x
  rw [h] at eq
  have same := eq.symm.trans (double_half hm y)
  unfold Nat.ModEq at same
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at same
  exact Fin.ext same

lemma color_index (s : Fin k × Fin m) : (finProdFinEquiv s).val ≡ s.2.val [MOD m] := by
  rw [finProdFinEquiv_apply_val, Nat.ModEq, Nat.add_mul_mod_self_left]

lemma diagonal (hm : Odd m) (k : ℕ) : Possible m (k * m) := by
  let e := Equiv.ofBijective half (half_bijective hm)
  let pos := (Equiv.prodCongr (Equiv.refl (Fin k)) e).trans finProdFinEquiv
  refine ⟨k, pos, pos, fun s => ?_⟩
  have step := color_index (s.1, half s.2)
  exact (step.add step).trans (double_half hm s.2)

/-- Even labels use the first half of the diagonal. For odd labels the
offset is 0 for the row and 1 for the column, with cyclic wraparound. -/
def position (h offset : ℕ) (i : Fin (h + h)) : Fin (h + h) :=
  ⟨if i.val % 2 = 0 then i.val / 2
   else if i.val / 2 + offset < h then h + (i.val / 2 + offset) else h,
   by split_ifs <;> omega⟩

lemma position_bijective (h offset : ℕ) (small : offset ≤ 1) :
    Function.Bijective (position h offset) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro i j eq
  have val := congrArg Fin.val eq
  apply Fin.ext
  dsimp [position] at val
  split_ifs at val <;> omega

lemma shifted_color {h : ℕ} (div : m ∣ h) (i : Fin (h + h)) :
    (position h 0 i).val + (position h 1 i).val ≡ i.val [MOD m] := by
  have step : h ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr div
  have cases : (position h 0 i).val + (position h 1 i).val = i.val ∨
      (position h 0 i).val + (position h 1 i).val = i.val + h ∨
      (position h 0 i).val + (position h 1 i).val = i.val + (h + h) := by
    dsimp [position]
    split_ifs <;> omega
  rcases cases with e | e | e
  · rw [e]
  · rw [e]
    exact (Nat.ModEq.refl i.val).add step
  · rw [e]
    exact (Nat.ModEq.refl i.val).add (step.add step)

lemma shifted (m : ℕ) (hk : Even k) : Possible m (k * m) := by
  obtain ⟨w, rfl⟩ := hk
  let h := w * m
  rw [add_mul]
  let labels : Fin (w + w) × Fin m ≃ Fin (h + h) :=
    finProdFinEquiv.trans (finCongr (add_mul w w m))
  let row := Equiv.ofBijective _ (position_bijective h 0 (by decide))
  let col := Equiv.ofBijective _ (position_bijective h 1 (by decide))
  refine ⟨w + w, labels.trans row, labels.trans col, fun s => ?_⟩
  exact (shifted_color (dvd_mul_left m w) (labels s)).trans (color_index s)

public theorem solution (hm : 0 < m) (_hn : 0 < n) :
    Possible m n ↔ ∃ k, n = k * m ∧ (Odd m ∨ Even k) := by
  constructor
  · rintro ⟨k, row, col, colors⟩
    exact ⟨k, necessary hm row col colors⟩
  · rintro ⟨k, rfl, odd | even⟩
    · exact diagonal odd k
    · exact shifted m even

end Bariz.Turkey.Revenge2024.P1
