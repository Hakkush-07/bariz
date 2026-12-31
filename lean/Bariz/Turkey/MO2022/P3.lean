module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2022, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983566p26754341)

## Restatement

Let $a_1,\ldots,a_{2022}$ be nonnegative real numbers with sum $1$.
Find the maximum number of ordered pairs $(i,j)$ with $1\le i,j\le 2022$
satisfying
$$
a_i^2+a_j\ge\frac 1{2021}.
$$

## Solution

**Answer.** $2022\cdot2021$.

We solve the problem for $n\ge3$ numbers with threshold $1/(n-1)$.
Take one number equal to $0$ and all others equal to $1/(n-1)$.
Every pair whose second entry is nonzero works, giving $n(n-1)$ pairs.

Conversely, order the numbers increasingly. Since the $n$ sums
$a_i+a_{n+1-i}$ have average $2/n$, there are indices $i,j$ with
$i+j=n+1$ and $a_i+a_j\le 2/n$. Take $x=a_i\ge y=a_j$ by interchanging
them if necessary. Write $r=1/n$. Then $0\le y\le r$ and
$$
x^2+y\le(2r-y)^2+y=r^2+r-(r-y)(1-3r+y)
\le r^2+r<\frac1{n-1}.
$$
Hence all pairs in the rectangle $[1,i]\times[1,j]$ fail. There are
$ij\ge i+j-1=n$ of them, giving the required upper bound. $\square$
-/

namespace Bariz.Turkey.MO2022.P3

open Finset

variable {m : ℕ}

@[expose] public noncomputable def count (a : Fin (m + 1) → ℝ) :=
  #{p : Fin (m + 1) × Fin (m + 1) | 1 / (m : ℝ) ≤ a p.1 ^ 2 + a p.2}

private lemma small_pair (hm : 2 ≤ m) {x y : ℝ} (hy : 0 ≤ y) (le : y ≤ x)
    (h : x + y ≤ 2 / ((m : ℝ) + 1)) : x ^ 2 + y < 1 / (m : ℝ) := by
  let r := 1 / ((m : ℝ) + 1)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 3 * r ≤ 1 := by unfold r; field_simp; linarith
  have hs : x + y ≤ 2 * r := by unfold r; rwa [← mul_div_assoc, mul_one]
  have hy' : y ≤ r := by linarith
  calc
    x ^ 2 + y ≤ (2 * r - y) ^ 2 + y := by
      nlinarith [sq_le_sq' (show -(2 * r - y) ≤ x by linarith) (show x ≤ 2 * r - y by linarith)]
    _ ≤ r ^ 2 + r := by nlinarith [mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 1 - 3*r + y by
        linarith)]
    _ < _ := by
      have : 0 < (m : ℝ) := by linarith
      unfold r
      field_simp
      linarith

private lemma upper (hm : 2 ≤ m) (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (total : ∑ i, a i = 1) : count a ≤ (m + 1) * m := by
  let e := Tuple.sort a
  let b := a ∘ e
  have mono : Monotone b := Tuple.monotone_sort a
  have sum : ∑ i, b i = 1 := (Equiv.sum_comp e a).trans total
  have avg : ∑ i : Fin (m + 1), (b i + b i.rev) ≤ ∑ _i : Fin (m + 1), 2 / ((m : ℝ) + 1) := by
    rw [sum_add_distrib, sum, show ∑ i : Fin (m + 1), b i.rev = 1 from
      (Equiv.sum_comp Fin.revPerm b).trans sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (by positivity)]
    norm_num
  obtain ⟨k, _, hk⟩ := exists_le_of_sum_le univ_nonempty avg
  obtain ⟨i, j, ends, bad⟩ : ∃ i j : Fin (m + 1), i.val + j.val = m ∧
      b i ^ 2 + b j < 1 / (m : ℝ) := by
    rcases le_total (b k) (b k.rev) with h | h
    · exact ⟨k.rev, k, by rw [Fin.val_rev]; omega, small_pair hm (ha _) h
        (by rwa [add_comm])⟩
    · exact ⟨k, k.rev, by rw [Fin.val_rev]; omega, small_pair hm (ha _) h hk⟩
  let good (p : Fin (m + 1) × Fin (m + 1)) := 1 / (m : ℝ) ≤ a p.1 ^ 2 + a p.2
  let : DecidablePred good := fun _ => inferInstanceAs (Decidable (_ ≤ (_ : ℝ)))
  have sub : ((Iic i ×ˢ Iic j).map (e.prodCongr e).toEmbedding) ⊆
      univ.filter (fun p => ¬good p) := by
    intro p hp
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_map.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    apply mem_filter.mpr
    refine ⟨mem_univ _, not_le.mpr ?_⟩
    change b u ^ 2 + b v < _
    have hn : 0 ≤ b u := ha _
    exact lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ hn (mono (mem_Iic.mp hu)) 2)
      (mono (mem_Iic.mp hv))) bad
  have fails := card_le_card sub
  rw [card_map, card_product, Fin.card_Iic, Fin.card_Iic] at fails
  have split := card_filter_add_card_filter_not (s := univ) good
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at split
  change #{p | good p} ≤ _
  nlinarith [Nat.zero_le (i.val * j.val)]

public theorem maximum (m : ℕ) (hm : 2 ≤ m) :
    IsGreatest {t | ∃ a : Fin (m + 1) → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ count a = t}
      ((m + 1) * m) := by
  have pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let a (i : Fin (m + 1)) : ℝ := if i = 0 then 0 else 1 / m
  have ha (i) : 0 ≤ a i := by unfold a; split <;> positivity
  have total : ∑ i, a i = 1 := by
    rw [← add_sum_erase _ _ (mem_univ 0)]
    have e : ∑ i ∈ univ.erase 0, a i = ∑ _i ∈ univ.erase (0 : Fin (m + 1)), 1 / (m : ℝ) :=
      sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [e, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
    simp [a]
  constructor
  · refine ⟨a, ha, total, le_antisymm (upper hm a ha total) ?_⟩
    have sub : (univ : Finset (Fin (m + 1))) ×ˢ univ.erase 0 ⊆
        univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => 1 / (m : ℝ) ≤ a p.1 ^ 2 + a p.2) := by
      intro p hp
      have ne := (mem_erase.mp (mem_product.mp hp).2).1
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [show a p.2 = 1 / m from ite_eq_right ne]
      exact le_add_of_nonneg_left (sq_nonneg _)
    unfold count
    simpa only [card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using card_le_card sub
  · rintro t ⟨b, hb, h, rfl⟩
    exact upper hm b hb h

public theorem solution :
    IsGreatest {t | ∃ a : Fin 2022 → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ count a = t}
      (2022 * 2021) :=
  maximum 2021 (by decide)

end Bariz.Turkey.MO2022.P3
