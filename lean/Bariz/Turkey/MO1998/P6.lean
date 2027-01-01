module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Turkey Mathematical Olympiad 1998, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421459p2381010)

## Restatement

Some grid points of an $n\times n$ chessboard are marked so that every
square made up of unit cells has a marked point on its boundary.
Let $l(n)$ be the least possible number of marked points. Prove that
$$
\lim_{n\to\infty}\frac{l(n)}{n^2}=\frac27.
$$

## Solution

Give each unit cell two points to distribute. If it has just one marked
corner, give both points to it. Otherwise give one point to each marked
corner, using extra points if necessary. The total distributed is at least
$2n^2$.

No marked point receives more than seven. Indeed, a boundary point belongs
to at most two cells. An interior marked point belongs to four, but the
$2\times2$ square centered there has another marked point on its boundary.
Thus at least one of the four cells has a second marked corner. We get
$7l(n)\ge2n^2$.

For the other direction mark all points $(x,y)$ with
$$
x+2y+a\equiv0\ \text{or}\ 3\pmod7
$$
for a fixed integer $a$. On a unit square the four values before reduction
are consecutive. On a square of side two the boundary values are seven
consecutive integers with just the middle one missing. For larger squares
the bottom side alone has at least four consecutive values. In every case
at least one boundary point is marked.

As $a$ runs from $0$ to $6$, each grid point is marked twice. Some choice
therefore uses at most $2(n+1)^2/7$ marks. Dividing both bounds by $n^2$
gives the result. $\square$
-/

namespace Bariz.Turkey.MO1998.P6

open Finset Filter

public abbrev Point := ℕ × ℕ

public def grid (n : ℕ) := range n ×ˢ range n

/-- The lower left corner is c, the side length is k. -/
public def OnSide (c : Point) (k : ℕ) (p : Point) : Prop :=
  c.1 ≤ p.1 ∧ p.1 ≤ c.1 + k ∧ c.2 ≤ p.2 ∧ p.2 ≤ c.2 + k ∧
    (p.1 = c.1 ∨ p.1 = c.1 + k ∨ p.2 = c.2 ∨ p.2 = c.2 + k)

private instance (c k p) : Decidable (OnSide c k p) := by unfold OnSide; infer_instance

public def Covers (n : ℕ) (S : Finset Point) : Prop :=
  S ⊆ grid (n + 1) ∧ ∀ c : Point, ∀ k : ℕ, 1 ≤ k → c.1 + k ≤ n → c.2 + k ≤ n →
    ∃ p ∈ S, OnSide c k p

public noncomputable def least (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S, Covers n S ∧ #S = m}

variable {n : ℕ} {S : Finset Point}

private lemma mem (c : Point) : c ∈ grid n ↔ c.1 < n ∧ c.2 < n := by simp [grid]

private lemma size (n) : #(grid n) = n ^ 2 := by simp [grid, sq]

private def pay (S : Finset Point) (c : Point) : ℕ :=
  if #(S.filter (OnSide c 1)) = 1 then 2 else 1

private def around (n : ℕ) (p : Point) :=
  (grid n).filter fun c => OnSide c 1 p

private lemma degree (n : ℕ) (p : Point) :
    #(around n p) ≤ (min p.1 (n - 1) + 1 - (p.1 - 1)) *
      (min p.2 (n - 1) + 1 - (p.2 - 1)) := by
  let row (i : ℕ) := Icc (i - 1) (min i (n - 1))
  have sub : around n p ⊆ row p.1 ×ˢ row p.2 := by
    intro c hc
    obtain ⟨h, a⟩ := mem_filter.mp hc
    rw [mem] at h
    unfold OnSide at a
    simp only [mem_product, row, mem_Icc]
    omega
  simpa [row, Nat.card_Icc] using card_le_card sub

private lemma share (h : Covers n S) {p : Point} (hp : p ∈ S)
    (inner : 0 < p.1 ∧ p.1 < n ∧ 0 < p.2 ∧ p.2 < n) :
    ∃ c ∈ around n p, pay S c = 1 := by
  obtain ⟨q, hq, side⟩ := h.2 (p.1 - 1, p.2 - 1) 2 (by decide)
    (by dsimp; omega) (by dsimp; omega)
  let c : Point := (min p.1 q.1, min p.2 q.2)
  simp only [OnSide] at side
  have ne : p ≠ q := by rintro rfl; omega
  have bound := (mem _).mp (h.1 hq)
  have hc : c ∈ grid n := by rw [mem]; unfold c; dsimp; omega
  have a : OnSide c 1 p := by unfold OnSide c; dsimp; omega
  have b : OnSide c 1 q := by unfold OnSide c; dsimp; omega
  have many : 1 < #(S.filter (OnSide c 1)) :=
    one_lt_card.mpr ⟨p, mem_filter.mpr ⟨hp, a⟩, q, mem_filter.mpr ⟨hq, b⟩, ne⟩
  exact ⟨c, mem_filter.mpr ⟨hc, a⟩, by simp [pay, many.ne']⟩

private lemma received (h : Covers n S) (p : Point) (hp : p ∈ S) :
    ∑ c ∈ around n p, pay S c ≤ 7 := by
  have row (i : ℕ) : min i (n - 1) + 1 - (i - 1) ≤ 2 := by omega
  have cap := degree n p
  have cells := cap.trans (Nat.mul_le_mul (row p.1) (row p.2))
  have high (T : Finset Point) : ∑ c ∈ T, pay S c ≤ #T * 2 := by
    have e := sum_le_sum (s := T) (f := pay S) (g := fun _ => 2)
      (by intro c _; unfold pay; split <;> decide)
    simpa using e
  by_cases inner : 0 < p.1 ∧ p.1 < n ∧ 0 < p.2 ∧ p.2 < n
  · obtain ⟨c, hc, one⟩ := share h hp inner
    rw [← add_sum_erase _ _ hc, one]
    have := high ((around n p).erase c)
    rw [card_erase_of_mem hc] at this
    omega
  · have edge : #(around n p) ≤ 2 := by
      by_cases a : 0 < p.1 ∧ p.1 < n
      · exact cap.trans (Nat.mul_le_mul (row p.1) (show _ ≤ 1 by omega))
      · exact cap.trans (Nat.mul_le_mul (show _ ≤ 1 by omega) (row p.2))
    have := high (around n p)
    omega

private lemma lower (h : Covers n S) : 2 * n ^ 2 ≤ 7 * #S := by
  have unit (c) (hc : c ∈ grid n) :
      2 ≤ ∑ p ∈ S, if OnSide c 1 p then pay S c else 0 := by
    obtain ⟨a, b⟩ := (mem _).mp hc
    obtain ⟨p, hp, side⟩ := h.2 c 1 le_rfl a b
    have pos : 0 < #(S.filter (OnSide c 1)) :=
      card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, side⟩⟩
    rw [← sum_filter, sum_const, smul_eq_mul]
    change 2 ≤ #(S.filter (OnSide c 1)) * pay S c
    unfold pay
    split <;> omega
  calc
    _ = ∑ _c ∈ grid n, 2 := by simp [size, mul_comm]
    _ ≤ ∑ c ∈ grid n, ∑ p ∈ S, if OnSide c 1 p then pay S c else 0 := sum_le_sum unit
    _ = ∑ p ∈ S, ∑ c ∈ around n p, pay S c := by
      rw [sum_comm]
      simp only [around, sum_filter]
    _ ≤ ∑ _p ∈ S, 7 := sum_le_sum (received h)
    _ = _ := by simp [mul_comm]

private def mark (r : ℕ) : Prop := r % 7 = 0 ∨ r % 7 = 3

private instance (r) : Decidable (mark r) := by unfold mark; infer_instance

private def pattern (n a : ℕ) := (grid (n + 1)).filter fun p => mark (p.1 + 2 * p.2 + a)

private lemma hit (r k : ℕ) (hk : 0 < k) :
    ∃ i ≤ k, ∃ j ≤ k, (i = 0 ∨ j = 0 ∨ i = k ∨ j = k) ∧ mark (r + i + 2 * j) := by
  let b : Fin 7 := ⟨r % 7, by omega⟩
  have red (i j : ℕ) : mark (b.val + i + 2 * j) → mark (r + i + 2 * j) := by
    simp [b, mark, Nat.add_assoc, Nat.mod_add_mod]
  by_cases small : k < 3
  · have test : ∀ x : Fin 7, ∀ l : Fin 3, 0 < l.val →
        ∃ i : Fin 3, i.val ≤ l.val ∧ ∃ j : Fin 3, j.val ≤ l.val ∧
          (i.val = 0 ∨ j.val = 0 ∨ i.val = l.val ∨ j.val = l.val) ∧
            mark (x.val + i.val + 2 * j.val) := by decide
    obtain ⟨i, hi, j, hj, e, m⟩ := test b ⟨k, small⟩ hk
    exact ⟨i, hi, j, hj, e, red _ _ m⟩
  · have test : ∀ x : Fin 7, ∃ i : Fin 4, mark (x.val + i.val + 2 * 0) := by decide
    obtain ⟨i, m⟩ := test b
    exact ⟨i, by omega, 0, by omega, .inr (.inl rfl), red _ _ m⟩

private lemma works (n a : ℕ) : Covers n (pattern n a) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro c k hk x y
  obtain ⟨i, hi, j, hj, e, m⟩ := hit (c.1 + 2 * c.2 + a) k hk
  refine ⟨(c.1 + i, c.2 + j), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem]; dsimp; omega
  · dsimp
    rwa [show c.1 + i + 2 * (c.2 + j) + a = c.1 + 2 * c.2 + a + i + 2 * j by omega]
  · unfold OnSide; dsimp; omega

private lemma twice (r : ℕ) : ∑ a ∈ range 7, (if mark (r + a) then 1 else 0 : ℕ) = 2 := by
  have test : ∀ s : Fin 7, ∑ a ∈ range 7, (if mark (s.val + a) then 1 else 0 : ℕ) = 2 := by
    decide
  simpa [mark, Nat.mod_add_mod] using test ⟨r % 7, by omega⟩

public theorem bounds (n : ℕ) :
    2 * n ^ 2 ≤ 7 * least n ∧ 7 * least n ≤ 2 * (n + 1) ^ 2 := by
  let counts := {m : ℕ | ∃ S, Covers n S ∧ #S = m}
  have ne : counts.Nonempty := ⟨_, _, works n 0, rfl⟩
  obtain ⟨S, hs, eq⟩ := Nat.sInf_mem ne
  constructor
  · change #S = least n at eq
    rw [← eq]
    exact lower hs
  have per (a) : #(pattern n a) = ∑ p ∈ grid (n + 1),
      if mark (p.1 + 2 * p.2 + a) then 1 else 0 := by
    rw [← sum_filter]
    simp [pattern]
  calc
    _ = ∑ _a ∈ range 7, least n := by simp
    _ ≤ ∑ a ∈ range 7, #(pattern n a) := sum_le_sum fun a _ =>
      Nat.sInf_le (show #(pattern n a) ∈ counts from ⟨_, works n a, rfl⟩)
    _ = 2 * (n + 1) ^ 2 := by
      simp_rw [per]
      rw [sum_comm]
      simp_rw [twice]
      simp [size, mul_comm]

open scoped Topology

public theorem solution :
    Tendsto (fun n : ℕ => (least n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (2 / 7)) := by
  have limit : Tendsto (fun n : ℕ => 2 / 7 * (1 + (n : ℝ)⁻¹) ^ 2) atTop (𝓝 (2 / 7)) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (2 / 7 : ℝ))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add h).pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h : 2 * (n : ℝ) ^ 2 ≤ 7 * least n := by exact_mod_cast (bounds n).1
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h : 7 * (least n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by exact_mod_cast (bounds n).2
    field_simp
    linarith

end Bariz.Turkey.MO1998.P6
