module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Turkey EGMO Team Selection Test 2024, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3254481p29882958)

## Restatement

Let $p$ be a prime. Each of $n$ sets of squares on a board with $p$ rows and
$k$ columns contains exactly one square in each column. Any two sets have
exactly one square in common, and every pair of squares in different columns
lies in some set. Find all possible pairs $(n,k)$ with $n,k\ge 2$.

## Solution

**Answer.** $(n,k)=(p^2,p+1)$.

Fix two columns. Each of the $p^2$ pairs of squares, one in each column,
occurs in exactly one set, so $n=p^2$. Moreover every square belongs to
exactly $p$ sets, one for each choice of its partner in another fixed column.

Now fix a set. At each of its $k$ squares it meets $p-1$ other sets.
Every other set is counted exactly once, so $k(p-1)=p^2-1$ and $k=p+1$.

Label the rows by $\mathbb F_p$ and the columns by $\mathbb F_p\cup\{\infty\}$.
For $a,b\in\mathbb F_p$, take the set given by
$$
S_{a,b}(x)=ax+b,\qquad S_{a,b}(\infty)=a.
$$
Two lines of equal slope meet only at infinity, while two lines of different
slopes meet at a unique finite column. Two squares in distinct finite columns
determine a line. If one square is at infinity, it fixes the slope, and the
other determines the intercept. $\square$
-/

namespace Bariz.Turkey.GTST2024.P5

open Finset Fintype

variable {I C R : Type}

/-- Row selected by set i in column c is f i c. -/
public structure Valid (f : I → C → R) : Prop where
  meet : ∀ i j, i ≠ j → ∃! c, f i c = f j c
  cover : ∀ c d, c ≠ d → ∀ a b, ∃ i, f i c = a ∧ f i d = b

/-- Two columns list every ordered pair of rows exactly once. -/
noncomputable def pairEquiv {f : I → C → R} (h : Valid f) {c d : C} (ne : c ≠ d) :
    I ≃ R × R :=
  Equiv.ofBijective (fun i => (f i c, f i d)) (by
    constructor
    · intro i j eq
      by_contra hij
      exact ne ((h.meet i j hij).unique (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    · rintro ⟨a, b⟩
      obtain ⟨i, hi, hj⟩ := h.cover _ _ ne a b
      exact ⟨i, Prod.ext hi hj⟩)

lemma in_column [Fintype I] [Fintype R] [Nontrivial C] [DecidableEq R] {f : I → C → R} (h : Valid f)
    (i : I) (c : C) : (∑ j, if f i c = f j c then 1 else 0) = Fintype.card R := by
  obtain ⟨d, ne⟩ := exists_ne c
  let e := pairEquiv h ne.symm
  let g (x : R × R) : ℕ := if f i c = x.1 then 1 else 0
  change ∑ j, g (e j) = _
  rw [e.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [g]

lemma count [Fintype I] [Fintype C] [Fintype R] [Nontrivial C] [Nonempty I]
    {f : I → C → R} (h : Valid f)
    {p : ℕ} (hp : 1 < p) (rows : Fintype.card R = p) :
    Fintype.card I = p ^ 2 ∧ Fintype.card C = p + 1 := by
  classical
  obtain ⟨c, d, ne⟩ := exists_pair_ne C
  have total := Fintype.card_congr (pairEquiv h ne)
  rw [Fintype.card_prod, rows, ← sq] at total
  refine ⟨total, ?_⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  let hit (j : I) (x : C) : ℕ := if f i x = f j x then 1 else 0
  have visits (j : I) : (∑ x, hit j x) + (if i = j then 1 else 0) =
      1 + (if i = j then Fintype.card C else 0) := by
    by_cases eq : i = j
    · subst j
      simp [hit, add_comm]
    obtain ⟨x, hx, uniq⟩ := h.meet _ _ eq
    rw [Finset.sum_eq_single x]
    · simp [hit, hx, eq]
    · intro y _ hxy
      exact ite_eq_right (fun hy => hxy (uniq _ hy))
    · simp
  have both := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => visits j)
  rw [sum_add_distrib, sum_add_distrib, sum_comm] at both
  have col (x : C) : ∑ j, hit j x = p := (in_column h i x).trans rows
  simp only [col, sum_const, card_univ, smul_eq_mul, mul_one, Fintype.sum_ite_eq, total] at both
  -- Cancel p - 1 in k(p - 1) = p² - 1.
  rcases lt_trichotomy (Fintype.card C) (p + 1) with lt | eq | gt
  · nlinarith
  · exact eq
  · nlinarith

variable {K : Type} [Field K]

/-- The last column records the slope. -/
def line (u : K × K) : Option K → K
  | some x => u.1 * x + u.2
  | none => u.1

lemma lines : Valid (line (K := K)) := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ ne
    by_cases eq : a = c
    · subst c
      refine ⟨none, rfl, ?_⟩
      rintro (_ | x) hx
      · rfl
      · simp only [line, add_right_inj] at hx
        exact (ne (by rw [hx])).elim
    · have nz := sub_ne_zero.mpr eq
      refine ⟨some ((d - b) / (a - c)), ?_, ?_⟩
      · simp only [line]
        field_simp
        ring
      rintro (_ | x) hx
      · exact (eq hx).elim
      · simp only [line] at hx
        exact congrArg some ((eq_div_iff nz).mpr (by linear_combination hx))
  · rintro (_ | x) (_ | y) ne u v
    · exact (ne rfl).elim
    · exact ⟨(u, v - u * y), rfl, by simp [line]⟩
    · exact ⟨(v, u - v * x), by simp [line], rfl⟩
    · have nz : x - y ≠ 0 := sub_ne_zero.mpr (fun h => ne (by rw [h]))
      let a := (u - v) / (x - y)
      refine ⟨(a, u - a * x), by simp [line], ?_⟩
      have e : a * (x - y) = u - v := div_mul_cancel₀ _ nz
      simp only [line]
      linear_combination -e

lemma reindex {I' C' : Type} {f : I → C → R} (h : Valid f) (i : I' ≃ I) (c : C' ≃ C) :
    Valid (fun j x => f (i j) (c x)) := by
  constructor
  · intro j l ne
    obtain ⟨x, hx, uniq⟩ := h.meet _ _ (i.injective.ne ne)
    refine ⟨c.symm x, by simpa, ?_⟩
    intro y hy
    exact c.eq_symm_apply.mpr (uniq _ hy)
  · intro x y ne a b
    obtain ⟨j, u, v⟩ := h.cover _ _ (c.injective.ne ne) a b
    exact ⟨i.symm j, by simpa using And.intro u v⟩

public theorem solution (p n k : ℕ) (hp : Nat.Prime p) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (∃ f : Fin n → Fin k → ZMod p, Valid f) ↔ n = p ^ 2 ∧ k = p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨f, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    simpa using count h hp.one_lt (ZMod.card p)
  · rintro ⟨rfl, rfl⟩
    let i : Fin (p ^ 2) ≃ ZMod p × ZMod p := Fintype.equivOfCardEq (by simp [ZMod.card, sq])
    let c : Fin (p + 1) ≃ Option (ZMod p) := Fintype.equivOfCardEq (by simp [ZMod.card])
    exact ⟨_, reindex lines i c⟩

end Bariz.Turkey.GTST2024.P5
