module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Turkey Mathematical Olympiad 2000, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434178p2963448)

## Restatement

Two functions $f,g$ on $\{1,\ldots,2000\}^2$ differ on at most $n$ ordered
pairs. Find the largest $n$ for which one can always choose $1000$-element
sets $X,Y\subseteq\{1,\ldots,2000\}$ such that $f(x,y)=g(x,y)$ whenever
$x\notin X$ and $y\notin Y$.

## Solution

More generally, in a $2m$ by $2m$ array we can cover any $3m$ marked
entries by $m$ rows and $m$ columns. Indeed, if at least $m$ rows have at
most one mark each, leave $m$ of those rows uncovered. Otherwise cover
$m$ rows with at least two marks each. Either way at most $m$ marks
remain, and $m$ columns suffice to cover them.

To see that $3m+1$ need not work, mark all diagonal entries and also
$$
(1,2),(2,3),\ldots,(m,m+1),(m+1,1).
$$
If $R$ is the set of $m$ uncovered rows, the diagonal forces the set of
covered columns to be exactly $R$. Some index from $1$ to $m+1$ belongs
to $R$, since only $m-1$ indices lie outside this range. The extra marks
force the successor of each such index to belong to $R$, cyclically.
Thus $R$ contains all $m+1$ indices, a contradiction.

Taking the marks to be the positions where $f$ and $g$ differ and putting
$m=1000$ gives the answer $3000$. $\square$

## Formalization

We specify the disagreements by a set of columns for each row. Every
pattern occurs, for instance by taking $f=0$ and $g$ to be the indicator
of the marked entries.
-/

namespace Bariz.Turkey.MO2000.P3

open Finset

public def Works (m n : ℕ) : Prop :=
  ∀ D : Fin (2 * m) → Finset (Fin (2 * m)), (∑ i, (D i).card) ≤ n →
    ∃ X Y : Finset (Fin (2 * m)), X.card = m ∧ Y.card = m ∧ ∀ i ∉ X, D i ⊆ Y

private lemma rows (m : ℕ) (d : Fin (2 * m) → ℕ) (h : ∑ i, d i ≤ 3 * m) :
    ∃ R : Finset (Fin (2 * m)), R.card = m ∧ ∑ i ∈ R, d i ≤ m := by
  let L := univ.filter (fun i ↦ d i ≤ 1)
  by_cases many : m ≤ L.card
  · obtain ⟨R, hr, size⟩ := exists_subset_card_eq many
    refine ⟨R, size, ?_⟩
    calc
      ∑ i ∈ R, d i ≤ ∑ _i ∈ R, 1 := sum_le_sum fun i hi ↦ (mem_filter.mp (hr hi)).2
      _ = m := by simp [size]
  · have enough : m ≤ Lᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨S, hs, size⟩ := exists_subset_card_eq enough
    refine ⟨Sᶜ, by rw [card_compl, Fintype.card_fin, size]; omega, ?_⟩
    have b : 2 * m ≤ ∑ i ∈ S, d i := by
      calc
        2 * m = ∑ _i ∈ S, 2 := by simp [size, mul_comm]
        _ ≤ ∑ i ∈ S, d i := by
          refine sum_le_sum fun i hi ↦ ?_
          have u := mem_compl.mp (hs hi)
          exact Nat.succ_le_of_lt (by simpa [L] using u : 1 < d i)
    have := sum_add_sum_compl S d
    omega

private lemma cover (m : ℕ) : Works m (3 * m) := by
  intro D h
  obtain ⟨R, size, small⟩ := rows m (fun i ↦ (D i).card) h
  have b : (R.biUnion D).card ≤ m := card_biUnion_le.trans small
  obtain ⟨Y, hy, cy⟩ := exists_superset_card_eq b (by rw [Fintype.card_fin]; omega)
  refine ⟨Rᶜ, Y, by rw [card_compl, Fintype.card_fin, size]; omega, cy, ?_⟩
  intro i hi j hj
  exact hy (mem_biUnion.mpr ⟨i, by simpa using hi, hj⟩)

open Fin.NatCast in
private lemma cycle {m : ℕ} (e : Fin (m + 1) ↪ Fin (2 * m))
    (R : Finset (Fin (2 * m))) (size : R.card = m)
    (step : ∀ i : Fin (m + 1), e i ∈ R → e (i + 1) ∈ R) : False := by
  have big : (univ.map e).card = m + 1 := by simp
  have b : Rᶜ.card < (univ.map e).card := by
    rw [card_compl, Fintype.card_fin, size, big]
    omega
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card b
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  have reach (k : ℕ) : e (i + k) ∈ R := by
    induction k with
    | zero => simpa using hx'
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact step _ ih
  have sub : univ.map e ⊆ R := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    simpa [add_comm i] using reach (j - i).val
  have := card_le_card sub
  omega

open Fin.NatCast in
private lemma sharp {m n : ℕ} (hm : 0 < m) (h : Works m n) : n ≤ 3 * m := by
  by_contra! bad
  let e : Fin (m + 1) ↪ Fin (2 * m) := Fin.castLEEmb (by omega)
  let S := univ.map e
  let D (i : Fin (2 * m)) : Finset (Fin (2 * m)) :=
    if i ∈ S then {e (i.val + 1), i} else {i}
  have bound : ∑ i, (D i).card ≤ n := by
    calc
      ∑ i, (D i).card ≤ ∑ i, (1 + if i ∈ S then 1 else 0) := by
        refine sum_le_sum fun i _ ↦ ?_
        unfold D
        split
        · exact (card_insert_le _ _).trans (by simp)
        · simp
      _ = 2 * m + (m + 1) := by
        rw [sum_add_distrib, ← card_filter]
        simp [S, card_image_of_injective _ e.injective]
      _ ≤ n := by omega
  obtain ⟨X, Y, cx, cy, cover⟩ := h D bound
  have diag (i : Fin (2 * m)) : i ∈ D i := by unfold D; split <;> simp
  have sub : Xᶜ ⊆ Y := fun i hi ↦ cover i (mem_compl.mp hi) (diag i)
  have eq := eq_of_subset_of_card_le sub (by rw [card_compl, Fintype.card_fin, cx, cy]; omega)
  refine cycle e Y cy (fun i hi ↦ ?_)
  have mbr : e i ∈ S := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hx : e i ∉ X := mem_compl.mp (by rwa [eq])
  apply cover _ hx
  rw [show D (e i) = {e ((e i).val + 1), e i} by simp [D, mbr]]
  have val : (e i).val = i.val := rfl
  rw [val, Fin.cast_val_eq_self]
  exact mem_insert_self _ _

public theorem general {m : ℕ} (hm : 0 < m) :
    IsGreatest {n | Works m n} (3 * m) :=
  ⟨cover m, fun _ h ↦ sharp hm h⟩

public theorem solution : IsGreatest {n | Works 1000 n} 3000 :=
  general (by decide : 0 < 1000)

end Bariz.Turkey.MO2000.P3
