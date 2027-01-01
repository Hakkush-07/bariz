module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max

/-!
# Turkey Mathematical Olympiad 1999, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h383463p2126811)

## Restatement

Let $n,p$ be positive integers. Prove that there are exactly
$(p+1)^{n+1}-p^{n+1}$ functions
$$
f:\{1,\ldots,n\}\to\{-p,-p+1,\ldots,p\}
$$
with $|f(i)-f(j)|\le p$ for all $i,j$.

## Solution

Prepend a zero to the list of values and subtract the minimum from
every entry. The new list has length $n+1$, all its entries belong
to $\{0,\ldots,p\}$, and at least one of them is zero.

Conversely, from any such list subtract its first entry and then
drop the initial zero. This recovers a function of the desired kind,
and the two operations undo each other. Of the $(p+1)^{n+1}$ lists
only the $p^{n+1}$ with no zero are excluded. $\square$
-/

namespace Bariz.Turkey.MO1999.P3

open Finset

public def Valid {n : ℕ} (p : ℕ) (f : Fin n → ℤ) : Prop :=
  (∀ i, -(p : ℤ) ≤ f i ∧ f i ≤ p) ∧ ∀ i j, |f i - f j| ≤ p

variable {n p : ℕ}

private abbrev Word (n p : ℕ) := Option (Fin n) → Fin (p + 1)

private def Positive (u : Word n p) := ∀ i, 0 < (u i).val

private def tables (n p : ℕ) : (Option (Fin n) → Fin p) ≃ {u : Word n p // Positive u} where
  toFun f := ⟨fun i => (f i).succ, fun i => Nat.succ_pos _⟩
  invFun u i := ⟨(u.val i).val - 1, by have := u.property i; omega⟩
  left_inv f := by ext i; simp
  right_inv u := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.sub_add_cancel (u.property i)

private def diff (u : Word n p) (i : Fin n) : ℤ :=
  ((u (some i)).val : ℤ) - (u none).val

private lemma good (u : Word n p) : Valid p (diff u) := by
  constructor
  · intro i
    unfold diff
    omega
  · intro i j
    rw [abs_le]
    unfold diff
    omega

private lemma zero (u : Word n p) (h : ¬Positive u) : ∃ i, (u i).val = 0 := by
  unfold Positive at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by omega⟩

private lemma unique (u v : Word n p) (hu : ¬Positive u) (hv : ¬Positive v)
    (e : diff u = diff v) : u = v := by
  have offset (i) : ((u i).val : ℤ) - (u none).val = (v i).val - ((v none).val : ℤ) := by
    cases i with
    | none => simp
    | some j => exact congrFun e j
  obtain ⟨i, hi⟩ := zero u hu
  obtain ⟨j, hj⟩ := zero v hv
  funext k
  apply Fin.ext
  have := offset i
  have := offset j
  have := offset k
  omega

private lemma normalize (f : Fin n → ℤ) (h : Valid p f) :
    ∃ u : Word n p, ¬Positive u ∧ diff u = f := by
  let g : Option (Fin n) → ℤ := fun i => i.elim 0 f
  have close (i j) : g i - g j ≤ p := by
    cases i <;> cases j
    · simp [g]
    · rename_i k; simp [g]; have := (h.1 k).1; omega
    · rename_i k; simpa [g] using (h.1 k).2
    · rename_i a b; exact (abs_le.mp (h.2 a b)).2
  obtain ⟨m, _, best⟩ := univ.exists_min_image g univ_nonempty
  let u : Word n p := fun i => ⟨(g i - g m).toNat, by have := close i m; omega⟩
  refine ⟨u, fun all => ?_, ?_⟩
  · have := all m
    simp [u] at this
  · funext i
    have ev (j) : ((u j).val : ℤ) = g j - g m :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (best j (mem_univ _)))
    unfold diff
    rw [ev, ev]
    simp [g]

public theorem solution (n p : ℕ) :
    Nat.card {f : Fin n → ℤ // Valid p f} = (p + 1) ^ (n + 1) - p ^ (n + 1) := by
  classical
  let D : {u : Word n p // ¬Positive u} → {f : Fin n → ℤ // Valid p f} :=
    fun u => ⟨diff u.val, good u.val⟩
  have bij : Function.Bijective D := by
    constructor
    · intro u v e
      exact Subtype.ext (unique u.val v.val u.property v.property (congrArg Subtype.val e))
    · intro f
      obtain ⟨u, hu, e⟩ := normalize f.val f.property
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective D bij), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, ← Fintype.card_congr (tables n p)]
  simp [Word]

end Bariz.Turkey.MO1999.P3
