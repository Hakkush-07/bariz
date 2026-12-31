module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Fin.Basic

/-!
# Turkey Team Selection Test 2012, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471779p2641320)

## Restatement

Let $A=\{1,\ldots,2012\}$ and $B=\{1,\ldots,19\}$. How many functions
$f:\mathcal P(A)\to B$ satisfy
$$
f(X\cap Y)=\min\{f(X),f(Y)\}
$$
for every pair of subsets $X,Y$ of $A$?

## Solution

**Answer.** $1^{2012}+2^{2012}+\cdots+19^{2012}$.

Put $k=f(A)$. Since $X=X\cap A$, we have $f(X)\le k$. For each $i\in A$
choose $b_i=f(A\setminus\{i\})$ from $1,\ldots,k$. These choices determine
the whole function. Indeed, intersecting $A$ with the sets
$A\setminus\{i\}$ for $i\notin X$ gives
$$
f(X)=\min\bigl(\{k\}\cup\{b_i:i\notin X\}\bigr).
$$
Conversely, the formula always works since the elements missing from
$X\cap Y$ are exactly those missing from $X$ or from $Y$. Thus we have
$k^{2012}$ choices for each $k$, giving the required sum. $\square$

## Formalization

The values in both finite sets are numbered starting at zero.
-/

namespace Bariz.Turkey.TST2012.P1

open Finset

public abbrev Functions (n m : ℕ) :=
  {f : Finset (Fin n) → Fin (m + 1) // ∀ X Y, f (X ∩ Y) = min (f X) (f Y)}

variable {n m : ℕ}

private abbrev Choices (n m : ℕ) := Σ k : Fin (m + 1), Fin n → Fin (k.val + 1)

private def weight (b : Choices n m) (i : Fin n) : Fin (m + 1) :=
  ⟨(b.2 i).val, by have := (b.2 i).isLt; omega⟩

private def build (b : Choices n m) : Functions n m := by
  refine ⟨fun X => b.1 ⊓ Xᶜ.inf (weight b), fun X Y => ?_⟩
  simp only [compl_inter, inf_union]
  rw [← min_assoc (min b.1 _), min_right_comm b.1, min_self, min_assoc]

private lemma on_top (b : Choices n m) : (build b).val univ = b.1 := by
  simp [build]

private lemma on_coatom (b : Choices n m) (i : Fin n) :
    (build b).val {i}ᶜ = weight b i := by
  have le : weight b i ≤ b.1 := Nat.le_of_lt_succ (b.2 i).isLt
  simp [build, inf_eq_right.mpr le]

private lemma unique (f g : Functions n m) (top : f.val univ = g.val univ)
    (near : ∀ i, f.val {i}ᶜ = g.val {i}ᶜ) : f = g := by
  apply Subtype.ext
  funext X
  suffices ∀ S : Finset (Fin n), f.val Sᶜ = g.val Sᶜ by simpa using this Xᶜ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S _ ih =>
    rw [← singleton_union, compl_union, f.property, g.property, near, ih]

private lemma choices_bijective : Function.Bijective (build (n := n) (m := m)) := by
  constructor
  · rintro ⟨k, u⟩ ⟨l, v⟩ h
    have eq : k = l := by
      simpa only [on_top] using congrArg (fun f : Functions n m => f.val univ) h
    subst l
    suffices u = v by rw [this]
    funext i
    apply Fin.ext
    have e := congrArg (fun f : Functions n m => f.val {i}ᶜ) h
    rw [on_coatom, on_coatom] at e
    exact congrArg (Fin.val (n := m + 1)) e
  · intro f
    have le (i : Fin n) : f.val {i}ᶜ ≤ f.val univ := by
      have h := f.property {i}ᶜ univ
      rw [inter_univ] at h
      exact min_eq_left_iff.mp h.symm
    let b : Choices n m := ⟨f.val univ, fun i =>
      ⟨(f.val {i}ᶜ).val, Nat.lt_succ_of_le (le i)⟩⟩
    exact ⟨b, unique _ _ (on_top b) (on_coatom b)⟩

public theorem count (n m : ℕ) :
    Nat.card (Functions n m) = ∑ k ∈ range (m + 1), (k + 1) ^ n := by
  rw [← Nat.card_congr (Equiv.ofBijective build choices_bijective)]
  unfold Choices
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => (k + 1) ^ n) (m + 1)

public theorem solution :
    Nat.card (Functions 2012 18) = ∑ k ∈ range 19, (k + 1) ^ 2012 :=
  count 2012 18

end Bariz.Turkey.TST2012.P1
