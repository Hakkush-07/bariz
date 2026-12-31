module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Turkey Team Selection Test 2017, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1424407p8019082)

## Restatement

At a gathering of $n$ students, no two have the same age. For each student $A$
there is a student $B$ who shook hands with $A$ but with nobody younger than $A$.
Find all possible positive integers $n$.

## Solution

**Answer.** All even positive integers.

Number the students in increasing order of age. For each student $i$, choose
a student $f(i)$ whose youngest handshake partner was $i$. No two students
can have the same image, so $f$ is a permutation.

Both $i$ and $f(f(i))$ shook hands with $f(i)$. Thus $i\le f(f(i))$.
Summing over $i$ gives equality, since the two sides run through the same
numbers. Hence $f(f(i))=i$ for every $i$. Nobody shook hands with themselves,
so the students form disjoint pairs and $n$ is even.

Conversely, for even $n$ we can pair the students and let each shake hands
only with their partner. $\square$
-/

namespace Bariz.Turkey.TST2017.P4

open Finset

/-- Students are indexed by age, starting with the youngest. -/
@[expose] public def Possible (n : ℕ) : Prop :=
  ∃ H : Fin n → Fin n → Prop, (∀ x, ¬ H x x) ∧ (∀ x y, H x y → H y x) ∧
    ∀ x, ∃ y, H x y ∧ ∀ z, H z y → x ≤ z

private lemma pairs {n : ℕ} (f : Fin n → Fin n) (ne : ∀ i, f i ≠ i)
    (inv : ∀ i, f (f i) = i) : Even n := by
  let p : Equiv.Perm (Fin n) := ⟨f, f, inv, inv⟩
  let q (i : Fin n) : ℕ := if i < f i then 1 else 0
  have one (i : Fin n) : q i + q (p i) = 1 := by
    change q i + q (f i) = 1
    unfold q
    rw [inv]
    have := ne i
    split_ifs <;> omega
  have count := sum_const_nat (s := univ) (fun i _ => one i)
  rw [sum_add_distrib, Equiv.sum_comp p q, card_univ, Fintype.card_fin, Nat.mul_one] at count
  exact ⟨_, count.symm⟩

public theorem solution (n : ℕ) : Possible n ↔ Even n := by
  constructor
  · rintro ⟨H, irr, sym, h⟩
    choose f hf youngest using h
    have inj : Function.Injective f := by
      intro i j e
      exact le_antisymm (youngest i j (e.symm ▸ hf j)) (youngest j i (e ▸ hf i))
    let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    have le (i : Fin n) : i.val ≤ (f (f i)).val :=
      youngest i _ (sym _ _ (hf (f i)))
    have eq : (∑ i : Fin n, i.val) = ∑ i, (f (f i)).val :=
      ((p.trans p).sum_comp Fin.val).symm
    apply pairs f
    · intro i he
      exact irr i (by simpa [he] using hf i)
    · intro i
      exact Fin.ext (((sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq i (mem_univ i)).symm)
  · rintro ⟨m, hm⟩
    refine ⟨fun i j => i.val + j.val + 1 = n, ?_, ?_, ?_⟩
    · intro i
      omega
    · intro i j h
      omega
    · intro i
      refine ⟨⟨n - 1 - i.val, by omega⟩, ?_, ?_⟩
      · simp only
        omega
      · intro j hj
        simp only at hj
        omega

end Bariz.Turkey.TST2017.P4
