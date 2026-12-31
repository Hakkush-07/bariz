module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2021, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2571254p22074106)

## Restatement

An ordered tuple of integers $(a_1,\ldots,a_n)$ is lucky if both
$$
a_1,a_2,\ldots,a_n\qquad\text{and}\qquad
a_1,a_2-a_1,\ldots,a_n-a_{n-1}
$$
are complete residue systems modulo $n$. For which positive integers
$n$ does a lucky tuple exist?

## Solution

**Answer.** $n=1$ and all even $n$.

Put $a_0=0$. One of the differences $a_i-a_{i-1}$ must be $0$ modulo
$n$. As the entries are distinct modulo $n$, this can happen only for
$i=1$. Hence $a_1\equiv0\pmod n$. On the other hand, summing the
differences gives
$$
a_n\equiv 0+1+\cdots+(n-1)=\frac{n(n-1)}2\pmod n.
$$
If $n$ is odd, then $a_n\equiv0\equiv a_1\pmod n$, so $n=1$.
In this case $(0)$ works.

For $n=2m$, take $a_{2j-1}=j-1$ and $a_{2j}=n-j$ for $1\le j\le m$.
These run through all residues. The corresponding differences are
$2j-2$ and $-(2j-1)$ modulo $n$, giving all even and all odd residues,
respectively. $\square$
-/

namespace Bariz.Turkey.JTST2021.P6

open Finset

/-- Use the representatives from 0 to n−1 in both lists. -/
@[expose] public def Complete (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < n, f i < n) ∧ ∀ i < n, ∀ j < n, f i = f j → i = j

/-- Starting at a₀ = 0, step i records aᵢ₊₁ − aᵢ modulo n. -/
@[expose] public def Lucky (n : ℕ) (a d : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ Complete n (fun i => a (i+1)) ∧ Complete n d ∧
    ∀ i < n, (a i + d i) % n = a (i+1)

variable {n : ℕ} {a d : ℕ → ℕ}

private lemma all_residues (h : Complete n d) : (range n).image d = range n := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (h.1 _ (mem_range.mp hi))
  · rw [card_image_of_injOn]
    exact fun i hi j hj => h.2 i (mem_range.mp hi) j (mem_range.mp hj)

private lemma odd_case (hn : n % 2 = 1) (h : Lucky n a d) : n = 1 := by
  obtain ⟨zero, entries, diffs, step⟩ := h
  have pos : 0 < n := by omega
  have all := all_residues diffs
  have mem : 0 ∈ (range n).image d := all.symm ▸ mem_range.mpr pos
  obtain ⟨i, hi, hi0⟩ := mem_image.mp mem
  replace hi := mem_range.mp hi
  have first := step i hi
  rw [hi0, add_zero] at first
  have a1 : a 1 = 0 := by
    cases i with
    | zero => simpa [zero] using first.symm
    | succ j =>
      have hj : j < n := by omega
      rw [Nat.mod_eq_of_lt (entries.1 _ hj)] at first
      have := entries.2 j hj (j+1) hi first
      omega
  have telescope (k : ℕ) (hk : k ≤ n) : (∑ j ∈ range k, d j) % n = a k := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [sum_range_succ, ← Nat.mod_add_mod, ih (by omega), step k hk]
  have last := telescope n le_rfl
  have eq : (∑ j ∈ range n, d j) = n * (n / 2) := by
    have inj : Set.InjOn d ↑(range n) :=
      fun i hi j hj => diffs.2 i (mem_range.mp hi) j (mem_range.mp hj)
    rw [← sum_image (f := fun i : ℕ => i) inj, all]
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [sum_range_id_mul_two, Nat.mul_assoc, show n / 2 * 2 = n - 1 by omega]
  rw [eq, Nat.mul_mod_right] at last
  have same : a (0+1) = a (n-1+1) := by rw [Nat.sub_add_cancel pos, a1, last]
  have := entries.2 0 pos (n-1) (by omega) same
  omega

private def entry (n i : ℕ) : ℕ :=
  if i = 0 then 0 else if i % 2 = 1 then i / 2 else n - i / 2

private def diff (n i : ℕ) : ℕ := if i % 2 = 0 then i else n - i

private lemma even_case (even : n % 2 = 0) : Lucky n (entry n) (diff n) := by
  refine ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [entry]
    split_ifs <;> omega
  · intro i hi j hj eq
    simp only [entry] at eq
    split_ifs at eq <;> first | contradiction | omega
  · intro i hi
    unfold diff
    split <;> omega
  · intro i hi j hj eq
    unfold diff at eq
    split_ifs at eq <;> omega
  · intro i hi
    by_cases iz : i = 0
    · simp [iz, entry, diff]
    by_cases ie : i % 2 = 0
    · have eq : entry n i + diff n i = entry n (i+1) + n := by
        simp only [entry, diff]
        split_ifs <;> first | contradiction | omega
      rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt]
      unfold entry
      split_ifs <;> omega
    · have eq : entry n i + diff n i = entry n (i+1) := by
        simp only [entry, diff]
        split_ifs <;> first | contradiction | omega
      rw [eq, Nat.mod_eq_of_lt]
      unfold entry
      split_ifs <;> omega

public theorem solution (hn : 0 < n) : (∃ a d, Lucky n a d) ↔ n = 1 ∨ n % 2 = 0 := by
  constructor
  · rintro ⟨a, d, h⟩
    by_cases he : n % 2 = 0
    · exact Or.inr he
    · exact Or.inl (odd_case (by omega) h)
  · rintro (rfl | he)
    · exact ⟨fun _ => 0, fun _ => 0, by simp [Lucky, Complete]⟩
    · exact ⟨_, _, even_case he⟩

end Bariz.Turkey.JTST2021.P6
