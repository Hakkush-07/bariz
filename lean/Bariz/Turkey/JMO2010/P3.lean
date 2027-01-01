module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey Junior Mathematical Olympiad 2010, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419971p2371578)

## Restatement

Each question on an exam is solved by exactly four students. For each pair
of distinct questions, exactly one student solves both. No student solves
every question. What is the greatest possible number of questions?

## Solution

**Answer.** $13$.

Fix a student and a question she missed. Each of her solved questions has
a common solver with the missed one. These common solvers are all different,
since otherwise two questions would have two common solvers. Hence she
solved at most four questions.

Now fix a question. Each of its four solvers solved at most three other
questions, and together they covered every other question. This gives
at most $1+4\cdot3=13$ questions.

Number the students and questions modulo $13$. Let question $i$ be solved
by $i,i+1,i+3,i+9$. The twelve ordered differences of distinct elements
of $\{0,1,3,9\}$ run through all nonzero residues exactly once, so the
construction works. $\square$
-/

namespace Bariz.Turkey.JMO2010.P3

open Finset

@[expose] public def Exam {n : ℕ} (solvers : Fin n → Finset ℕ) : Prop :=
  (∀ i, (solvers i).card = 4) ∧
  (∀ i j, i ≠ j → (solvers i ∩ solvers j).card = 1) ∧
  ∀ s, ∃ i, s ∉ solvers i

private lemma upper {n : ℕ} {f : Fin n → Finset ℕ} (ok : Exam f) : n ≤ 13 := by
  let solved := fun s => univ.filter fun i => s ∈ f i
  have shared (i j) (h : i ≠ j) : (f i ∩ f j).Nonempty :=
    card_pos.mp (by rw [ok.2.1 i j h]; decide)
  have four (s) : (solved s).card ≤ 4 := by
    obtain ⟨x, hx⟩ := ok.2.2 s
    have both (i) (hi : i ∈ solved s) : ∃ t ∈ f x, t ∈ f i := by
      have h : x ≠ i := by rintro rfl; exact hx (mem_filter.mp hi).2
      obtain ⟨t, ht⟩ := shared x i h
      exact ⟨t, mem_inter.mp ht⟩
    choose! g gx gi using both
    rw [← ok.1 x]
    apply card_le_card_of_injOn g (fun i hi => gx i hi)
    intro i hi j hj eq
    by_contra ne
    have ej : g i ∈ f j := eq.symm ▸ gi j hj
    have es := card_le_one_iff.mp (ok.2.1 i j ne).le (mem_inter.mpr ⟨gi i hi, ej⟩)
      (mem_inter.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩)
    exact hx (es ▸ gx i hi)
  obtain ⟨x, _⟩ := ok.2.2 0
  have cover : univ.erase x ⊆ (f x).biUnion (fun s => (solved s).erase x) := by
    intro j hj
    obtain ⟨s, hs⟩ := shared j x (mem_erase.mp hj).1
    exact mem_biUnion.mpr ⟨s, (mem_inter.mp hs).2, mem_erase.mpr
      ⟨(mem_erase.mp hj).1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hs).1⟩⟩⟩
  have h : (univ.erase x).card ≤ ∑ _s ∈ f x, 3 := by
    refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun s hs => ?_))
    rw [card_erase_of_mem (show x ∈ solved s from mem_filter.mpr ⟨mem_univ _, hs⟩)]
    have := four s
    omega
  simp [ok.1] at h
  omega

private def block (i : Fin 13) : Finset ℕ :=
  {i.val, (i.val + 1) % 13, (i.val + 3) % 13, (i.val + 9) % 13}

public theorem solution :
    IsGreatest {n | ∃ f : Fin n → Finset ℕ, Exam f} 13 := by
  refine ⟨⟨block, by decide, ?_, ?_⟩, fun _ ⟨_, ok⟩ => upper ok⟩
  · exact (by decide : ∀ i j : Fin 13, i ≠ j → (block i ∩ block j).card = 1)
  · intro s
    by_cases h : s ∈ block 0
    · have d : ∀ t ∈ block 0, t ∉ block 1 ∨ t ∉ block 2 := by decide
      exact (d s h).elim (fun a => ⟨1, a⟩) (fun b => ⟨2, b⟩)
    · exact ⟨0, h⟩

end Bariz.Turkey.JMO2010.P3
