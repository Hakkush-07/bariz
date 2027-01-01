module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Turkey Junior Mathematical Olympiad 1997, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517011p2908449)

## Restatement

Each of $50$ envelopes contains a slip marked $1$ or $-1$. In one
question we can learn the product of the numbers in any three distinct
envelopes. What is the minimum number of questions needed to determine
the product of all $50$ numbers?

## Solution

**Answer.** $18$.

Ask about $16$ disjoint triples. For the last two envelopes $x,y$,
choose two others $a,b$ and ask about $a,b,x$ and $a,b,y$. Multiplying
the $18$ answers gives the desired product.

For the converse, suppose all answers are $1$. Even if the questions
depend on previous answers, this fixes the triples asked about.
Every envelope must occur, or we could change its sign unnoticed.

With at most $17$ triples we therefore have exactly $51$ occurrences,
so one envelope occurs twice and all others occur once. Change the
sign of this repeated envelope and of one other envelope in each of
its two triples. All answers stay the same, but the total product
changes sign. $\square$

## Formalization

We encode signs by their exponents modulo two. For the lower bound
we use the equivalent linear algebra observation that the required
sum must be a linear combination of the sums that were queried.
-/

namespace Bariz.Turkey.JMO1997.P3

open Finset

public abbrev Letter := Fin 50
public abbrev Signs := Letter → ZMod 2
public abbrev Strategy (m : ℕ) :=
  (i : Fin m) → (Fin i.val → ZMod 2) → Finset Letter

public def Answers {m : ℕ} (q : Strategy m) (x : Signs) (a : Fin m → ZMod 2) : Prop :=
  ∀ i, ∑ j ∈ q i (fun t => a (Fin.castLT t (t.isLt.trans i.isLt))), x j = a i

public def Enough (m : ℕ) : Prop :=
  ∃ q : Strategy m, (∀ i h, #(q i h) = 3) ∧
    ∀ x y a, Answers q x a → Answers q y a → ∑ i, x i = ∑ i, y i

private def readSum (s : Finset Letter) : Signs →ₗ[ZMod 2] ZMod 2 :=
  ∑ j ∈ s, LinearMap.proj j

private lemma apply_sum (s : Finset Letter) (x : Signs) : readSum s x = ∑ j ∈ s, x j := by
  simp [readSum, LinearMap.sum_apply]

private lemma lower {m : ℕ} (enough : Enough m) : 18 ≤ m := by
  obtain ⟨q, size, solve⟩ := enough
  let Q (i : Fin m) := q i 0
  have span : (⨅ i, LinearMap.ker (readSum (Q i))) ≤ LinearMap.ker (readSum univ) := by
    intro x hx
    have answers : Answers q x 0 := by
      intro i
      have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i)
      rw [apply_sum] at h
      exact h
    rw [LinearMap.mem_ker, apply_sum]
    simpa using solve x 0 0 answers (by intro i; simp)
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (mem_span_of_iInf_ker_le_ker span)
  have weight (x : Signs) : ∑ i, c i * (∑ j ∈ Q i, x j) = ∑ j, x j := by
    have h := DFunLike.congr_fun eq x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, apply_sum] using h
  let S := univ.filter fun i => c i ≠ 0
  have cover : univ ⊆ S.biUnion Q := by
    intro j _
    by_contra no
    have zero : ∑ i, c i * (∑ k ∈ Q i, if j = k then (1 : ZMod 2) else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases e : c i = 0
      · simp [e]
      have out : j ∉ Q i := fun h => no (mem_biUnion.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, e⟩, h⟩)
      simp [out]
    have h := weight (fun k => if j = k then 1 else 0)
    rw [zero] at h
    simp at h
  have cap := (card_le_card cover).trans
    (card_biUnion_le_card_mul S Q 3 (fun i _ => (size i 0).le))
  have bound := card_le_univ S
  simp only [card_univ, Letter, Fintype.card_fin] at cap bound
  by_contra! small
  have me : m = 17 := by omega
  have full : S = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have one (i) : c i = 1 := by
    have ne := (mem_filter.mp (show i ∈ S by rw [full]; exact mem_univ _)).2
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ ne
  have bad := weight (fun _ => 1)
  simp only [one, one_mul, sum_const, Q, size, card_univ, Letter, Fintype.card_fin, me] at bad
  exact absurd bad (by decide)

private def triples (i : Fin 18) : Finset Letter :=
  if i.val < 16 then {⟨3 * i.val % 50, by omega⟩, ⟨(3 * i.val + 1) % 50, by omega⟩,
    ⟨(3 * i.val + 2) % 50, by omega⟩}
  else {0, 1, if i.val = 16 then 48 else 49}

private lemma odd_use (j : Letter) :
    (↑(#{i | j ∈ triples i}) : ZMod 2) = 1 := by
  fin_cases j <;> decide

private lemma total (x : Signs) :
    ∑ i, ∑ j ∈ triples i, x j = ∑ j, x j := by
  have row (i : Fin 18) :
      ∑ j ∈ triples i, x j = ∑ j, if j ∈ triples i then x j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, odd_use, one_mul]

public theorem solution : IsLeast {m | Enough m} 18 := by
  refine ⟨⟨fun i _ => triples i, ?_, ?_⟩, fun _ h => lower h⟩
  · intro i _
    change #(triples i) = 3
    fin_cases i <;> decide
  · intro x y a hx hy
    rw [← total x, ← total y]
    exact sum_congr rfl fun i _ => (hx i).trans (hy i).symm

end Bariz.Turkey.JMO1997.P3
