module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Turkey EGMO Team Selection Test 2016, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1248644p6419903)

## Restatement

Let $A$ and $B$ be disjoint sets of $k$ and $2016$ vertices, respectively.
Each vertex carries four numbers, one in each of the colours red, green, blue
and black. For each vertex in $A$, choose a colour and join that vertex to
every vertex in $B$ with a larger number of the chosen colour.

If no two vertices of $B$ have the same set of neighbours in $A$, find the
least possible value of $k$.

## Solution

**Answer.** $23$.

Suppose $k_i$ vertices choose colour $i$. Order these vertices by their
numbers of that colour. The neighbours of a vertex in $B$ among them form
an initial segment, so there are at most $k_i+1$ possibilities. Thus
$$
2016\le (k_1+1)(k_2+1)(k_3+1)(k_4+1)
\le\left(\frac{k+4}{4}\right)^4.
$$
For $k\le22$ this is impossible.

Take $5,6,6,6$ vertices of the four colours. For each colour $i$, give its
vertices the numbers $0,1,\ldots,k_i-1$ in that colour. Assign distinct
quadruples to the vertices of $B$, with the $i$th entry chosen from
$0,1,\ldots,k_i$. There are $6\cdot7^3=2058$ choices, and the $i$th entry is
exactly the number of neighbours of colour $i$. $\square$
-/

namespace Bariz.Turkey.GTST2016.P2

open Finset

public abbrev Colour := Fin 4
public abbrev B := Fin 2016

/-- Only the entry of the chosen colour on the A side affects an edge. -/
@[expose] public def Possible (k : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (c : A → Colour) (a : A → ℝ) (b : B → Colour → ℝ),
    Fintype.card A = k ∧ ∀ x y, (∀ i, a i < b x (c i) ↔ a i < b y (c i)) → x = y

private lemma bound (a b c d : ℕ) (h : a + b + c + d ≤ 26) :
    a * b * c * d < 2016 := by
  have ab : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have cd : 4 * (c * d) ≤ (c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((c : ℤ) - d)]
  have ac : (a + b) * (c + d) ≤ 169 := by
    have sq := Nat.mul_le_mul h h
    zify at sq ⊢
    nlinarith [sq_nonneg ((a : ℤ) + b - (c + d))]
  nlinarith only [Nat.mul_le_mul ab cd, Nat.mul_le_mul ac ac]

private lemma lower {k : ℕ} (h : Possible k) : 23 ≤ k := by
  classical
  obtain ⟨A, _, c, a, b, size, distinct⟩ := h
  let group (j : Colour) := univ.filter fun i => c i = j
  let d (j) := (group j).card
  let part (x : B) (j : Colour) := (group j).filter fun i => a i < b x j
  let rank (x : B) (j : Colour) : Fin (d j + 1) :=
    ⟨(part x j).card, Nat.lt_succ_of_le (card_filter_le ..)⟩
  have inj : Function.Injective rank := by
    intro x y he
    have eq (j : Colour) : part x j = part y j := by
      have hc : (part x j).card = (part y j).card := congrArg Fin.val (congrFun he j)
      have mono (u v : B) (le : b u j ≤ b v j) : part u j ⊆ part v j := by
        intro i hi
        simp only [part, mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.trans_le le⟩
      rcases le_total (b x j) (b y j) with le | le
      · exact eq_of_subset_of_card_le (mono x y le) hc.ge
      · exact (eq_of_subset_of_card_le (mono y x le) hc.le).symm
    apply distinct
    intro i
    have e : i ∈ part x (c i) ↔ i ∈ part y (c i) := by rw [eq]
    simpa [part, group] using e
  have cap := Fintype.card_le_of_injective rank inj
  simp only [B, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_four] at cap
  have total : ∑ j, d j = k := by
    simpa [d, group, size] using sum_card_fiberwise_eq_card_filter univ univ c
  rw [Fin.sum_univ_four] at total
  by_contra! small
  exact (bound (d 0 + 1) (d 1 + 1) (d 2 + 1) (d 3 + 1) (by omega)).not_ge cap

private def width (j : Colour) : ℕ := if j = 0 then 5 else 6

private lemma exists_board : Possible 23 := by
  let A := Σ j : Colour, Fin (width j)
  let Code := (j : Colour) → Fin (width j + 1)
  have enough : Fintype.card B ≤ Fintype.card Code := by
    rw [Fintype.card_pi, Fin.prod_univ_four]
    simp [B, width]
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨A, inferInstance, Sigma.fst, fun i => (i.2.val : ℝ), fun x j => ((w x j).val : ℝ),
    ?_, ?_⟩
  · rw [Fintype.card_sigma, Fin.sum_univ_four]
    simp [width]
  · intro x y h
    apply w.injective
    funext j
    have test (t : ℕ) (ht : t < width j) :
        t < (w x j).val ↔ t < (w y j).val := by
      simpa using h ⟨j, ⟨t, ht⟩⟩
    apply Fin.ext
    rcases lt_trichotomy (w x j).val (w y j).val with lt | eq | lt
    · exact False.elim ((lt_irrefl _) ((test _ (by omega)).mpr lt))
    · exact eq
    · exact False.elim ((lt_irrefl _) ((test _ (by omega)).mp lt))

public theorem solution : Possible 23 ∧ ∀ k, Possible k → 23 ≤ k :=
  ⟨exists_board, fun _ h => lower h⟩

end Bariz.Turkey.GTST2016.P2
