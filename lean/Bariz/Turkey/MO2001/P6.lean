module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod

/-!
# Turkey Mathematical Olympiad 2001, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434857p2453898)

## Restatement

We wish to color an $n\times n$ board from a palette of $k$ colors so that
for each $i=1,\ldots,n$ the $2n-1$ cells in the union of row $i$ and column
$i$ have pairwise distinct colors.

(a) Prove that this is impossible for $n=2001$ and $k=4001$.

(b) Prove that this is possible for $n=2^m-1$ and $k=2^{m+1}-1$,
where $m$ is a positive integer.

## Solution

(a) Every cell $(i,j)$ off the diagonal uses two distinct indices.
Two cells of the same color cannot share an index, so a color occurs
at most $1000$ times off the diagonal. But
$$
4001\cdot1000<2001\cdot2000,
$$
a contradiction.

(b) Label the indices with the nonzero binary strings of length $m$.
Give all diagonal cells a special color. For $i\ne j$, color $(i,j)$
by the pair consisting of the bitwise exclusive or of their labels
and the truth value of $i<j$. The first component is nonzero, so this
uses at most $1+2(2^m-1)=2^{m+1}-1$ colors.

Given one index and the first component, taking the exclusive or again
recovers the other index. The second component tells us which of the two
indices comes first. Hence the cells in each prescribed union have
distinct colors. $\square$
-/

namespace Bariz.Turkey.MO2001.P6

open Finset

variable {n k m : ℕ} {α : Type}

/-- At each index, the colors of all incident cells are distinct. -/
@[expose] public def Good (f : Fin n × Fin n → α) :=
  ∀ i, Set.InjOn f {p | p.1 = i ∨ p.2 = i}

@[expose] public def Possible (n k : ℕ) :=
  ∃ f : Fin n × Fin n → Fin k, Good f

private lemma twice_card (f : Fin n × Fin n → Fin k) (good : Good f) (a : Fin k) :
    ((univ.offDiag.filter fun p => f p = a).card) * 2 ≤ n := by
  let s := univ.offDiag.filter fun p => f p = a
  let index (x : s × Bool) := if x.2 then x.1.val.1 else x.1.val.2
  have incident (x : s × Bool) : x.1.val.1 = index x ∨ x.1.val.2 = index x := by
    unfold index
    split <;> simp
  have inj : Function.Injective index := by
    rintro ⟨p, b⟩ ⟨q, c⟩ h
    have same : p.val = q.val := by
      apply good (index (p, b)) (incident (p, b))
      · rw [h]
        exact incident (q, c)
      · exact (mem_filter.mp p.property).2.trans (mem_filter.mp q.property).2.symm
    have e : p = q := Subtype.ext same
    subst q
    have ne := (mem_offDiag.mp (mem_filter.mp p.property).1).2.2
    cases b <;> cases c <;> simp [index, ne, ne.symm] at h ⊢
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective index inj

private lemma necessary (h : Possible n k) : n * n - n ≤ k * (n / 2) := by
  obtain ⟨f, good⟩ := h
  have bound (a : Fin k) : (univ.offDiag.filter fun p => f p = a).card ≤ n / 2 := by
    have := twice_card f good a
    omega
  have total := sum_le_sum (s := univ) (fun a _ => bound a)
  rw [sum_card_fiberwise_eq_card_filter] at total
  simpa [offDiag_card] using total

private abbrev Word (m : ℕ) := Fin m → Bool

private abbrev Label (m : ℕ) := {v : Word m // v ≠ fun _ => false}

private abbrev Palette (m : ℕ) := Option (Label m × Bool)

private lemma labels (m) : Fintype.card (Label m) = 2 ^ m - 1 := by
  unfold Label Word
  rw [Fintype.card_subtype_compl (fun v => v = fun _ => false),
    Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma palette (m) : Fintype.card (Palette m) = 2 ^ (m + 1) - 1 := by
  rw [Fintype.card_option, Fintype.card_prod, labels, Fintype.card_bool, pow_succ]
  have := Nat.two_pow_pos m
  omega

private def bits (a b : Label m) : Word m := fun i => a.val i ^^ b.val i

private lemma bits_comm (a b : Label m) : bits a b = bits b a := by
  funext i
  exact Bool.xor_comm _ _

private lemma cancel {a b c : Label m} (h : bits a b = bits a c) : b = c := by
  exact Subtype.ext (funext fun i => Bool.xor_right_inj.mp (congrFun h i))

private lemma nonzero {a b : Label m} (h : a ≠ b) :
    bits a b ≠ (fun _ => false) := by
  intro he
  apply h
  apply cancel (a := a)
  rw [he]
  funext i
  simp [bits]

private def paint (e : Fin n ≃ Label m) (p : Fin n × Fin n) : Palette m :=
  if h : p.1 = p.2 then none
  else some (⟨bits (e p.1) (e p.2), nonzero (e.injective.ne h)⟩, decide (p.1 < p.2))

private lemma data_of_color (e : Fin n ≃ Label m) {i j u v : Fin n}
    (h : paint e (i, j) = paint e (u, v)) :
    bits (e i) (e j) = bits (e u) (e v) ∧ (i < j ↔ u < v) := by
  by_cases h₁ : i = j <;> by_cases h₂ : u = v
  · subst j v
    refine ⟨?_, by simp⟩
    funext a
    simp [bits]
  · simp [paint, h₁, h₂] at h
  · simp [paint, h₁, h₂] at h
  · simpa [paint, h₁, h₂, Subtype.ext_iff] using h

private lemma valid (e : Fin n ≃ Label m) : Good (paint e) := by
  rintro a ⟨i, j⟩ hi ⟨u, v⟩ hu eq
  obtain ⟨same, ord⟩ := data_of_color e eq
  change i = a ∨ j = a at hi
  change u = a ∨ v = a at hu
  rcases hi with rfl | rfl <;> rcases hu with rfl | rfl
  · exact Prod.ext rfl (e.injective (cancel same))
  · rw [bits_comm (e u)] at same
    have := e.injective (cancel same)
    simp only [Prod.mk.injEq]
    omega
  · rw [bits_comm (e i)] at same
    have := e.injective (cancel same)
    simp only [Prod.mk.injEq]
    omega
  · rw [bits_comm (e i), bits_comm (e u)] at same
    exact Prod.ext (e.injective (cancel same)) rfl

private lemma construction (m : ℕ) : Possible (2 ^ m - 1) (2 ^ (m + 1) - 1) := by
  let e := (Fintype.equivFinOfCardEq (labels m)).symm
  let c := Fintype.equivFinOfCardEq (palette m)
  exact ⟨fun p => c (paint e p), fun i p hp q hq h =>
    valid e i hp hq (c.injective h)⟩

public theorem solution : ¬ Possible 2001 4001 ∧
    ∀ m : ℕ, 0 < m → Possible (2 ^ m - 1) (2 ^ (m + 1) - 1) := by
  refine ⟨fun h => ?_, fun m _ => construction m⟩
  have := necessary h
  omega

end Bariz.Turkey.MO2001.P6
