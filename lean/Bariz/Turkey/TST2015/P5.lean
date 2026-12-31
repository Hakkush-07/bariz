module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Turkey Team Selection Test 2015, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072724p4670805)

## Restatement

Colour the cells of a $2015\times2015$ board. Whenever two cells of the same
colour lie in one column, no cell of that colour may lie to the right of the
upper one in its row or to the left of the lower one in its row.
What is the smallest possible number of colours?

## Solution

**Answer.** $1008$.

Each cell is either the leftmost of its colour in its row or the topmost
of its colour in its column. Otherwise it would have a cell of the same
colour above it and another to its left. Thus each colour can occur at most
$2\cdot2015$ times. We need at least $\lceil2015/2\rceil=1008$ colours.

Number the rows from top to bottom and the columns from left to right,
starting at $0$. In cell $(i,j)$ write the least nonnegative residue of
$j-i$ modulo $2016$. Give the numbers $2t$ and $2t+1$ the same colour.

If two cells in a column have the same colour, the upper one must have
the odd number and the lower one the even number. Indeed, the numbers
decrease by one down a column, and the board is too short to go the other
way around the cycle. Across a row they increase by one. Thus the other
cell of this colour, if present, is to the left of the upper one and to
the right of the lower one. The same argument gives $n+1$ colours for a
square board of side $2n+1$, using residues modulo $2n+2$. $\square$
-/

namespace Bariz.Turkey.TST2015.P5

public abbrev Index (n : ℕ) := Fin (2 * n + 1)

variable {n : ℕ}

@[expose] public def Valid {k : ℕ} (f : Index n → Index n → Fin k) : Prop :=
  ∀ i j c, i < j → f i c = f j c →
    (∀ d, c < d → f i c ≠ f i d) ∧ (∀ d, d < c → f j c ≠ f j d)

private lemma lower {k : ℕ} {f : Index n → Index n → Fin k} (h : Valid f) :
    n + 1 ≤ k := by
  classical
  let first (i j : Index n) := ∀ d, d < j → f i j ≠ f i d
  have top (i j : Index n) (e : ¬first i j) : ∀ a, a < i → f a j ≠ f i j :=
    fun a lt eq => e (h a i j lt eq).2
  let mark (p : Index n × Index n) : (Index n ⊕ Index n) × Fin k :=
    (if first p.1 p.2 then .inl p.1 else .inr p.2, f p.1 p.2)
  have inj : Function.Injective mark := by
    rintro ⟨i,j⟩ ⟨a,b⟩ eq
    simp only [mark, Prod.mk.injEq] at eq
    obtain ⟨line, same⟩ := eq
    split_ifs at line with x y y
    · obtain rfl := Sum.inl.inj line
      rcases lt_trichotomy j b with lt | rfl | gt
      · exact (y j lt same.symm).elim
      · rfl
      · exact (x b gt same).elim
    · obtain rfl := Sum.inr.inj line
      rcases lt_trichotomy i a with lt | rfl | gt
      · exact (top a j y i lt same).elim
      · rfl
      · exact (top i j x a gt same.symm).elim
  have le := Fintype.card_le_of_injective mark inj
  simp only [Index, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at le
  rw [Nat.add_mul _ _ k, ← Nat.mul_add _ k k] at le
  have := Nat.le_of_mul_le_mul_left le (by omega)
  omega

private def residue (i j : Index n) :=
  if i.val ≤ j.val then j.val - i.val else j.val + (2 * n + 2) - i.val

private def paint (i j : Index n) : Fin (n + 1) :=
  ⟨residue i j / 2, by unfold residue; split <;> omega⟩

private lemma vertical (i j c : Index n) (lt : i < j) (eq : paint i c = paint j c) :
    residue i c = residue j c + 1 := by
  have e : residue i c / 2 = residue j c / 2 := congrArg Fin.val eq
  have l : i.val < j.val := lt
  unfold residue at e ⊢
  split_ifs at e ⊢ <;> omega

private lemma horizontal (i c d : Index n) (lt : c < d) (eq : paint i c = paint i d) :
    residue i d = residue i c + 1 := by
  have e : residue i c / 2 = residue i d / 2 := congrArg Fin.val eq
  have l : c.val < d.val := lt
  unfold residue at e ⊢
  split_ifs at e ⊢ <;> omega

private lemma valid (n : ℕ) : Valid (paint (n := n)) := by
  intro i j c lt eq
  have step := vertical i j c lt eq
  have e : residue i c / 2 = residue j c / 2 := congrArg Fin.val eq
  constructor
  · intro d cd bad
    have row := horizontal i c d cd bad
    have h : residue i c / 2 = residue i d / 2 := congrArg Fin.val bad
    omega
  · intro d dc bad
    have row := horizontal j d c dc bad.symm
    have h : residue j c / 2 = residue j d / 2 := congrArg Fin.val bad
    omega

public theorem minimum (n : ℕ) :
    (∃ f : Index n → Index n → Fin (n + 1), Valid f) ∧
      ∀ k, ∀ f : Index n → Index n → Fin k, Valid f → n + 1 ≤ k :=
  ⟨⟨paint, valid n⟩, fun _ _ h => lower h⟩

public theorem solution :
    (∃ f : Fin 2015 → Fin 2015 → Fin 1008, Valid (n := 1007) f) ∧
      ∀ k, ∀ f : Fin 2015 → Fin 2015 → Fin k, Valid (n := 1007) f → 1008 ≤ k :=
  minimum 1007

end Bariz.Turkey.TST2015.P5
