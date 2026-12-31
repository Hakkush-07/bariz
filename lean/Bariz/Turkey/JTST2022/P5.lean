module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Turkey JBMO Team Selection Test 2022, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802498p24693155)

## Restatement

Each of $n$ students writes one of the numbers $1,2,3$ on each of $29$ boards.
Any two students disagree on some board, and any three agree on some board.
Find the largest possible value of $n$.

## Solution

**Answer.** $3^{28}$.

More generally, let there be $m+1$ boards, where $m\ge1$. Fix the first
entry to be $1$ and take all $3^m$ choices for the remaining entries.
Clearly this works.

Now suppose there are at least three students. Any two must agree on
some board, since we can take a third student and apply the hypothesis.
Working modulo $3$, subtract each student's first entry from all their
other entries. If two students now have the same $m$ entries, their
original answers differed by a constant. Since they agreed somewhere,
the constant is zero, a contradiction. This gives the bound $3^m$.
For at most two students the bound is immediate. $\square$
-/

namespace Bariz.Turkey.JTST2022.P5

open Finset

/-- Regard the three possible entries as residues modulo 3. -/
@[expose] public def Possible (b n : ℕ) : Prop :=
  ∃ w : Fin n → Fin b → Fin 3, Function.Injective w ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ t, w i t = w j t ∧ w j t = w k t

private lemma upper {m n : ℕ} (hm : 0 < m) (h : Possible (m + 1) n) : n ≤ 3 ^ m := by
  obtain ⟨w, inj, agree⟩ := h
  rcases le_or_gt n 2 with few | many
  · exact few.trans ((by decide : 2 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by decide) hm))
  let code (i : Fin n) (t : Fin m) := w i t.succ - w i 0
  have codes : Function.Injective code := by
    intro i j eq
    by_contra ne
    obtain ⟨k, hk, kj⟩ := exists_mem_ne (s := univ.erase i) (by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega) j
    obtain ⟨t, e, _⟩ := agree i j k ne (mem_erase.mp hk).1.symm kj.symm
    have same (u : Fin (m + 1)) : w i u - w i 0 = w j u - w j 0 := by
      cases u using Fin.cases with
      | zero => simp
      | succ u => exact congrFun eq u
    have start := same t
    rw [e, sub_right_inj] at start
    apply ne
    apply inj
    funext u
    have hu := same u
    rwa [start, sub_left_inj] at hu
  simpa only [Fintype.card_fin, Fintype.card_pi_const] using
    Fintype.card_le_of_injective code codes

public theorem maximum (m : ℕ) (hm : 0 < m) :
    IsGreatest {n | Possible (m + 1) n} (3 ^ m) := by
  refine ⟨?_, fun _ => upper hm⟩
  let e : (Fin m → Fin 3) ≃ Fin (3 ^ m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_pi_const, Fintype.card_fin])
  let w (i : Fin (3 ^ m)) : Fin (m + 1) → Fin 3 := Fin.cons 1 (e.symm i)
  refine ⟨w, ?_, fun _ _ _ _ _ _ => ⟨0, by simp [w]⟩⟩
  intro i j h
  apply e.symm.injective
  funext t
  simpa [w] using congrFun h t.succ

public theorem solution : IsGreatest {n | Possible 29 n} (3 ^ 28) :=
  maximum 28 (by decide)

end Bariz.Turkey.JTST2022.P5
