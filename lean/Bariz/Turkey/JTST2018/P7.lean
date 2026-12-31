module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Turkey JBMO Team Selection Test 2018, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2043831p14473473)

## Restatement

In a school chess tournament, every pair of students plays exactly one game.
Each girl wins at least $21$ games against boys and each boy wins at least $12$ games
against girls. What is the least possible number of students?

## Solution

**Answer.** $65$.

Let there be $b$ boys and $g$ girls. Counting wins in the games between boys and
girls gives
$$
12b+21g\le bg,\qquad (b-21)(g-12)\ge252.
$$
Both factors are positive. If $b+g\le64$, their sum is at most $31$, so their
product is at most $31^2/4<252$, a contradiction.

Divide $35$ boys into five groups of seven and $30$ girls into five groups of six.
Number the groups of each kind cyclically modulo $5$. Let the boys in group $i$
beat the girls in groups $i$ and $i+1$ and lose to the other girls. Each boy wins
$2\cdot6=12$ games against girls and each girl wins $3\cdot7=21$ games against boys.
The remaining games can be played arbitrarily. $\square$
-/

namespace Bariz.Turkey.JTST2018.P7

open Finset

/-- Only games between boys and girls matter. Two zeros represent a draw. -/
@[expose] public def Possible (n : ℕ) : Prop :=
  ∃ (B G : Type) (_ : Fintype B) (_ : Fintype G) (b g : B → G → ℕ),
    0 < n ∧ Fintype.card B + Fintype.card G = n ∧
    (∀ i j, b i j + g i j ≤ 1) ∧
    (∀ i, 12 ≤ ∑ j, b i j) ∧ (∀ j, 21 ≤ ∑ i, g i j)

private lemma lower {n : ℕ} (h : Possible n) : 65 ≤ n := by
  obtain ⟨B, G, _, _, b, g, pos, rfl, game, boys, girls⟩ := h
  have bb := sum_le_sum (s := univ) (fun i _ => boys i)
  have gg := sum_le_sum (s := univ) (fun j _ => girls j)
  have count := add_le_add bb gg
  rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset B)), ← sum_add_distrib]
    at count
  have upper := count.trans (sum_le_sum fun i _ =>
    (sum_add_distrib (s := univ) (f := b i) (g := g i)).symm.le.trans
      (sum_le_sum fun j _ => game i j))
  simp only [sum_const, Nat.nsmul_eq_mul, card_univ, mul_one] at upper
  have hb : 21 ≤ Fintype.card B := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (Fintype.card G) (show Fintype.card B ≤ 20 by omega)]
  have hg : 12 ≤ Fintype.card G := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (Fintype.card B) (show Fintype.card G ≤ 11 by omega)]
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hg
  rw [hu, hv] at upper ⊢
  by_contra! h
  have s : u + v ≤ 31 := by omega
  have d := Nat.mul_le_mul s s
  zify at upper d
  nlinarith only [upper, d, sq_nonneg ((u : ℤ) - v)]

private lemma construction : Possible 65 := by
  let b (i : Fin 5 × Fin 7) (j : Fin 5 × Fin 6) : ℕ :=
    if j.1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0
  let g (i : Fin 5 × Fin 7) (j : Fin 5 × Fin 6) : ℕ := 1 - b i j
  refine ⟨_, _, inferInstance, inferInstance, b, g, by decide, by simp, ?_, ?_, ?_⟩
  · intro i j
    unfold g b
    split <;> decide
  · rintro ⟨i, _⟩
    rw [Fintype.sum_prod_type]
    change 12 ≤ ∑ j : Fin 5, ∑ _ : Fin 6, if j = i ∨ j = i + 1 then 1 else 0
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    decide +revert
  · rintro ⟨j, _⟩
    rw [Fintype.sum_prod_type]
    change 21 ≤ ∑ i : Fin 5, ∑ _ : Fin 7, (1 - if j = i ∨ j = i + 1 then 1 else 0)
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    decide +revert

public theorem solution : Possible 65 ∧ ∀ n, Possible n → 65 ≤ n :=
  ⟨construction, fun _ h => lower h⟩

end Bariz.Turkey.JTST2018.P7
