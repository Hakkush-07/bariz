module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2024, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3463943p33476783)

## Restatement

Let $n\ge 3$ be an integer. Assign a real number to each edge of the
complete graph $K_n$.
In every triangle, two numbers must be equal and the third strictly larger.
The weight of a vertex is the sum of the numbers on its incident edges.
All vertices must have equal weight. Find all possible values of $n$.

## Solution

**Answer.** All even $n\ge4$.

Write $w(AB)$ for the label of edge $AB$. At each vertex $A$, choose a neighbor
$B$ maximizing $w(AB)$. For any third vertex $C$, the triangle rule gives
$w(BC)=w(AC)$ if $w(AC)<w(AB)$, and $w(BC)>w(AC)$ if $w(AC)=w(AB)$.

After removing the common edge $AB$ from the sums at $A$ and $B$, the sums
are still equal. Thus $w(BC) \ge w(AC)$ must be an equality for every $C$.
It follows that $w(AB)>w(BC)$ for every third vertex $C$. So $B$ must choose
$A$ in return, pairing up all the vertices.

For the converse, start with two vertices joined by an edge labeled $0$.
Given a nonnegative labeling on $n$ vertices of common weight $T$, add $1$
to each old label. Add two new vertices, join them to the old ones with zeros,
and label the edge between them $T+n-1$. Every vertex now has weight $T+n-1$.
Every new triangle has two zeros and one positive label. $\square$
-/

open Finset

namespace Bariz.Turkey.MO2024.P1

/-- Symmetry gives a single label per undirected edge. Diagonal values are ignored. -/
public structure Valid {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) : Prop where
  symm : ∀ a b, w a b = w b a
  triangle : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    (w a c = w b c ∧ w a c < w a b) ∨
    (w a b = w b c ∧ w a b < w a c) ∨
    (w a b = w a c ∧ w a b < w b c)
  balanced : ∃ T, ∀ a, ∑ b ∈ univ.erase a, w a b = T

variable {n : ℕ} {w : Fin n → Fin n → ℝ}

/-- If $A$ chooses $B$, then $A$ is the unique best choice for $B$. -/
lemma mutual_choice (hw : Valid w) {a b : Fin n} (hba : b ≠ a)
    (hmax : ∀ c ≠ a, w a c ≤ w a b) (c : Fin n) (hcb : c ≠ b) (hca : c ≠ a) :
    w b c < w b a := by
  let others := (univ.erase a).erase b
  have compare (z) (hz : z ∈ others) :
      (w a z = w b z ∧ w a z < w a b) ∨ w a z < w b z := by
    simp only [others, mem_erase, mem_univ, and_true] at hz
    rcases hw.triangle a b z hba.symm hz.2.symm hz.1.symm with h | h | h
    · exact .inl h
    · exact ((hmax z hz.2).not_gt h.2).elim
    · exact .inr (h.1 ▸ h.2)
  have le : ∀ z ∈ others, w a z ≤ w b z := fun z hz =>
    (compare z hz).elim (fun h => h.1.le) LT.lt.le
  obtain ⟨_, weight⟩ := hw.balanced
  have sums : ∑ z ∈ others, w a z = ∑ z ∈ others, w b z := by
    unfold others
    rw [sum_erase_eq_sub (by simp [hba]), weight, erase_right_comm,
      sum_erase_eq_sub (by simp [hba.symm]), weight, hw.symm a b]
  have hc : c ∈ others := by simp [others, hca, hcb]
  have eq := (sum_eq_sum_iff_of_le le).mp sums c hc
  rw [hw.symm b a, ← eq]
  exact ((compare c hc).resolve_right eq.not_lt).2

lemma even_of_valid (hn : 3 ≤ n) (hw : Valid w) : Even n := by
  have best (a : Fin n) : ∃ b, b ≠ a ∧ ∀ c ≠ a, w a c ≤ w a b := by
    have nonempty : (univ.erase a).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      omega
    simpa using exists_max_image _ (w a) nonempty
  choose mate different heaviest using best
  have paired : Function.Involutive mate := by
    intro a
    by_contra h
    exact (mutual_choice hw (different a) (heaviest a) _ (different _) h).not_ge
      (heaviest (mate a) a (different a).symm)
  -- The mate map pairs the smaller endpoint of each pair with the larger one.
  let first := fun a => a < mate a
  have same : #{a | first a} = #{a | ¬first a} := by
    apply card_equiv (paired.toPerm mate)
    intro a
    simp only [mem_filter, mem_univ, true_and, first]
    change a < mate a ↔ ¬mate a < mate (mate a)
    rw [paired a, not_lt, lt_iff_le_and_ne]
    simp [(different a).symm]
  have count := card_filter_add_card_filter_not (s := univ) first
  rw [← same, card_univ, Fintype.card_fin] at count
  exact ⟨_, count.symm⟩

/-- Raise the old labels by one, attach a new pair with label $t$, and use zero in between. -/
noncomputable def addPair (w : Fin n → Fin n → ℝ) (t : ℝ) :
    Fin n ⊕ Fin 2 → Fin n ⊕ Fin 2 → ℝ
  | .inl a, .inl b => w a b + 1
  | .inr _, .inr _ => t
  | _, _ => 0

def Constructible (n : ℕ) : Prop :=
  ∃ w : Fin n → Fin n → ℝ, Valid w ∧ ∀ a b, 0 ≤ w a b

/-- A labeling on any set of $n$ vertices can be numbered from $0$ to $n-1$. -/
lemma relabel {V : Type} [Fintype V] [DecidableEq V] (e : Fin n ≃ V) {f : V → V → ℝ}
    (hf : Valid f) (nonneg : ∀ a b, 0 ≤ f a b) : Constructible n := by
  refine ⟨fun a b => f (e a) (e b), ⟨fun _ _ => hf.symm _ _, ?_, ?_⟩, fun _ _ => nonneg _ _⟩
  · exact fun a b c hab hac hbc => hf.triangle _ _ _
      (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
  · obtain ⟨T, weight⟩ := hf.balanced
    refine ⟨T, fun a => ?_⟩
    rw [← weight (e a)]
    exact sum_equiv e (by simp) (fun _ _ => rfl)

lemma add_two (hn : 2 ≤ n) (h : Constructible n) : Constructible (n + 2) := by
  obtain ⟨w, hw, nonneg⟩ := h
  obtain ⟨T, weight⟩ := hw.balanced
  have hT : 0 ≤ T := by
    rw [← weight ⟨0, by omega⟩]
    exact sum_nonneg fun b _ => nonneg _ b
  let t := T + n - 1
  have ht : 0 < t := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold t
    linarith
  have pos (a b) : 0 < w a b + 1 := add_pos_of_nonneg_of_pos (nonneg a b) one_pos
  have valid : Valid (addPair w t) := by
    constructor
    · rintro (a | a) (b | b) <;> simp [addPair, hw.symm]
    · rintro (a | a) (b | b) (c | c) hab hac hbc
      · simp only [ne_eq, Sum.inl.injEq] at hab hac hbc
        simpa [addPair] using hw.triangle a b c hab hac hbc
      all_goals simp [addPair, pos, ht]
      -- Three distinct vertices cannot all belong to the new pair.
      simp only [ne_eq, Sum.inr.injEq] at hab hac hbc
      omega
    · use t
      rintro (a | a)
      · have ha := weight a
        rw [sum_erase_eq_sub (mem_univ a)] at ha
        simp [sum_erase_eq_sub, Fintype.sum_sum_type, addPair, sum_add_distrib, t]
        linarith
      · simp [sum_erase_eq_sub, Fintype.sum_sum_type, addPair, two_mul]
  -- Number the old vertices first and the new pair last.
  apply relabel finSumFinEquiv.symm valid
  rintro (a | a) (b | b) <;> simp [addPair, ht.le, (pos _ _).le]

/-- For $n \ge 3$, a labeling exists exactly when $n$ is even. -/
public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    (∃ w : Fin n → Fin n → ℝ, Valid w) ↔ Even n := by
  constructor
  · rintro ⟨w, hw⟩
    exact even_of_valid hn hw
  · have build (k : ℕ) : Constructible (2 * k + 2) := by
      induction k with
      | zero =>
        refine ⟨fun _ _ => 0, ⟨fun _ _ => rfl, ?_, 0, by simp⟩, fun _ _ => le_rfl⟩
        intro a b c hab hac hbc
        omega
      | succ k ih =>
        rw [Nat.mul_succ]
        exact add_two (by omega) ih
    rintro ⟨k, rfl⟩
    obtain ⟨w, hw, _⟩ := show Constructible (k + k) by
      rw [show k + k = 2 * (k - 1) + 2 by omega]
      exact build _
    exact ⟨w, hw⟩

end Bariz.Turkey.MO2024.P1
