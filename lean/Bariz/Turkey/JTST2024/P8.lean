module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Powerset

/-!
# Turkey JBMO Team Selection Test 2024, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3319012p30687895)

## Restatement

There are $207$ boxes numbered $1$ through $207$. Aslı puts a red ball in
each of $100$ boxes and a white ball in each remaining box. Zehra writes
down $N$ pairs $(i,j)$ with $1\le i\le j\le207$. For each pair, Aslı
then tells her whether the balls in boxes $i$ and $j$ have the same color.
Find the least $N$ for which Zehra can always determine the color of
every ball.

## Solution

**Answer.** $205$.

More generally, for $m$ red balls among $n+2$ boxes, where $2m\le n\le3m$,
the answer is $n$.

Compare the first box to the next $n$ boxes. Among these $n+1$ boxes white
is in the majority, so we can tell which group is white. The number of red
balls determines the color of the last box.

Suppose fewer than $n$ pairs are written. Temporarily allow any number of
red balls and record the answers together with the parity of the number of
red balls. There are at most $2^n$ different records for $2^{n+2}$ colorings,
so we can find three distinct colorings with the same record.

Each pair of these colorings differs in an even number of boxes. Counting
over the three pairs, a box contributes at most twice. Thus some pair differs
in at most $2m$ boxes, since otherwise the sum would be at least
$3(2m+2)>2(n+2)$.

Let $S$ be the set of $2k$ boxes in which this pair differs. No comparison
joins $S$ to its complement, since the answers agree. Color $k$ boxes in
$S$ and $m-k$ outside $S$ red, and the others white. This is possible since
$n+2-2k\ge m-k$. Reversing all colors in $S$ gives another valid coloring
with exactly the same answers. $\square$
-/

namespace Bariz.Turkey.JTST2024.P8

open Finset

variable {n m N : ℕ}

public abbrev Questions (n N : ℕ) := Fin N → Fin (n + 2) × Fin (n + 2)
public abbrev Coloring (n : ℕ) := Finset (Fin (n + 2))

/-- The coloring lists the red boxes. Questions are fixed before the answers arrive. -/
@[expose] public def answers (Q : Questions n N) (A : Coloring n) (i : Fin N) : Bool :=
  decide ((Q i).1 ∈ A ↔ (Q i).2 ∈ A)

@[expose] public def Possible (n m N : ℕ) : Prop :=
  ∃ Q : Questions n N, (∀ i, (Q i).1 ≤ (Q i).2) ∧
    ∀ A B : Coloring n, A.card = m → B.card = m → answers Q A = answers Q B → A = B

/-- A comparison gives the same answer precisely when both or neither of its ends change. -/
lemma same_answers (Q : Questions n N) (A B : Coloring n) :
    answers Q A = answers Q B ↔
    ∀ i, (Q i).1 ∈ symmDiff A B ↔ (Q i).2 ∈ symmDiff A B := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [answers, decide_eq_decide, mem_symmDiff]
  tauto

lemma count_changes (A B : Coloring n) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint (disjoint_of_subset_right sdiff_subset
    sdiff_disjoint)]
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm] at h
  have := card_sdiff_add_card_inter A B
  omega

/-- A star on all but the last box suffices. -/
lemma star (lo : 2 * m ≤ n) : Possible n m n := by
  let Q : Questions n n := fun i => (0, ⟨i.val + 1, by omega⟩)
  refine ⟨Q, fun _ => Fin.zero_le _, ?_⟩
  intro A B ha hb h
  let S := symmDiff A B
  have agree := (same_answers Q A B).mp h
  have connected (i : Fin (n + 2)) (hi : i.val ≤ n) : 0 ∈ S ↔ i ∈ S := by
    by_cases z : i.val = 0
    · rw [show i = 0 from Fin.ext z]
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have e : (Q j).2 = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
      rw [← e]
      exact agree j
  have cnt : S.card + 2 * (A ∩ B).card = A.card + B.card := count_changes A B
  have zero : 0 ∉ S := by
    intro inS
    let f : Fin (n + 1) → Fin (n + 2) := Fin.castSucc
    have bound := card_le_card_of_injOn (s := univ) (t := S) f
      (fun i _ => (connected (f i) (Nat.le_of_lt_succ i.isLt)).mp inS)
      (fun _ _ _ _ e => Fin.ext (congrArg (fun j : Fin (n + 2) => j.val) e))
    rw [card_univ, Fintype.card_fin] at bound
    omega
  have last (i : Fin (n + 2)) (hi : i ∈ S) : i.val = n + 1 := by
    have : ¬i.val ≤ n := fun hle => zero ((connected i hle).mpr hi)
    omega
  have one : S.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    Fin.ext ((last i hi).trans (last j hj).symm)
  exact Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (show S.card = 0 by omega))

/-- Split a nonempty even set of changed boxes into two equal halves. -/
lemma ambiguity (lo : 2 * m ≤ n) {Q : Questions n N} (S : Coloring n)
    (ne : S ≠ ∅) (even : S.card % 2 = 0) (size : S.card ≤ 2 * m)
    (closed : ∀ i, (Q i).1 ∈ S ↔ (Q i).2 ∈ S) :
    ∃ A B : Coloring n, A.card = m ∧ B.card = m ∧ answers Q A = answers Q B ∧ A ≠ B := by
  obtain ⟨X, sub, hx⟩ := exists_subset_card_eq (show S.card / 2 ≤ S.card by omega)
  have room : m - X.card ≤ Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨Y, out, hy⟩ := exists_subset_card_eq room
  have outside (i) (hi : i ∈ Y) : i ∉ S := mem_compl.mp (out hi)
  have dx : Disjoint X Y := disjoint_left.mpr fun i iX iY => outside i iY (sub iX)
  have ds : Disjoint (S \ X) Y :=
    disjoint_left.mpr fun i iS iY => outside i iY (mem_sdiff.mp iS).1
  have change : symmDiff (X ∪ Y) ((S \ X) ∪ Y) = S := by
    ext i
    simp only [mem_symmDiff, mem_union, mem_sdiff]
    have a : i ∈ X → i ∈ S := fun h => sub h
    have b := outside i
    tauto
  refine ⟨X ∪ Y, (S \ X) ∪ Y, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint dx]
    omega
  · rw [card_union_of_disjoint ds, card_sdiff_of_subset sub]
    omega
  · rwa [same_answers, change]
  · exact fun h => ne (change.symm.trans (Finset.symmDiff_eq_empty.mpr h))

def record (Q : Questions n N) (A : Coloring n) : (Fin N → Bool) × Bool :=
  (answers Q A, decide (A.card % 2 = 0))

/-- If the questions suffice, two distinct colorings with the same record
must differ in at least 2m+2 boxes, even if they use other numbers of red balls. -/
lemma far (lo : 2 * m ≤ n) (Q : Questions n N)
    (works : ∀ A B, (A : Coloring n).card = m → (B : Coloring n).card = m →
      answers Q A = answers Q B → A = B)
    {A B : Coloring n} (ne : A ≠ B) (same : record Q A = record Q B) :
    2 * m + 2 ≤ (symmDiff A B).card := by
  simp only [record, Prod.mk.injEq, decide_eq_decide] at same
  have cnt := count_changes A B
  have even : (symmDiff A B).card % 2 = 0 := by omega
  by_contra! small
  obtain ⟨X, Y, hx, hy, identical, diff⟩ := ambiguity lo (symmDiff A B)
    (mt Finset.symmDiff_eq_empty.mp ne) even (by omega) ((same_answers Q A B).mp same.1)
  exact diff (works X Y hx hy identical)

/-- Three colorings disagree at most twice per box. -/
lemma triple (A B C : Coloring n) :
    (symmDiff A B).card + (symmDiff A C).card + (symmDiff B C).card ≤ 2 * (n + 2) := by
  have sub : symmDiff A B ⊆ (symmDiff A C)ᶜ ∪ (symmDiff B C)ᶜ := by
    intro i
    simp only [mem_symmDiff, mem_union, mem_compl]
    tauto
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_compl, card_compl, Fintype.card_fin] at bound
  have ac := card_le_univ (symmDiff A C)
  have bc := card_le_univ (symmDiff B C)
  rw [Fintype.card_fin] at ac bc
  omega

public theorem comparisons (lo : 2 * m ≤ n) (hi : n ≤ 3 * m) :
    IsLeast {N | Possible n m N} n := by
  refine ⟨star lo, ?_⟩
  rintro N ⟨Q, _, works⟩
  by_contra! small
  have count : Fintype.card ((Fin N → Bool) × Bool) * 2 < Fintype.card (Coloring n) := by
    simp only [Coloring, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_finset, ← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨r, many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (record Q) count
  obtain ⟨A, B, C, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp many
  simp only [mem_filter, mem_univ, true_and] at ha hb hc
  have d₁ := far lo Q works ab (ha.trans hb.symm)
  have d₂ := far lo Q works ac (ha.trans hc.symm)
  have d₃ := far lo Q works bc (hb.trans hc.symm)
  have := triple A B C
  omega

public theorem solution : IsLeast {N | Possible 205 100 N} 205 :=
  comparisons (by decide) (by decide)

end Bariz.Turkey.JTST2024.P8
