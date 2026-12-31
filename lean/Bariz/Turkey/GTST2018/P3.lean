module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Turkey EGMO Team Selection Test 2018, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2053991p14608534)

## Restatement

In how many ways can the cells of a $2018\times2018$ board be coloured red or white
so that the numbers of red cells in the rows are pairwise distinct and so are the
numbers of red cells in the columns?

## Solution

**Answer.** $2(2018!)^2$.

Consider an $n\times n$ board. If no row is entirely red, the red counts in the
rows must be $0,1,\ldots,n-1$ in some order. The empty red row shows that no
column is entirely red either, so the same holds for the column counts.
If there is an entirely red row, apply this argument to white cells, starting
with the columns. Thus there is a unique colour whose row and column counts
are permutations of $0,1,\ldots,n-1$.

Fix this colour and the two permutations $(r_i)$ and $(c_j)$. Colour cell
$(i,j)$ with the chosen colour exactly when $r_i+c_j\ge n$. This gives the
required counts, since exactly $r_i$ of the column counts are at least $n-r_i$,
and similarly for the columns.

For uniqueness, give cell $(i,j)$ weight $2r_i+2c_j-2n+1$. The sum of the
weights of all cells of the chosen colour is fixed by the counts, as each $r_i$
occurs $r_i$ times and each $c_j$ occurs $c_j$ times. Our construction takes
exactly the cells of positive weight. No weight is zero, so any change strictly
decreases this sum. Hence the colouring is unique and there are $2(n!)^2$
possibilities. $\square$
-/

namespace Bariz.Turkey.GTST2018.P3

open Finset

public abbrev Board (n : ℕ) := Fin n → Fin n → Bool

variable {n : ℕ}

@[expose] public def rows (a : Bool) (B : Board n) (i : Fin n) : ℕ :=
  (univ.filter fun j => B i j = a).card

@[expose] public def Good (B : Board n) : Prop :=
  Function.Injective (rows true B) ∧ Function.Injective (rows true (Function.swap B))

private abbrev Orderings (n : ℕ) := Equiv.Perm (Fin n)

private lemma colours (B : Board n) (a : Bool) (i : Fin n) :
    rows a B i + rows (!a) B i = n := by
  have h := card_filter_add_card_filter_not (s := univ) (fun j => B i j = a)
  cases a <;> simpa [rows] using h

private lemma transfer (B : Board n) (a b : Bool) (h : Function.Injective (rows a B)) :
    Function.Injective (rows b B) := by
  by_cases e : b = a
  · exact e.symm ▸ h
  have e' : b = !a := by cases a <;> cases b <;> simp_all
  intro i j hij
  rw [e'] at hij
  apply h
  have hi := colours B a i
  have hj := colours B a j
  omega

private lemma rank (B : Board n) (a : Bool) (h : Function.Injective (rows true B))
    (lt : ∀ i, rows a B i < n) : ∃ r : Orderings n, ∀ i, rows a B i = (r i).val := by
  let f (i : Fin n) : Fin n := ⟨rows a B i, lt i⟩
  have inj : Function.Injective f := fun _ _ e => transfer B true a h (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩

private lemma empty (B : Board n) (a : Bool) (r : Orderings n)
    (hr : ∀ i, rows a B i = (r i).val) (hn : 0 < n) :
    ∃ i, ∀ j, B i j ≠ a := by
  obtain ⟨i, hi⟩ := r.surjective ⟨0, hn⟩
  have h := hr i
  rw [hi] at h
  refine ⟨i, fun j hj => ?_⟩
  have hc : 0 < rows a B i :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  exact hc.ne' h

private lemma missing {B : Board n} {a : Bool} (i : Fin n) (j : Fin n) (h : B i j ≠ a) :
    rows a B i < n := by
  suffices rows a B i < (univ : Finset (Fin n)).card by simpa using this
  apply card_lt_card
  exact ⟨filter_subset _ _, fun hs => h (mem_filter.mp (hs (mem_univ j))).2⟩

private lemma ranks (hn : 0 < n) (B : Board n) (h : Good B) :
    ∃ (a : Bool) (r c : Orderings n),
      (∀ i, rows a B i = (r i).val) ∧ (∀ j, rows a (Function.swap B) j = (c j).val) := by
  by_cases full : ∃ i, ∀ j, B i j = true
  · obtain ⟨i, hi⟩ := full
    obtain ⟨c, hc⟩ := rank (Function.swap B) false h.2 fun j =>
      missing j i (by simp [Function.swap, hi])
    obtain ⟨j, hj⟩ := empty _ _ c hc hn
    obtain ⟨r, hr⟩ := rank B false h.1 fun i => missing i j (hj i)
    exact ⟨false, r, c, hr, hc⟩
  · obtain ⟨r, hr⟩ := rank B true h.1 fun i => by
      obtain ⟨j, hj⟩ := not_forall.mp (fun hi => full ⟨i, hi⟩)
      exact missing i j hj
    obtain ⟨i, hi⟩ := empty _ _ r hr hn
    obtain ⟨c, hc⟩ := rank (Function.swap B) true h.2 fun j => missing j i (hi j)
    exact ⟨true, r, c, hr, hc⟩

private def paint (a : Bool) (r c : Orderings n) : Board n := fun i j =>
  if n ≤ (r i).val + (c j).val then a else !a

private lemma transposed (a : Bool) (r c : Orderings n) :
    Function.swap (paint a r c) = paint a c r := by
  funext i j
  simp only [Function.swap, paint, Nat.add_comm]

private lemma painted (a : Bool) (r c : Orderings n) (i : Fin n) :
    rows a (paint a r c) i = (r i).val := by
  let e := c.trans Fin.revPerm
  rw [rows, ← Fin.card_Iio (r i)]
  apply card_bij' (fun j _ => e j) (fun j _ => e.symm j)
  · intro j hj
    have h := (mem_filter.mp hj).2
    rw [mem_Iio]
    change (c j).rev < r i
    rw [Fin.lt_def, Fin.val_rev]
    unfold paint at h
    split at h
    · omega
    · cases a <;> contradiction
  · intro j hj
    have he : (c (e.symm j)).rev = j := e.apply_symm_apply j
    have hv := congrArg Fin.val he
    rw [Fin.val_rev] at hv
    rw [mem_Iio] at hj
    exact mem_filter.mpr ⟨mem_univ _, ite_eq_left (by omega)⟩
  · exact fun j _ => e.symm_apply_apply j
  · exact fun j _ => e.apply_symm_apply j

private lemma valid (a : Bool) (r c : Orderings n) : Good (paint a r c) := by
  have inj (p q : Orderings n) : Function.Injective (rows true (paint a p q)) := by
    apply transfer _ a
    intro i j hij
    rw [painted, painted] at hij
    exact p.injective (Fin.ext hij)
  exact ⟨inj r c, by rw [transposed]; exact inj c r⟩

private def score (a : Bool) (x y : Fin n → ℤ) (B : Board n) (i j : Fin n) : ℤ :=
  if B i j = a then x i + y j else 0

private lemma weight (a : Bool) (x y : Fin n → ℤ) (B : Board n) :
    (∑ i, ∑ j, score a x y B i j) =
      (∑ i, rows a B i • x i) + ∑ j, rows a (Function.swap B) j • y j := by
  have split (i j : Fin n) : score a x y B i j =
      (if B i j = a then x i else 0) + (if B i j = a then y j else 0) := by
    unfold score
    split <;> simp
  simp_rw [split, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const]
    rfl
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, sum_const]
    rfl

private lemma unique (B : Board n) (a : Bool) (r c : Orderings n)
    (hr : ∀ i, rows a B i = (r i).val) (hc : ∀ j, rows a (Function.swap B) j = (c j).val) :
    B = paint a r c := by
  let x (i : Fin n) : ℤ := 2 * (r i).val + 1
  let y (j : Fin n) : ℤ := 2 * (c j).val - 2 * (n : ℤ)
  let S := score a x y
  let P := paint a r c
  have eq : (∑ i, ∑ j, S B i j) = ∑ i, ∑ j, S P i j := by
    simp only [S, P, weight, hr, hc, transposed, painted]
  have best (i j : Fin n) : S B i j ≤ S P i j ∧
      (S B i j = S P i j → B i j = P i j) := by
    simp only [S, P, score, paint, x, y]
    by_cases h : n ≤ (r i).val + (c j).val
    · simp only [ite_eq_left h, ↓reduceIte]
      split
      · simp_all only [le_refl, implies_true, and_self]
      · omega
    · simp only [ite_eq_right h]
      have hn : (!a) ≠ a := by cases a <;> decide
      rw [ite_eq_right hn]
      split
      · omega
      · have : B i j = !a := (show ∀ a z : Bool, z ≠ a → z = !a by decide) _ _ ‹_›
        simp [this]
  have each := (sum_eq_sum_iff_of_le (fun i _ =>
    sum_le_sum (fun j _ => (best i j).1))).mp eq
  funext i j
  exact (best i j).2 ((sum_eq_sum_iff_of_le (fun j _ => (best i j).1)).mp
    (each i (mem_univ _)) j (mem_univ _))

private def encode (d : Bool × Orderings n × Orderings n) : {B : Board n // Good B} :=
  ⟨paint d.1 d.2.1 d.2.2, valid ..⟩

private lemma bijection (hn : 0 < n) : Function.Bijective (encode (n := n)) := by
  constructor
  · rintro ⟨a, r, c⟩ ⟨b, p, q⟩ e
    have he : paint a r c = paint b p q := congrArg Subtype.val e
    have same : b = a := by
      by_contra ne
      obtain ⟨i, hi⟩ := empty _ _ r (painted a r c) hn
      have full : rows b (paint b p q) i = n := by
        rw [← he, rows, filter_true_of_mem, card_univ, Fintype.card_fin]
        intro j _
        specialize hi j
        exact (show ∀ a b z : Bool, b ≠ a → z ≠ a → z = b by decide) _ _ _ ne hi
      rw [painted] at full
      exact (p i).isLt.ne full
    subst b
    have hr : r = p := by
      ext i
      rw [← painted a r c, he, painted]
    have hc : c = q := by
      have hh := congrArg Function.swap he
      rw [transposed, transposed] at hh
      ext i
      rw [← painted a c r, hh, painted]
    rw [hr, hc]
  · rintro ⟨B, hb⟩
    obtain ⟨a, r, c, hr, hc⟩ := ranks hn B hb
    exact ⟨(a, r, c), Subtype.ext (unique B a r c hr hc).symm⟩

public theorem count_boards (n : ℕ) (hn : 0 < n) :
    Nat.card {B : Board n // Good B} = 2 * n.factorial ^ 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective encode (bijection hn)), Nat.card_eq_fintype_card]
  simp [Orderings, Fintype.card_perm, sq]

public theorem solution :
    Nat.card {B : Board 2018 // Good B} = 2 * Nat.factorial 2018 ^ 2 :=
  count_boards 2018 (by decide)

end Bariz.Turkey.GTST2018.P3
