module

public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2025, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529924p34307795)

## Restatement

Color every edge of the complete graph on $2025$ vertices with one of three colors
$r_1,r_2,r_3$. For each $i$, partition the vertices into $a_i$ groups so that the
endpoints of each edge of color $r_i$ are in different groups.
Find the minimum possible value of $a_1+a_2+a_3$.

## Solution

**Answer.** $38$.

More generally, suppose there are $n>0$ vertices and the
three partitions have $a,b,c$ nonempty groups.

Label each vertex by its three group numbers. Any two vertices differ in at least
the coordinate corresponding to the color of their edge. Thus the labels are
distinct, so $n\le abc$.

Conversely, suppose $n\le abc$ and $a,b,c\le n$. To use every group number,
start with the triples
$$
(i\bmod a,\ i\bmod b,\ i\bmod c),\qquad 0\le i<n.
$$
Keep one copy of each and add unused triples until we have $n$ distinct labels.
Color each edge by the first coordinate in which its endpoints differ.
Grouping by that coordinate gives the required partition for each color.

For a fixed sum $s$, the product is largest when the three counts differ by
at most one. Indeed, moving one unit from $y$ to $x$ when $y\ge x+2$ increases
the product of the pair by $y-x-1$. Repeating gives the balanced product
$$
P(s)=\left\lfloor\frac{s}{3}\right\rfloor
\left\lfloor\frac{s+1}{3}\right\rfloor
\left\lfloor\frac{s+2}{3}\right\rfloor.
$$
The minimum is the first $s$ with $P(s)\ge n$. At this first value no count
can exceed $n$, since reducing such a count to $n$ would still suffice.

Here $P(37)=12\cdot12\cdot13=1872$ and $P(38)=12\cdot13\cdot13=2028$.
We can therefore use a $12\times13\times13$ box and leave just three triples unused.
$\square$
-/

namespace Bariz.Turkey.TST2025.P1

public inductive Color
  | red | green | blue

/-- Every pair of distinct vertices gets a color, independent of the order. -/
public structure Coloring (n : ℕ) where
  color : ∀ u v : Fin n, u ≠ v → Color
  symm : ∀ u v h, color u v h = color v u h.symm

variable {n a b c s : ℕ}

/-- A partition into k nonempty groups that separates the endpoints of every edge
of the specified color. -/
@[expose] public def Coloring.Separates (G : Coloring n) (i : Color) (k : ℕ) : Prop :=
  ∃ f : Fin n → Fin k, Function.Surjective f ∧
    ∀ u v h, G.color u v h = i → f u ≠ f v

@[expose] public def Feasible (n a b c : ℕ) : Prop :=
  ∃ G : Coloring n, G.Separates .red a ∧ G.Separates .green b ∧ G.Separates .blue c

@[expose] public def totals (n : ℕ) : Set ℕ :=
  {s | ∃ a b c : ℕ, Feasible n a b c ∧ a + b + c = s}

/-- The three group numbers uniquely identify a vertex. -/
lemma group_bounds (h : Feasible n a b c) :
    a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ n ≤ a * b * c := by
  obtain ⟨G, ⟨x, sx, red⟩, ⟨y, sy, green⟩, z, sz, blue⟩ := h
  have inj : Function.Injective (fun v => (x v, y v, z v)) := by
    intro u v eq
    obtain ⟨hx, rest⟩ := Prod.mk.inj eq
    obtain ⟨hy, hz⟩ := Prod.mk.inj rest
    by_contra ne
    cases edge : G.color u v ne with
    | red => exact red u v ne edge hx
    | green => exact green u v ne edge hy
    | blue => exact blue u v ne edge hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using Fintype.card_le_of_surjective x sx
  · simpa using Fintype.card_le_of_surjective y sy
  · simpa using Fintype.card_le_of_surjective z sz
  · simpa [mul_assoc] using Fintype.card_le_of_injective _ inj

/-- Keep all the labels in an initial list, discard repetitions and fill any
vacancies with unused labels. -/
lemma distinct_labels {α : Type} [Fintype α] (initial : Fin n → α)
    (room : n ≤ Fintype.card α) :
    ∃ f : Fin n ↪ α, ∀ i, ∃ v, f v = initial i := by
  classical
  have bound : (Finset.univ.image initial).card ≤ n := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := initial))
  obtain ⟨labels, sub, size⟩ := Finset.exists_superset_card_eq bound room
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_eq_finset
    (show Fintype.card (Fin n) = labels.card by rw [Fintype.card_fin, size])
  refine ⟨f, fun i => ?_⟩
  rw [← hf] at sub
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp (sub (Finset.mem_image_of_mem initial (Finset.mem_univ i)))
  exact ⟨v, hv⟩

/-- Color an edge by the first coordinate in which the two triples differ. -/
def first_difference (f : Fin n ↪ (Fin a × Fin b × Fin c)) : Coloring n where
  color u v _ :=
    if (f u).1 ≠ (f v).1 then .red
    else if (f u).2.1 ≠ (f v).2.1 then .green
    else .blue
  symm u v _ := by
    simp only [ne_comm (a := (f u).1), ne_comm (a := (f u).2.1)]

lemma color_triples (f : Fin n ↪ (Fin a × Fin b × Fin c))
    (sx : Function.Surjective fun v => (f v).1)
    (sy : Function.Surjective fun v => (f v).2.1)
    (sz : Function.Surjective fun v => (f v).2.2) :
    Feasible n a b c := by
  refine ⟨first_difference f, ⟨_, sx, ?_⟩, ⟨_, sy, ?_⟩, _, sz, ?_⟩
  · intro u v _ edge hx
    simp [first_difference, hx] at edge
    split at edge <;> contradiction
  · intro u v _ edge hy
    simp [first_difference, hy] at edge
    split at edge <;> contradiction
  · intro u v ne edge hz
    have hx : (f u).1 = (f v).1 := by
      by_contra h
      simp [first_difference, h] at edge
    have hy : (f u).2.1 = (f v).2.1 := by
      by_contra h
      simp [first_difference, hx, h] at edge
    exact ne (f.injective (Prod.ext hx (Prod.ext hy hz)))

/-- A box of a × b × c triples works exactly when it has enough room and
each coordinate has at most n values, since all groups must be nonempty. -/
public theorem feasible_iff (hn : 0 < n) :
    Feasible n a b c ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ n ≤ a * b * c := by
  refine ⟨group_bounds, ?_⟩
  rintro ⟨ha, hb, hc, room⟩
  have abc := hn.trans_le room
  have ab := Nat.pos_of_mul_pos_right abc
  have pa := Nat.pos_of_mul_pos_right ab
  have pb := Nat.pos_of_mul_pos_left ab
  have pc := Nat.pos_of_mul_pos_left abc
  -- Cycling through each coordinate ensures every group gets used.
  let initial (i : Fin n) : Fin a × Fin b × Fin c :=
    (⟨i.val % a, Nat.mod_lt _ pa⟩, ⟨i.val % b, Nat.mod_lt _ pb⟩, ⟨i.val % c, Nat.mod_lt _ pc⟩)
  obtain ⟨f, covers⟩ := distinct_labels initial (by simpa [mul_assoc] using room)
  apply color_triples f
  · intro i
    obtain ⟨v, hv⟩ := covers (i.castLE ha)
    exact ⟨v, by simp only [hv]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  · intro i
    obtain ⟨v, hv⟩ := covers (i.castLE hb)
    exact ⟨v, by simp only [hv]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  · intro i
    obtain ⟨v, hv⟩ := covers (i.castLE hc)
    exact ⟨v, by simp only [hv]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

/-- With the sum fixed, the product cannot decrease if both new numbers
are at least the old minimum. -/
lemma balance_pair {x y u v : ℕ} (sum : x + y = u + v) (hu : x ≤ u) (hv : x ≤ v) :
    x * y ≤ u * v := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hv
  have eq : y = x + p + q := by omega
  rw [eq]
  calc
    _ ≤ x * (x + p + q) + p * q := Nat.le_add_right _ _
    _ = _ := by ring

/-- The product when a total of s groups is split as evenly as possible. -/
@[expose] public def capacity (s : ℕ) : ℕ :=
  (s / 3) * ((s + 1) / 3) * ((s + 2) / 3)

lemma capacity_mono {s t : ℕ} (h : s ≤ t) : capacity s ≤ capacity t :=
  Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

/-- First move the middle number to q, then balance the two remaining numbers. -/
lemma ordered_product (ab : a ≤ b) (bc : b ≤ c) : a * b * c ≤ capacity (a + b + c) := by
  let s := a + b + c
  let p := s / 3
  let q := (s + 1) / 3
  let r := (s + 2) / 3
  change a * b * c ≤ p * q * r
  have total : p + q + r = a + b + c := by omega
  rcases le_total b q with small | large
  · -- Take q−b from c. The remaining amount t is at least r.
    let t := b + c - q
    calc
      a * b * c = a * (b * c) := by ring
      _ ≤ a * (q * t) := Nat.mul_le_mul_left a (balance_pair (by omega) small (by omega))
      _ = a * t * q := by ring
      _ ≤ p * r * q := Nat.mul_le_mul_right q (balance_pair (by omega) (by omega) (by omega))
      _ = p * q * r := by ring
  · -- Give b−q to a. The resulting amount t is at most p.
    let t := a + b - q
    calc
      a * b * c ≤ t * q * c :=
        Nat.mul_le_mul_right c (balance_pair (by omega) (by omega) (by omega))
      _ = t * c * q := by ring
      _ ≤ p * r * q := Nat.mul_le_mul_right q (balance_pair (by omega) (by omega) (by omega))
      _ = p * q * r := by ring

lemma product_bound (a b c : ℕ) : a * b * c ≤ capacity (a + b + c) := by
  wlog ab : a ≤ b generalizing a b
  · simpa only [Nat.mul_comm b a, Nat.add_comm b a] using this b a (by omega)
  rcases le_total b c with bc | cb
  · exact ordered_product ab bc
  rcases le_total a c with ac | ca
  · rw [mul_right_comm, add_right_comm]
    exact ordered_product ac cb
  · rw [mul_comm (a * b), add_comm (a + b), ← mul_assoc, ← add_assoc]
    exact ordered_product ca ab

/-- If s is the first total whose balanced product reaches n, it is optimal. -/
public theorem minimum (too_small : capacity (s - 1) < n) (enough : n ≤ capacity s) :
    IsLeast (totals n) s := by
  have hn : 0 < n := Nat.zero_lt_of_lt too_small
  constructor
  · -- Even the largest of the three group counts must fit among the n vertices.
    have largest : (s + 2) / 3 ≤ n := by
      by_cases h : s ≤ 3
      · omega
      have pos : 0 < (s - 1) / 3 * ((s - 1 + 1) / 3) := Nat.mul_pos (by omega) (by omega)
      have bound : (s - 1 + 2) / 3 ≤ capacity (s - 1) := Nat.le_mul_of_pos_left _ pos
      omega
    refine ⟨s / 3, (s + 1) / 3, (s + 2) / 3, ?_, by omega⟩
    exact (feasible_iff hn).mpr ⟨by omega, by omega, largest, enough⟩
  · rintro t ⟨a, b, c, feasible, rfl⟩
    by_contra! less
    obtain ⟨_, _, _, room⟩ := group_bounds feasible
    have bound := room.trans (product_bound a b c)
    exact too_small.not_ge (bound.trans (capacity_mono (by omega)))

public theorem solution : IsLeast (totals 2025) 38 :=
  minimum (by decide) (by decide)

end Bariz.Turkey.TST2025.P1
