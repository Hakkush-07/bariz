module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2008, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h197664p1087177)

## Restatement

A simple graph has $30$ vertices and $105$ edges. Exactly $4822$ unordered
pairs of edges have no endpoint in common. What is the largest possible
difference between the degrees of two vertices?

## Solution

**Answer.** $5$.

Let $d_i$ be the degrees. We have
$$
\sum_i d_i=210,\qquad
\sum_i\binom{d_i}2=\binom{105}2-4822=638.
$$
Hence $\sum_i d_i^2=1486$ and $\sum_i(d_i-7)^2=16$. For any two
vertices we obtain
$$
(d_i-d_j)^2\le2\big((d_i-7)^2+(d_j-7)^2\big)\le32.
$$
Thus the difference is at most $5$.

For equality, take two copies of $\mathbb Z/15\mathbb Z$ and join each
$i$ on the left to $i,i+1,\ldots,i+6$ on the right. Replace
$$
(7,7),(7,8),(8,9),(1,1)
\quad\text{by}\quad (0,7),(0,8),(0,9),(1,10).
$$
The degrees different from $7$ are now $10,5,6$ on the left and $6,8$
on the right. They give the required sums and hence the required number
of disjoint pairs. $\square$
-/

namespace Bariz.Turkey.TST2008.P2

open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

@[expose] public def degree (E : Finset (Finset V)) (v : V) :=
  (E.filter fun e => v ∈ e).card

/-- Twice the number of unordered disjoint pairs. -/
@[expose] public def ordered (E : Finset (Finset V)) :=
  ∑ e ∈ E, (E.filter fun f => Disjoint e f).card

private lemma incidence (E : Finset (Finset V)) (w : V → ℕ) :
    ∑ e ∈ E, ∑ x ∈ e, w x = ∑ x, degree E x * w x := by
  have expand (e : Finset V) : ∑ x ∈ e, w x = ∑ x, if x ∈ e then w x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

private lemma handshake {E : Finset (Finset V)} (simple : ∀ e ∈ E, e.card = 2) :
    ∑ x, degree E x = E.card * 2 := by
  have h := incidence E (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [sum_congr rfl simple, sum_const, smul_eq_mul] at h
  exact h.symm

omit [Fintype V] in
private lemma other {E : Finset (Finset V)} (simple : ∀ e ∈ E, e.card = 2)
    (e : Finset V) (he : e ∈ E) :
    (E.filter fun f => Disjoint e f).card + (∑ v ∈ e, degree E v) = E.card + 1 := by
  obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (simple _ he)
  let A := E.filter fun f => x ∈ f
  let B := E.filter fun f => y ∈ f
  have both : A ∩ B = {{x, y}} := by
    ext f
    simp only [A, B, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hf, hx⟩, _, hy⟩
      exact (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        (by rw [simple _ hf, card_pair xy])).symm
    · rintro rfl
      simp [he]
  have hit : (E.filter fun f => ¬ Disjoint ({x, y} : Finset V) f) = A ∪ B := by
    ext f
    simp [A, B, disjoint_insert_left]
    grind
  have total := card_filter_add_card_filter_not (s := E) (Disjoint ({x, y} : Finset V))
  rw [hit] at total
  have eq := card_union_add_card_inter A B
  rw [both, card_singleton] at eq
  rw [sum_pair xy]
  change _ + (A.card + B.card) = _
  rw [← eq, ← add_assoc, total]

private lemma double_count {E : Finset (Finset V)} (simple : ∀ e ∈ E, e.card = 2) :
    ordered E + (∑ x, degree E x ^ 2) = E.card * (E.card + 1) := by
  have total := sum_congr (s₁ := E) rfl (other simple)
  rw [sum_add_distrib, incidence, sum_const, smul_eq_mul] at total
  simpa only [ordered, sq] using total

private lemma upper {V : Type} [Fintype V] (d : V → ℕ) (size : Fintype.card V = 30)
    (sum : ∑ v, d v = 210) (squares : ∑ v, d v ^ 2 = 1486)
    (x y : V) : d x - d y ≤ 5 := by
  classical
  by_cases eq : x = y
  · simp [eq]
  let f := fun v => ((d v : ℤ) - 7) ^ 2
  have s : ∑ v, (d v : ℤ) = 210 := by exact_mod_cast sum
  have q : ∑ v, (d v : ℤ) ^ 2 = 1486 := by exact_mod_cast squares
  have var : ∑ v, f v = 16 := by
    unfold f
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_const, card_univ, size, s, q]
    norm_num
  have two := sum_le_sum_of_subset_of_nonneg (subset_univ ({x, y} : Finset V))
    (f := f) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair eq, var] at two
  unfold f at two
  have h : (d x : ℤ) - d y < 6 := by
    nlinarith [sq_nonneg ((d x : ℤ) + d y - 14)]
  omega

public abbrev Vertex := Fin 15 ⊕ Fin 15

private def adj (i j : Fin 15) : Bool :=
  if (i = 7 ∧ (j = 7 ∨ j = 8)) ∨ (i = 8 ∧ j = 9) ∨ (i = 1 ∧ j = 1) then false
  else if (i = 0 ∧ (j = 7 ∨ j = 8 ∨ j = 9)) ∨ (i = 1 ∧ j = 10) then true
  else decide ((j.val + 15 - i.val) % 15 < 7)

private def edge (i j : Fin 15) : Finset Vertex := {.inl i, .inr j}

private def exampleEdges := univ.biUnion fun i =>
  (univ.filter fun j => adj i j).image (edge i)

private lemma mem_example (e : Finset Vertex) :
    e ∈ exampleEdges ↔ ∃ i j, adj i j ∧ edge i j = e := by
  simp [exampleEdges]

private lemma simple_example (e) (he : e ∈ exampleEdges) : e.card = 2 := by
  obtain ⟨i, j, _, rfl⟩ := (mem_example e).mp he
  exact card_pair (by simp)

private lemma same {i j k l : Fin 15} (h : edge i j = edge k l) : i = k ∧ j = l := by
  have a : Sum.inl i ∈ edge k l := h ▸ (show Sum.inl i ∈ edge i j by simp [edge])
  have b : Sum.inr j ∈ edge k l := h ▸ (show Sum.inr j ∈ edge i j by simp [edge])
  exact ⟨by simpa [edge] using a, by simpa [edge] using b⟩

private lemma left_degree (i : Fin 15) :
    degree exampleEdges (.inl i) = (univ.filter fun j => adj i j).card := by
  have eq : exampleEdges.filter (fun e => Sum.inl i ∈ e) =
      (univ.filter fun j => adj i j).image (edge i) := by
    ext e
    constructor
    · intro he
      obtain ⟨h, hi⟩ := mem_filter.mp he
      obtain ⟨u, v, a, rfl⟩ := (mem_example _).mp h
      have eq : i = u := by simpa [edge] using hi
      subst u
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, a⟩, rfl⟩
    · intro he
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(mem_example _).mpr ⟨i, v, (mem_filter.mp hv).2, rfl⟩,
        by simp [edge]⟩
  unfold degree
  rw [eq, card_image_of_injOn (fun _ _ _ _ h => (same h).2)]

private lemma right_degree (j : Fin 15) :
    degree exampleEdges (.inr j) = (univ.filter fun i => adj i j).card := by
  have eq : exampleEdges.filter (fun e => Sum.inr j ∈ e) =
      (univ.filter fun i => adj i j).image (fun i => edge i j) := by
    ext e
    constructor
    · intro he
      obtain ⟨h, hj⟩ := mem_filter.mp he
      obtain ⟨u, v, a, rfl⟩ := (mem_example _).mp h
      have eq : j = v := by simpa [edge] using hj
      subst v
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, a⟩, rfl⟩
    · intro he
      obtain ⟨u, hu, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(mem_example _).mpr ⟨u, j, (mem_filter.mp hu).2, rfl⟩,
        by simp [edge]⟩
  unfold degree
  rw [eq, card_image_of_injOn (fun _ _ _ _ h => (same h).1)]

private lemma data :
    (∑ x, degree exampleEdges x) = 210 ∧ (∑ x, degree exampleEdges x ^ 2) = 1486 := by
  simp only [Fintype.sum_sum_type, left_degree, right_degree]
  decide +kernel

@[expose] public def Differences : Set ℕ :=
  {k | ∃ E : Finset (Finset Vertex), (∀ e ∈ E, e.card = 2) ∧ E.card = 105 ∧
    ordered E = 2 * 4822 ∧ ∃ x y, k = degree E x - degree E y}

public theorem solution : IsGreatest Differences 5 := by
  constructor
  · have counts (E : Finset (Finset Vertex)) (h : ∀ e ∈ E, e.card = 2)
        (s : (∑ x, degree E x) = 210 ∧ (∑ x, degree E x ^ 2) = 1486) :
        E.card = 105 ∧ ordered E = 2 * 4822 := by
      have count := handshake h
      rw [s.1] at count
      have pairs := double_count h
      rw [s.2, show E.card = 105 by omega] at pairs
      constructor <;> omega
    have good := counts _ simple_example data
    refine ⟨exampleEdges, simple_example, good.1, good.2, .inl 0, .inl 7, ?_⟩
    rw [left_degree, left_degree]
    decide +kernel
  · rintro _ ⟨E, h, size, pairs, x, y, rfl⟩
    have deg := handshake h
    have sqr := double_count h
    rw [size] at deg
    rw [size, pairs] at sqr
    exact upper _ (by simp [Vertex]) (by omega) (by omega) _ _

end Bariz.Turkey.TST2008.P2
