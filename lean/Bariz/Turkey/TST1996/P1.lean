module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Turkey Team Selection Test 1996, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433848p2451141)

## Restatement

Write
$$
\prod_{n=1}^{1996}(1+nx^{3^n})
=1+a_1x^{k_1}+a_2x^{k_2}+\cdots+a_mx^{k_m},
$$
where all $a_i$ are nonzero and $0<k_1<k_2<\cdots<k_m$.
Find $a_{1996}$.

## Solution

Number the terms from $0$, including the constant term. In the product
of the first $r$ factors, every exponent is at most
$3+3^2+\cdots+3^r<3^{r+1}$. Thus adding the next factor appends a
second copy of the terms, in the same order, with exponents increased by
$3^{r+1}$ and coefficients multiplied by $r+1$.

Consequently there are $2^r$ terms after $r$ factors. Choosing the
second copy at step $r+1$ adds $2^r$ to the index. Since
$$1996=2^{10}+2^9+2^8+2^7+2^6+2^3+2^2,$$
we obtain
$$a_{1996}=11\cdot10\cdot9\cdot8\cdot7\cdot4\cdot3=665280.$$
$\square$

## Formalization

The index of a term is the number of strictly smaller exponents with
nonzero coefficient, including the exponent $0$ when it is smaller.
-/

namespace Bariz.Turkey.TST1996.P1

open Finset Polynomial

@[expose] public noncomputable def P (n : ℕ) : ℕ[X] :=
  ∏ i ∈ range n, (1 + C (i + 1) * X ^ (3 ^ (i + 1)))

@[expose] public def Term (n i a : ℕ) : Prop :=
  ∃ d ∈ (P n).support, (P n).coeff d = a ∧ #{j ∈ (P n).support | j < d} = i

private lemma step (n : ℕ) :
    P (n + 1) = P n + P n * C (n + 1) * X ^ (3 ^ (n + 1)) := by
  unfold P
  rw [prod_range_succ, mul_add, mul_one, mul_assoc]

private lemma first_coeff (n d : ℕ) (h : d < 3 ^ (n + 1)) :
    (P (n + 1)).coeff d = (P n).coeff d := by
  rw [step, coeff_add, coeff_mul_X_pow', ite_eq_right h.not_ge, add_zero]

private lemma second_coeff (n d : ℕ) :
    (P (n + 1)).coeff (d + 3 ^ (n + 1)) =
      (P n).coeff (d + 3 ^ (n + 1)) + (P n).coeff d * (n + 1) := by
  rw [step, coeff_add, coeff_mul_X_pow, coeff_mul_C]

private lemma blocks (n : ℕ) : (P (n + 1)).support =
    (P n).support ∪ (P n).support.image (· + 3 ^ (n + 1)) := by
  ext d
  rw [mem_union, mem_image, mem_support_iff, mem_support_iff]
  by_cases h : d < 3 ^ (n + 1)
  · rw [first_coeff n d h]
    exact ⟨Or.inl, fun t ↦ t.elim id (by rintro ⟨j, _, e⟩; omega)⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 3 ^ (n + 1) := ⟨d - 3 ^ (n + 1), by omega⟩
  rw [second_coeff]
  simp only [ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.succ_ne_zero, or_false,
    Nat.add_left_inj, exists_eq_right, mem_support_iff, not_and_or]

private lemma initial : (P 0).support = {0} := by
  ext i
  simp [P, mem_support_iff, coeff_one]

private lemma small (n : ℕ) : ∀ d ∈ (P n).support, d < 3 ^ (n + 1) := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    intro d hd
    rw [blocks, mem_union] at hd
    rw [pow_succ]
    rcases hd with h | h
    · have := ih d h
      omega
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    have := ih j hj
    omega

private lemma separate (n : ℕ) :
    Disjoint (P n).support ((P n).support.image (· + 3 ^ (n + 1))) := by
  refine disjoint_left.mpr fun d hd h ↦ ?_
  obtain ⟨j, _, rfl⟩ := mem_image.mp h
  have := small n _ hd
  omega

private lemma size (n : ℕ) : (P n).support.card = 2 ^ n := by
  induction n with
  | zero => rw [initial, card_singleton, pow_zero]
  | succ n ih =>
    rw [blocks, card_union_of_disjoint (separate n),
      card_image_of_injective _ (fun _ _ e ↦ Nat.add_right_cancel e), ih, pow_succ]
    omega

private lemma left {n i a : ℕ} (h : Term n i a) : Term (n + 1) i a := by
  obtain ⟨d, hd, e, r⟩ := h
  have lt := small n d hd
  refine ⟨d, by rw [blocks]; exact mem_union_left _ hd, (first_coeff n d lt).trans e, ?_⟩
  rw [blocks, filter_union, filter_eq_empty_iff.mpr (show
      ∀ ⦃x⦄, x ∈ (P n).support.image (· + 3 ^ (n + 1)) → ¬ x < d from by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    omega), union_empty, r]

private lemma right {n i a : ℕ} (h : Term n i a) :
    Term (n + 1) (2 ^ n + i) (a * (n + 1)) := by
  obtain ⟨d, hd, e, r⟩ := h
  refine ⟨d + 3 ^ (n + 1), ?_, ?_, ?_⟩
  · rw [blocks]
    exact mem_union_right _ (mem_image_of_mem _ hd)
  · have z : d + 3 ^ (n + 1) ∉ (P n).support := by
      intro mem
      have := small n _ mem
      omega
    rw [second_coeff, notMem_support_iff.mp z, zero_add, e]
  · have all (x : ℕ) (hx : x ∈ (P n).support) : x < d + 3 ^ (n + 1) := by
      have := small n x hx
      omega
    rw [blocks, filter_union, filter_true_of_mem all,
      card_union_of_disjoint ((separate n).mono_right (filter_subset _ _)), size,
      filter_image, card_image_of_injective _ (fun _ _ eq ↦ Nat.add_right_cancel eq)]
    simp only [Nat.add_lt_add_iff_right, r]

private lemma stable {n i a : ℕ} (h : Term n i a) {m : ℕ} (hm : n ≤ m) : Term m i a := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact left ih

private lemma compute : Term 11 1996 665280 := by
  have zero : Term 0 0 1 := by
    refine ⟨0, by simp [initial], by simp [P], by simp⟩
  have b : Term 4 12 12 := right (right (left (left zero)))
  exact right (right (right (right (right (left (left b))))))

private lemma rank_lt {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (lt : i < j) :
    #{x ∈ s | x < i} < #{x ∈ s | x < j} := by
  apply card_lt_card
  refine ⟨fun _ hx ↦ ?_, fun sub ↦ ?_⟩
  · obtain ⟨mem, lt'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem, lt'.trans lt⟩
  exact (lt_irrefl i) (mem_filter.mp (sub (mem_filter.mpr ⟨hi, lt⟩))).2

private lemma unique {n i a b : ℕ} (h : Term n i a) (g : Term n i b) : a = b := by
  obtain ⟨d, hd, e, r⟩ := h
  obtain ⟨j, hj, f, t⟩ := g
  rcases lt_trichotomy d j with lt | rfl | lt
  · have := rank_lt hd lt
    omega
  · exact e.symm.trans f
  · have := rank_lt hj lt
    omega

public theorem solution (a : ℕ) : Term 1996 1996 a ↔ a = 665280 :=
  have h : Term 1996 1996 665280 := stable compute (by decide)
  ⟨fun g ↦ unique g h, fun e ↦ e.symm ▸ h⟩

end Bariz.Turkey.TST1996.P1
