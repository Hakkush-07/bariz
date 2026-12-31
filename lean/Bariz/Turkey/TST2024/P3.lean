module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2024, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279888p30201481)

## Restatement

Let $S$ be a set of $12$ real numbers. What is the maximum possible number of
ordered pairs $(a,b)\in S^2$ such that $a\ne0$ and $b/a$ is a prime number?

## Solution

**Answer.** $20$.

Call such pairs edges. Suppose $a\to pa$ is an edge. Split $S$ into two
parts $U,V$, putting $x$ in $V$ if we can write
$$
x=\frac{pm}{n}a,\qquad m,n\in\mathbb N,\quad p\nmid n.
$$
Then $a\in U$ and $pa\in V$. This definition works even if the elements of
$S$ are arbitrary real numbers.

Multiplying a member of $V$ by a prime keeps it in $V$. Dividing by any prime
other than $p$ also keeps it in $V$. Hence every edge between the two parts is
of the form $x\to px$ with $x\in U$. Its two ends determine each other, so
there are at most $\min(|U|,|V|)$ such edges.

If $f(k)$ denotes the maximum for $k$ elements, we have $f(1)=0$ and
$$
f(k)\le\max_{i+j=k,\ i,j\ge 1}\left(f(i)+f(j)+\min(i,j)\right).
$$
For $k=1,2,\ldots,12$ this gives the successive upper bounds
$$
0,1,2,4,5,7,9,12,13,15,17,20.
$$
Finally, take $S$ to be the union of the sets of positive divisors of $30$ and
$42$. These give two cubes of twelve edges each, sharing the four edges among
the divisors of $6$. This gives $12+12-4=20$ edges. $\square$
-/

namespace Bariz.Turkey.TST2024.P3

open Finset

open Classical in
@[expose] public noncomputable def edges (S : Finset ℝ) : Finset (ℝ × ℝ) :=
  (S ×ˢ S).filter fun e => ∃ p : ℕ, p.Prime ∧ e.2 / e.1 = p

lemma edge_iff {S : Finset ℝ} {x y : ℝ} : (x, y) ∈ edges S ↔
    x ∈ S ∧ y ∈ S ∧ x ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ y = p * x := by
  classical
  rw [edges, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hx, hy⟩, p, hp, e⟩
    have ne : x ≠ 0 := by
      rintro rfl
      rw [div_zero] at e
      exact hp.ne_zero (Nat.cast_eq_zero.mp e.symm)
    exact ⟨hx, hy, ne, p, hp, (div_eq_iff ne).mp e⟩
  · rintro ⟨hx, hy, ne, p, hp, e⟩
    exact ⟨⟨hx, hy⟩, p, hp, (div_eq_iff ne).mpr e⟩

variable {p q : ℕ} {a x : ℝ}

/-- Relative to a nonzero base point a, the numerator contains a factor p. -/
def High (a : ℝ) (p : ℕ) (x : ℝ) : Prop :=
  ∃ m n : ℕ, ¬p ∣ n ∧ n * x = ((p * m : ℕ) : ℝ) * a

lemma low_base (ha : a ≠ 0) : ¬High a p a := by
  rintro ⟨m, n, hn, h⟩
  have e := Nat.cast_injective (mul_right_cancel₀ ha h)
  exact hn ⟨m, e⟩

lemma high_multiple (hp : p.Prime) (a : ℝ) : High a p (p * a) := by
  exact ⟨1, 1, hp.not_dvd_one, by simp⟩

lemma High.mul (h : High a p x) (q : ℕ) : High a p (q * x) := by
  obtain ⟨m, n, hn, e⟩ := h
  refine ⟨m * q, n, hn, ?_⟩
  rw [mul_left_comm, e, ← mul_assoc p m q, Nat.cast_mul (p * m) q]
  ring

lemma crossing (hp : p.Prime) (hq : q.Prime) (lo : ¬High a p x)
    (hi : High a p (q * x)) : q = p := by
  by_contra ne
  obtain ⟨m, n, hn, e⟩ := hi
  apply lo
  refine ⟨m, n * q, ?_, by rw [Nat.cast_mul, mul_assoc]; exact e⟩
  exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp h).resolve_left hn)).symm

open Classical in
lemma split_edges {S : Finset ℝ} (hp : p.Prime) (a : ℝ) :
    let V := S.filter (High a p)
    let U := S.filter (fun x => ¬High a p x)
    (edges S).card ≤ (edges V).card + (edges U).card + min V.card U.card := by
  intro V U
  let E := (U ×ˢ V).filter fun e => e.2 = (p : ℝ) * e.1
  have sub : edges S ⊆ edges V ∪ edges U ∪ E := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, ne, q, hq, rfl⟩ := edge_iff.mp h
    by_cases h₁ : High a p x
    · exact mem_union_left _ (mem_union_left _ (edge_iff.mpr
        ⟨mem_filter.mpr ⟨hx, h₁⟩, mem_filter.mpr ⟨hy, h₁.mul q⟩, ne, q, hq, rfl⟩))
    by_cases h₂ : High a p (q * x)
    · obtain rfl := crossing hp hq h₁ h₂
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨hx, h₁⟩, mem_filter.mpr ⟨hy, h₂⟩⟩, rfl⟩)
    · exact mem_union_left _ (mem_union_right _ (edge_iff.mpr
        ⟨mem_filter.mpr ⟨hx, h₁⟩, mem_filter.mpr ⟨hy, h₂⟩, ne, q, hq, rfl⟩))
  have entry (e) (he : e ∈ E) : (e.1 ∈ U ∧ e.2 ∈ V) ∧ e.2 = (p : ℝ) * e.1 :=
    ⟨mem_product.mp (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have bound : E.card ≤ min V.card U.card := by
    apply le_min
    · apply card_le_card_of_injOn Prod.snd (fun e he => (entry e he).1.2)
      intro e he f hf eq
      have np : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact Prod.ext (mul_left_cancel₀ np
        ((entry e he).2.symm.trans (eq.trans (entry f hf).2))) eq
    · apply card_le_card_of_injOn Prod.fst (fun e he => (entry e he).1.1)
      intro e he f hf eq
      exact Prod.ext eq ((entry e he).2.trans
        ((congrArg ((p : ℝ) * ·) eq).trans (entry f hf).2.symm))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) bound))

def bound (n : ℕ) : ℕ :=
  [0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20].getD n 0

lemma combine (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (small : i + j ≤ 12) :
    bound i + bound j + min i j ≤ bound (i + j) := by
  have table : ∀ u v : Fin 13, 0 < u.val → 0 < v.val → u.val + v.val ≤ 12 →
      bound u.val + bound v.val + min u.val v.val ≤ bound (u.val + v.val) := by decide
  exact table ⟨i, by omega⟩ ⟨j, by omega⟩ hi hj small

lemma upper (S : Finset ℝ) (small : S.card ≤ 12) : (edges S).card ≤ bound S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases (edges S).eq_empty_or_nonempty with empty | ⟨⟨a, b⟩, h⟩
    · simp [empty]
    obtain ⟨ha, hb, ne, p, hp, rfl⟩ := edge_iff.mp h
    let V := S.filter (High a p)
    let U := S.filter (fun x => ¬High a p x)
    have size : V.card + U.card = S.card := card_filter_add_card_filter_not _
    have v : 0 < V.card := card_pos.mpr ⟨_, mem_filter.mpr ⟨hb, high_multiple hp a⟩⟩
    have u : 0 < U.card := card_pos.mpr ⟨_, mem_filter.mpr ⟨ha, low_base ne⟩⟩
    have sv : V ⊂ S := ssubset_iff_of_subset (filter_subset _ _)
      |>.mpr ⟨a, ha, fun e => low_base ne (mem_filter.mp e).2⟩
    have su : U ⊂ S := ssubset_iff_of_subset (filter_subset _ _)
      |>.mpr ⟨_, hb, fun e => (mem_filter.mp e).2 (high_multiple hp a)⟩
    have sum := combine V.card U.card v u (by omega)
    rw [size] at sum
    exact (split_edges hp a).trans ((Nat.add_le_add
      (Nat.add_le_add (ih V sv (by omega)) (ih U su (by omega))) le_rfl).trans sum)

def sample : Finset ℕ := {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 42}

def pairs : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 3), (1, 5), (1, 7), (2, 6), (2, 10), (2, 14), (3, 6), (3, 15),
   (3, 21), (5, 10), (5, 15), (7, 14), (7, 21), (6, 30), (6, 42), (10, 30),
   (15, 30), (14, 42), (21, 42)}

lemma check : ∀ e ∈ pairs, e.1 ∈ sample ∧ e.2 ∈ sample ∧ e.1 ≠ 0 ∧
    (e.2 / e.1).Prime ∧ e.2 = e.2 / e.1 * e.1 := by decide +kernel

lemma lift_edges (T : Finset ℕ) (E : Finset (ℕ × ℕ))
    (ok : ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ 0 ∧ (e.2 / e.1).Prime ∧
      e.2 = e.2 / e.1 * e.1) :
    E.card ≤ (edges (T.image (Nat.cast : ℕ → ℝ))).card := by
  apply card_le_card_of_injOn (fun e : ℕ × ℕ => ((e.1 : ℝ), (e.2 : ℝ)))
  · rintro ⟨x, y⟩ he
    obtain ⟨ha, hb, ne, prime, mul⟩ := ok (x, y) he
    exact edge_iff.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb,
      Nat.cast_ne_zero.mpr ne, y / x, prime, by exact_mod_cast mul⟩
  · intro e _ f _ h
    exact Prod.ext (Nat.cast_injective (congrArg Prod.fst h))
      (Nat.cast_injective (congrArg Prod.snd h))

lemma construction :
    ∃ S : Finset ℝ, S.card = 12 ∧ 20 ≤ (edges S).card := by
  refine ⟨sample.image (Nat.cast : ℕ → ℝ), ?_, ?_⟩
  · rw [card_image_of_injective _ Nat.cast_injective]
    decide +kernel
  · rw [show 20 = pairs.card by decide +kernel]
    exact lift_edges sample pairs check

public theorem solution :
    IsGreatest {k | ∃ S : Finset ℝ, S.card = 12 ∧ (edges S).card = k} 20 := by
  have limit (S : Finset ℝ) (h : S.card = 12) : (edges S).card ≤ 20 := by
    have e := upper S h.le
    rw [h] at e
    exact e
  obtain ⟨S, size, lo⟩ := construction
  refine ⟨⟨S, size, le_antisymm (limit S size) lo⟩, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  exact limit T ht

end Bariz.Turkey.TST2024.P3
