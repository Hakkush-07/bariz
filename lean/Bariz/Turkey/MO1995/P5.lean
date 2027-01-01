module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Range

/-!
# Turkey Mathematical Olympiad 1995, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112714p640345)

## Restatement

For a finite set $A$ of integers, let $t(A)$ be its sum, with
$t(\varnothing)=0$. Find a set $X$ of positive integers such that
every integer $k$ has a unique representation
$$k=t(A)-t(B)$$
by an ordered pair of disjoint finite subsets $A,B$ of $X$.

## Solution

Take $X=\{1,3,9,27,\ldots\}$. Representations using the first $n$
powers give every integer from $-(3^n-1)/2$ to $(3^n-1)/2$ exactly
once. Indeed, for $n=0$ we have just $0$. When $3^n$ becomes available
we may put it in $B$, leave it out, or put it in $A$. This translates
the old interval by $-3^n$, $0$, or $3^n$. Since the old interval has
$3^n$ terms, these three intervals are disjoint and consecutive, as
required for the induction.

They eventually cover any prescribed integer. Any two proposed
representations use only finitely many powers between them, so the same
argument gives uniqueness. $\square$
-/

namespace Bariz.Turkey.MO1995.P5

open Finset

@[expose] public def X : Set ℤ := Set.range fun i : ℕ ↦ (3 : ℤ) ^ i

public def t (s : Finset ℤ) : ℤ := ∑ x ∈ s, x

private def powers (n : ℕ) : Finset ℤ := (range n).image fun i ↦ (3 : ℤ) ^ i

private lemma next (n : ℕ) : powers (n + 1) = insert (3 ^ n) (powers n) := by
  rw [powers, range_add_one, image_insert]
  rfl

private lemma fresh {n : ℕ} {s : Finset ℤ} (h : s ⊆ powers n) : 3 ^ n ∉ s := by
  intro hx
  obtain ⟨i, hi, e⟩ := mem_image.mp (h hx)
  exact (pow_lt_pow_right₀ (by decide : (1 : ℤ) < 3) (mem_range.mp hi)).ne e

private lemma cover (s : Finset ℤ) (h : ∀ x ∈ s, x ∈ X) : ∃ n, s ⊆ powers n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x s _ ih =>
    obtain ⟨i, rfl⟩ := h x (mem_insert_self _ _)
    obtain ⟨n, hn⟩ := ih fun y hy ↦ h y (mem_insert_of_mem hy)
    refine ⟨n + i + 1, insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
    · exact hn.trans (image_subset_image (range_mono (by omega : n ≤ n + i + 1)))

private lemma represent (n : ℕ) (k : ℤ) (lo : -(3 ^ n) < 2 * k) (hi : 2 * k < 3 ^ n) :
    ∃ a b : Finset ℤ, a ⊆ powers n ∧ b ⊆ powers n ∧ Disjoint a b ∧ t a - t b = k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at lo hi
    exact ⟨∅, ∅, empty_subset _, empty_subset _, by simp, by omega⟩
  | succ n ih =>
    rw [pow_succ] at lo hi
    rw [next]
    have odd : ¬ (2 : ℤ) ∣ 3 ^ n := by
      have h : Odd ((3 : ℤ) ^ n) := (by decide : Odd (3 : ℤ)).pow
      obtain ⟨i, hi⟩ := h
      omega
    by_cases big : 3 ^ n < 2 * k
    · obtain ⟨a, b, ha, hb, d, e⟩ := ih (k - 3 ^ n) (by omega) (by omega)
      refine ⟨insert (3 ^ n) a, b, insert_subset_insert _ ha, hb.trans (subset_insert _ _),
        disjoint_insert_left.mpr ⟨fresh hb, d⟩, ?_⟩
      rw [t, sum_insert (fresh ha)]
      unfold t at *
      omega
    by_cases small : 2 * k < -(3 ^ n)
    · obtain ⟨a, b, ha, hb, d, e⟩ := ih (k + 3 ^ n) (by omega) (by omega)
      refine ⟨a, insert (3 ^ n) b, ha.trans (subset_insert _ _), insert_subset_insert _ hb,
        disjoint_insert_right.mpr ⟨fresh ha, d⟩, ?_⟩
      unfold t at *
      rw [sum_insert (fresh hb)]
      omega
    obtain ⟨a, b, ha, hb, d, e⟩ := ih k (by omega) (by omega)
    exact ⟨a, b, ha.trans (subset_insert _ _), hb.trans (subset_insert _ _), d, e⟩

private lemma cut (s : Finset ℤ) (x : ℤ) :
    t s = t (s.erase x) + if x ∈ s then x else 0 := by
  by_cases h : x ∈ s
  · rw [ite_eq_left h]
    exact (sum_erase_add s id h).symm
  rw [ite_eq_right h, erase_eq_of_notMem h, add_zero]

private lemma bound {n : ℕ} {s : Finset ℤ} (h : s ⊆ powers n) :
    0 ≤ t s ∧ 2 * t s < 3 ^ n := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := by simpa [powers] using h
    simp [e, t]
  | succ n ih =>
    rw [next, subset_insert_iff] at h
    have := ih h
    rw [pow_succ, cut s (3 ^ n)]
    split <;> omega

private lemma top {n : ℕ} {a b : Finset ℤ}
    (ha : a.erase (3 ^ n) ⊆ powers n) (hb : b.erase (3 ^ n) ⊆ powers n)
    (d : Disjoint a b) : 3 ^ n ∈ a ↔ 3 ^ n < 2 * (t a - t b) := by
  have := bound ha
  have := bound hb
  have ex : 3 ^ n ∈ a → 3 ^ n ∉ b := fun hx ↦ disjoint_left.mp d hx
  rw [cut a (3 ^ n), cut b (3 ^ n)]
  constructor
  · intro hx
    rw [ite_eq_left hx, ite_eq_right (ex hx)]
    omega
  · intro h
    by_contra hx
    rw [ite_eq_right hx] at h
    split at h <;> omega

private lemma recover {s u : Finset ℤ} {x : ℤ} (h : x ∈ s ↔ x ∈ u)
    (e : s.erase x = u.erase x) : s = u := by
  by_cases hs : x ∈ s
  · exact (insert_erase hs).symm.trans ((congrArg (insert x) e).trans (insert_erase (h.mp hs)))
  rwa [erase_eq_of_notMem hs, erase_eq_of_notMem (mt h.mpr hs)] at e

private lemma unique (n : ℕ) {a b c d : Finset ℤ}
    (ha : a ⊆ powers n) (hb : b ⊆ powers n) (hc : c ⊆ powers n) (hd : d ⊆ powers n)
    (ab : Disjoint a b) (cd : Disjoint c d) (e : t a - t b = t c - t d) :
    a = c ∧ b = d := by
  induction n generalizing a b c d with
  | zero =>
    simp only [powers, range_zero, image_empty, subset_empty] at ha hb hc hd
    exact ⟨ha.trans hc.symm, hb.trans hd.symm⟩
  | succ n ih =>
    rw [next, subset_insert_iff] at ha hb hc hd
    have ac : 3 ^ n ∈ a ↔ 3 ^ n ∈ c := by rw [top ha hb ab, top hc hd cd, e]
    have bd : 3 ^ n ∈ b ↔ 3 ^ n ∈ d := by
      rw [top hb ha ab.symm, top hd hc cd.symm]
      omega
    rw [cut a (3 ^ n), cut b (3 ^ n), cut c (3 ^ n), cut d (3 ^ n)] at e
    simp only [ac, bd] at e
    obtain ⟨u, v⟩ := ih ha hb hc hd (ab.mono (erase_subset _ _) (erase_subset _ _))
      (cd.mono (erase_subset _ _) (erase_subset _ _)) (by omega)
    exact ⟨recover ac u, recover bd v⟩

public theorem solution : (∀ x ∈ X, 0 < x) ∧ ∀ k : ℤ, ∃! p : Finset ℤ × Finset ℤ,
    (∀ x ∈ p.1, x ∈ X) ∧ (∀ x ∈ p.2, x ∈ X) ∧ Disjoint p.1 p.2 ∧ t p.1 - t p.2 = k := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact pow_pos (by decide) _
  intro k
  let n := (2 * k).natAbs
  have big : (n : ℤ) < 3 ^ n := by
    exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3))
  obtain ⟨a, b, ha, hb, ab, e⟩ := represent n k (by unfold n at big ⊢; omega)
    (by unfold n at big ⊢; omega)
  have hx {s : Finset ℤ} (h : s ⊆ powers n) (x : ℤ) (hs : x ∈ s) : x ∈ X := by
    obtain ⟨i, _, hi⟩ := mem_image.mp (h hs)
    exact ⟨i, hi⟩
  refine ⟨(a, b), ⟨hx ha, hx hb, ab, e⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, cd, f⟩
  obtain ⟨m, hm⟩ := cover (a ∪ b ∪ (c ∪ d)) (by
    intro x h
    simp only [mem_union] at h
    exact h.elim (fun u ↦ u.elim (hx ha x) (hx hb x)) (fun u ↦ u.elim (hc x) (hd x)))
  simp only [union_subset_iff] at hm
  obtain ⟨u, v⟩ := unique m hm.2.1 hm.2.2 hm.1.1 hm.1.2 cd ab (f.trans e.symm)
  exact Prod.ext u v

end Bariz.Turkey.MO1995.P5
