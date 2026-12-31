module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Turkey JBMO Team Selection Test 2018, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2043703p14471825)

## Restatement

Two distinct positive integers are called relatively consistent if the
larger one can be written as a sum of distinct positive divisors of the
smaller one. Prove that there exist $2018$ distinct positive integers any
two of which are relatively consistent.

## Solution

Start with $\{1\}$. Given any such set with largest element $M$, double
all its elements and adjoin $2M+1$.

Indeed, if $y$ is the sum of distinct divisors of $x$, doubling each term
writes $2y$ as a sum of distinct even divisors of $2x$. This also works
for $y=x$, since $x$ divides itself. Thus for every old element $x$ we
can write $2M$ as a sum of distinct even divisors of $2x$. Adding the
divisor $1$ gives the required representation of $2M+1$. Repeating this
step $2017$ times gives the desired set. $\square$
-/

namespace Bariz.Turkey.JTST2018.P2

open Finset

public def Represents (x y : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, 0 < d ∧ d ∣ x) ∧ ∑ d ∈ t, d = y

private lemma itself (x : ℕ) (hx : 0 < x) : Represents x x :=
  ⟨{x}, by simpa using hx, by simp⟩

private lemma double {x y : ℕ} (h : Represents x y) :
    Represents (2 * x) (2 * y) ∧ Represents (2 * x) (2 * y + 1) := by
  obtain ⟨t, hd, rfl⟩ := h
  let u := t.image (2 * ·)
  have hu : ∀ d ∈ u, 0 < d ∧ d ∣ 2 * x := by
    intro d h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact ⟨Nat.mul_pos (by decide) (hd e he).1, Nat.mul_dvd_mul_left _ (hd e he).2⟩
  have total : ∑ d ∈ u, d = 2 * ∑ d ∈ t, d := by
    unfold u
    rw [sum_image, mul_sum]
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have fresh : 1 ∉ u := by
    intro h
    obtain ⟨e, _, he⟩ := mem_image.mp h
    omega
  refine ⟨⟨u, hu, total⟩, insert 1 u, ?_, ?_⟩
  · intro d h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨by decide, one_dvd _⟩
    · exact hu d h
  · rw [sum_insert fresh, total, add_comm]

private theorem construct (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n + 1 ∧ (∀ x ∈ s, 0 < x) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≤ y → Represents x y := by
  induction n with
  | zero =>
    refine ⟨{1}, rfl, by simp, ?_⟩
    simpa using itself 1 (by decide)
  | succ n ih =>
    obtain ⟨s, size, pos, pairs⟩ := ih
    have ne : s.Nonempty := card_pos.mp (by omega)
    let m := s.max' ne
    have bound (x) (hx : x ∈ s) : x ≤ m := le_max' s x hx
    let t := s.image (2 * ·)
    have old (x) (hx : x ∈ t) : ∃ a ∈ s, x = 2 * a ∧ x ≤ 2 * m := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact ⟨a, ha, rfl, Nat.mul_le_mul_left _ (bound a ha)⟩
    have fresh : 2 * m + 1 ∉ t := fun h => by
      obtain ⟨_, _, _, hle⟩ := old _ h
      omega
    refine ⟨insert (2 * m + 1) t, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, card_image_of_injective _ (by
        intro a b h
        change 2 * a = 2 * b at h
        omega), size]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      obtain ⟨a, ha, rfl, _⟩ := old x hx
      exact Nat.mul_pos (by decide) (pos a ha)
    · intro x hx y hy le
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with rfl | hy
        · exact itself _ (by omega)
        obtain ⟨_, _, _, hle⟩ := old _ hy
        omega
      obtain ⟨a, ha, rfl, _⟩ := old x hx
      rcases mem_insert.mp hy with rfl | hy
      · exact (double (pairs a ha m (max'_mem s ne) (bound a ha))).2
      obtain ⟨b, hb, rfl, _⟩ := old y hy
      exact (double (pairs a ha b hb (by omega))).1

public theorem solution :
    ∃ s : Finset ℕ, s.card = 2018 ∧ (∀ x ∈ s, 0 < x) ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → Represents x y := by
  obtain ⟨s, size, pos, pairs⟩ := construct 2017
  exact ⟨s, size, pos, fun x hx y hy lt => pairs x hx y hy lt.le⟩

end Bariz.Turkey.JTST2018.P2
