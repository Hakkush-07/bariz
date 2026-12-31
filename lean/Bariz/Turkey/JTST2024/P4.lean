module

public import Mathlib.NumberTheory.Divisors

import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2024, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3318999p30687774)

## Restatement

Let $n$ be a positive integer with $d(n)$ positive divisors. Suppose these
divisors leave pairwise distinct remainders modulo $d(n)+1$. Prove that
$d(n)+1$ is either prime or equal to $4$.

## Solution

Put $m=d(n)+1$. If $m\mid n$, then $m$ and $n$ both leave remainder zero,
so $m=n$. For $n\ge 5$, neither $n-1$ nor $n-2$ divides $n$, contradicting
$d(n)=n-1$. Hence $2\le m\le4$, as desired.

Suppose $m\nmid n$. The $m-1$ remainders are then exactly $1,\ldots,m-1$.
If $m$ is composite, write $m=pq$ with $p$ prime and $q>1$. Some divisor
leaves remainder $p$, so $p\mid n$. Exactly $q-1$ divisors are multiples of
$p$, corresponding to the remainders $p,2p,\ldots,(q-1)p$.

Now every divisor $a$ of $n$ satisfies either $p\mid a$ or $p\mid n/a$.
Consequently $m-1=d(n)\le 2(q-1)\le m-2$, a contradiction. $\square$
-/

namespace Bariz.Turkey.JTST2024.P4

open Finset

/-- At least one member of each complementary pair is divisible by p. -/
lemma cover (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (div : p ∣ n) :
    n.divisors.card ≤ 2 * (n.divisors.filter fun a => p ∣ a).card := by
  let S := n.divisors.filter fun a => p ∣ a
  have sub : n.divisors ⊆ S ∪ S.image (n / ·) := by
    intro a ha
    have da := (Nat.mem_divisors.mp ha).1
    rw [mem_union]
    rcases hp.dvd_mul.mp (show p ∣ a * (n / a) by rwa [Nat.mul_div_cancel' da]) with h | h
    · exact Or.inl (mem_filter.mpr ⟨ha, h⟩)
    · have mem := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd da, hn.ne'⟩
      exact Or.inr (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem, h⟩, Nat.div_div_self da hn.ne'⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Distinct nonzero residues leave room for at most q−1 multiples of p. -/
lemma capacity {n p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (miss : ¬p * q ∣ n) (inj : Set.InjOn (· % (p * q)) (↑n.divisors : Set ℕ)) :
    (n.divisors.filter fun a => p ∣ a).card ≤ q - 1 := by
  have repr (a : ℕ) (ha : a ∈ n.divisors.filter fun a => p ∣ a) :
      ∃ i ∈ Ico 1 q, a % (p * q) = p * i := by
    obtain ⟨da, pa⟩ := mem_filter.mp ha
    obtain ⟨i, hi⟩ := (Nat.dvd_mod_iff (dvd_mul_right p q)).mpr pa
    have nz : a % (p * q) ≠ 0 := fun h =>
      miss ((Nat.dvd_of_mod_eq_zero h).trans (Nat.mem_divisors.mp da).1)
    have lt := Nat.mod_lt a (Nat.mul_pos hp hq)
    rw [hi] at lt nz
    exact ⟨i, mem_Ico.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at nz),
      (Nat.lt_of_mul_lt_mul_left lt)⟩, hi⟩
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun a => a % (p * q) / p)
  · intro a ha
    obtain ⟨i, hi, eq⟩ := repr a ha
    change a % (p * q) / p ∈ Ico 1 q
    rwa [eq, Nat.mul_div_cancel_left _ hp]
  · intro a ha b hb eq
    obtain ⟨i, _, ei⟩ := repr a ha
    obtain ⟨j, _, ej⟩ := repr b hb
    simp only [ei, ej, Nat.mul_div_cancel_left _ hp] at eq
    exact inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 (by simp only [ei, ej, eq])

public theorem solution (n : ℕ) (hn : 0 < n)
    (inj : Set.InjOn (· % (n.divisors.card + 1)) (↑n.divisors : Set ℕ)) :
    (n.divisors.card + 1).Prime ∨ n.divisors.card + 1 = 4 := by
  let m := n.divisors.card + 1
  have size : n.divisors.card + 1 = m := rfl
  change Set.InjOn (· % m) _ at inj
  have hm : 2 ≤ m := Nat.succ_le_succ
    (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
  by_cases div : m ∣ n
  · have eq : m = n := inj (Nat.mem_divisors.mpr ⟨div, hn.ne'⟩)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩) (by simp [Nat.mod_eq_zero_of_dvd div])
    have small : m ≤ 4 := by
      by_contra! h
      have sub : n.divisors ⊆ insert n (Icc 1 (n - 3)) := by
        intro a ha
        have da := (Nat.mem_divisors.mp ha).1
        have pos := Nat.pos_of_dvd_of_pos da hn
        rw [mem_insert, mem_Icc]
        by_cases lt : n < 2 * a
        · exact Or.inl (Nat.eq_of_dvd_of_lt_two_mul hn.ne' da lt).symm
        · exact Or.inr ⟨pos, by omega⟩
      have bound := (card_le_card sub).trans (card_insert_le _ _)
      rw [Nat.card_Icc] at bound
      omega
    rw [size]
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with h | h | h <;> rw [h] <;> decide
  left
  rw [size]
  by_contra h
  obtain ⟨p, hp, dp⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have lt : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dp) (by rintro rfl; exact h hp)
  have all : n.divisors.image (· % m) = Ico 1 m := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
      exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun e =>
        div ((Nat.dvd_of_mod_eq_zero e).trans (Nat.mem_divisors.mp ha).1)),
        Nat.mod_lt _ (by omega)⟩
    · rw [Nat.card_Ico, card_image_of_injOn inj]
      omega
  obtain ⟨a, da, ea⟩ := mem_image.mp (all.symm ▸ mem_Ico.mpr ⟨hp.pos, lt⟩ :
    p ∈ n.divisors.image (· % m))
  have pn : p ∣ n := ((Nat.dvd_mod_iff dp).mp (show p ∣ a % m by rw [ea])).trans
    (Nat.mem_divisors.mp da).1
  obtain ⟨q, hq⟩ := dp
  rw [hq] at div inj size
  have pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have bound := (cover n p hn hp pn).trans (Nat.mul_le_mul_left 2 (capacity hp.pos pos div inj))
  have two := Nat.mul_le_mul_right q hp.two_le
  omega

end Bariz.Turkey.JTST2024.P4
