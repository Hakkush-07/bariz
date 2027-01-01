module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2007, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h143105p810854)

## Restatement

Find all positive odd integers $n$ for which $n^4$ can be written as a sum
of the squares of $n$ odd integers.

## Solution

**Answer.** $n\equiv1\pmod8$.

Every odd square is $1$ modulo $8$, so $1\equiv n^4\equiv n\pmod8$.

Conversely, $n=1$ clearly works. For $n\equiv1\pmod8$ with $n\ge9$, use
Lagrange's four-square theorem to write
$$
\frac{n^4-n}{8}=a^2+b^2+c^2+d^2.
$$
Take the four pairs $1\pm2a,1\pm2b,1\pm2c,1\pm2d$ and $n-8$ copies of $1$.
Their squares sum to $n^4$ since $(1+2x)^2+(1-2x)^2=2+8x^2$. $\square$
-/

namespace Bariz.Turkey.TST2007.P5

private lemma residue {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have h : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
  rw [h]
  obtain ⟨l, hl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
  rcases hl with rfl | rfl
  · rw [show 4 * (2 * l) * (2 * l + 1) = 8 * (l * (2 * l + 1)) by ring]
    omega
  · rw [show 4 * (2 * l + 1) * (2 * l + 1 + 1) = 8 * ((2 * l + 1) * (l + 1)) by ring]
    omega

private def Sum (n : ℕ) (s : ℤ) :=
  ∃ f : Fin n → ℤ, (∀ i, Odd (f i)) ∧ ∑ i, f i ^ 2 = s

private lemma add_pair {n : ℕ} {s : ℤ} (h : Sum n s) (x : ℤ) :
    Sum (n + 2) (s + 2 + 8 * x ^ 2) := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨Fin.cons (2 * x + 1) (Fin.cons (2 * (-x) + 1) f), ?_, ?_⟩
  · refine Fin.cases ?_ (Fin.cases ?_ ?_)
    · exact ⟨x, rfl⟩
    · exact ⟨-x, rfl⟩
    · simpa using hf
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hs]
    ring

public theorem solution (n : ℕ) (odd : Odd n) :
    (∃ f : Fin n → ℤ, (∀ i, Odd (f i)) ∧ ∑ i, f i ^ 2 = (n : ℤ) ^ 4) ↔ n % 8 = 1 := by
  constructor
  · rintro ⟨f, hf, eq⟩
    have h : ∀ i, 8 ∣ f i ^ 2 - 1 := fun i => by have := residue (hf i); omega
    have hd := Finset.dvd_sum (s := Finset.univ) fun i _ => h i
    simp [Finset.sum_sub_distrib, eq] at hd
    have ho : Odd (n : ℤ) := by exact_mod_cast odd
    have h4 := residue (show Odd ((n : ℤ) ^ 2) from ho.pow)
    rw [← pow_mul] at h4
    norm_num at h4
    omega
  · intro hn
    by_cases h : n = 1
    · subst n
      exact ⟨fun _ => 1, fun _ => odd_one, by simp⟩
    have hd : 8 ∣ n ^ 4 - n := by
      have h4 : n ^ 4 % 8 = 1 := by rw [Nat.pow_mod, hn]
      omega
    obtain ⟨m, hm⟩ := hd
    have le : n ≤ n ^ 4 := Nat.le_self_pow (by decide) _
    obtain ⟨a, b, c, d, eq⟩ := Nat.sum_four_squares m
    have base : Sum (n - 8) ((n : ℤ) - 8) :=
      ⟨fun _ => 1, fun _ => odd_one, by simp; omega⟩
    have z := add_pair (add_pair (add_pair (add_pair base a) b) c) d
    have eq' : (n : ℤ) ^ 4 = n + 8 *
        ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
      exact_mod_cast (show n ^ 4 = n + 8 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) by omega)
    rw [show n - 8 + 2 + 2 + 2 + 2 = n by omega] at z
    change Sum n _
    convert z using 1
    linarith

end Bariz.Turkey.TST2007.P5
