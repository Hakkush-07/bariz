module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2012, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471793p2641385)

## Restatement

For sets $A,S$ of positive integers, call $A$ $S$-proper if there is a
positive integer $N$ such that for every $a\in A$ and $0\le b<a$ there
are $s_1,\ldots,s_n\in S$ with $1\le n\le N$ and
$$
b\equiv s_1+\cdots+s_n\pmod a.
$$
Find a set $S$ for which the primes are $S$-proper but the positive
integers are not.

## Solution

Take
$$
S=\{t\cdot 2^{k^2}: k\ge0,\ 1\le t\le k+1\}.
$$
For an odd prime $p$, take $k=p-1$. By Fermat's little theorem,
$2^{k^2}\equiv1\pmod p$, so $t=1,\ldots,p$ gives every residue.
Also $1,2\in S$, so one summand suffices for every prime.

Now fix $N\ge1$ and take $a=2^{(N+1)^2}$. All terms with $k>N$ vanish
modulo $a$. Each of the remaining terms is at most $(N+1)2^{N^2}$, so
the sum of at most $N$ such terms is bounded by
$$
N(N+1)2^{N^2}<2^{2N}2^{N^2}=\frac a2,
$$
since $N<2^N$. Thus the residue $a/2$ cannot be obtained. $\square$
-/

namespace Bariz.Turkey.TST2012.P9

@[expose] public def Proper (S A : Set ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ A, ∀ b < a,
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∃ s : Fin n → ℕ, (∀ i, s i ∈ S) ∧ b ≡ ∑ i, s i [MOD a]

@[expose] public def exampleSet : Set ℕ :=
  {s | ∃ k t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ s = t * 2 ^ (k ^ 2)}

private lemma primeResidues {p b : ℕ} (hp : p.Prime) (hb : b < p) :
    ∃ s ∈ exampleSet, b ≡ s [MOD p] := by
  by_cases ht : p = 2
  · subst p
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · exact ⟨2, ⟨1, 1, by decide, by decide, rfl⟩, by decide⟩
    · exact ⟨1, ⟨0, 1, by decide, by decide, rfl⟩, by decide⟩
  have h : 2 ^ ((p - 1) ^ 2) ≡ 1 [MOD p] := by
    have cop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm ht)
    rw [sq, pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp cop).pow (p - 1)
  obtain ⟨t, ht, hle, he⟩ : ∃ t, 1 ≤ t ∧ t ≤ p ∧ b ≡ t [MOD p] := by
    by_cases zero : b = 0
    · subst b
      exact ⟨p, hp.one_le, le_rfl, Nat.modulus_modEq_zero.symm⟩
    · exact ⟨b, by omega, hb.le, Nat.ModEq.refl _⟩
  refine ⟨_, ⟨p - 1, t, ht, by omega, rfl⟩, he.trans ?_⟩
  simpa using (h.mul_left t).symm

private lemma halfway (N : ℕ) : 2 ^ (2 * N) * 2 ^ (N ^ 2) < 2 ^ ((N + 1) ^ 2) := by
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

private lemma gap {N n : ℕ} (hn : n ≤ N) (s : Fin n → ℕ) (hs : ∀ i, s i ∈ exampleSet) :
    ¬ 2 ^ (2 * N) * 2 ^ (N ^ 2) ≡ ∑ i, s i [MOD 2 ^ ((N + 1) ^ 2)] := by
  intro h
  let a := 2 ^ ((N + 1) ^ 2)
  let b := 2 ^ (2 * N) * 2 ^ (N ^ 2)
  let t (i : Fin n) := s i % a
  have hb : b < a := halfway N
  have small (i : Fin n) : t i ≤ (N + 1) * 2 ^ (N ^ 2) := by
    obtain ⟨k, u, _, hu, he⟩ := hs i
    unfold t
    rw [he]
    by_cases hk : k ≤ N
    · exact (Nat.mod_le _ _).trans
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hk _)))
    · have d : a ∣ 2 ^ (k ^ 2) :=
        pow_dvd_pow _ (Nat.pow_le_pow_left (show N + 1 ≤ k by omega) _)
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d u)]
      exact Nat.zero_le _
  have total : ∑ i, t i < b := by
    calc
      _ ≤ ∑ _i : Fin n, (N + 1) * 2 ^ (N ^ 2) := Finset.sum_le_sum fun i _ => small i
      _ = n * (N + 1) * 2 ^ (N ^ 2) := by simp [mul_assoc]
      _ < b := by
        have hk : N < 2 ^ N := Nat.lt_two_pow_self
        unfold b
        rw [two_mul, pow_add]
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_lt_of_le (hn.trans_lt hk) hk (by positivity)) (by positivity)
  have ht : (∑ i, s i) ≡ ∑ i, t i [MOD a] := Nat.ModEq.sum fun i _ => by
    simp [Nat.ModEq, t]
  exact total.ne' ((h.trans ht).eq_of_lt_of_lt hb (total.trans hb))

public theorem solution :
    exampleSet ⊆ {x | 0 < x} ∧ Proper exampleSet {p | Nat.Prime p} ∧
    ¬ Proper exampleSet {x | 0 < x} := by
  refine ⟨?_, ⟨1, by decide, ?_⟩, ?_⟩
  · rintro _ ⟨k, t, ht, _, rfl⟩
    exact Nat.mul_pos ht (by positivity)
  · intro p hp b hb
    obtain ⟨s, hs, he⟩ := primeResidues hp hb
    exact ⟨1, by decide, le_rfl, fun _ => s, fun _ => hs, by simpa using he⟩
  · rintro ⟨N, _, h⟩
    have ha : 0 < 2 ^ ((N + 1) ^ 2) := by positivity
    obtain ⟨n, _, hn, s, hs, he⟩ := h _ ha _ (halfway N)
    exact gap hn s hs he

end Bariz.Turkey.TST2012.P9
