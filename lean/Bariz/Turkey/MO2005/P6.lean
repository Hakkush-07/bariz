module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.ModEq

/-!
# Turkey Mathematical Olympiad 2005, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h375201p2070780)

## Restatement

An integer sequence $a_1,a_2,\ldots$ satisfies the following rule for every
sufficiently large $n$. The term $a_n$ is the number of indices $i<n$ for
which $i+a_i\ge n$. What is the largest possible number of distinct integers
that occur infinitely often?

## Solution

**Answer.** Two. The sequence $2,1,2,1,\ldots$ satisfies the rule from
the third term onwards.

An upper bound for the initial terms is also an upper bound for the rest.
Indeed, if all earlier terms are at most $B$, only the last $B$ of them
can contribute to the next term.

Let $M$ be the least eventual nonnegative upper bound. We may assume
$M\ge2$, since the terms are eventually nonnegative. For sufficiently
large $i$, only the terms from $i$ to $i+M-1$ can contribute to $a_{i+M}$.
In particular $a_{i+M}=M$ implies $a_i=M$. In each residue class modulo
$M$ we can therefore lose the value $M$ at most once. After the last such
loss, $a_i=M$ also implies $a_{i+M}=M$.

Suppose a term at most $M-2$ occurs after a term equal to $M$ in this tail.
Choose $i<j$ with $a_i=M$, $a_j\le M-2$ and $j-i$ minimal.
If $a_{j-1}=M$, then $a_{j+M-1}=M$, impossible since $a_j$ does not
contribute. Thus neither $a_{j-1}$ nor $a_j$ contributes to $a_{j+M-1}$,
so $a_{j+M-1}\le M-2$. But $a_{i+M}=M$, contradicting minimality.
Only $M-1$ and $M$ can occur infinitely often. $\square$

## Formalization

We number the terms from zero, which leaves the recurrence unchanged.
-/

namespace Bariz.Turkey.MO2005.P6

open Finset

@[expose] public def active (a : ℕ → ℤ) (n : ℕ) :=
  (range n).filter fun (i : ℕ) => (n : ℤ) ≤ i + a i

public def Rule (a : ℕ → ℤ) := ∃ N, ∀ n ≥ N, a n = #(active a n)

public def Repeated (a : ℕ → ℤ) := {x | ∀ N, ∃ i ≥ N, a i = x}

variable {a : ℕ → ℤ}

private lemma bounded (h : Rule a) : ∃ M : ℕ, ∃ N, ∀ i ≥ N, a i ≤ M := by
  obtain ⟨N, h⟩ := h
  let B := (range N).sup fun i => (a i).toNat
  refine ⟨B, 0, fun n _ => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n N with small | big
    · have : (a n).toNat ≤ B := le_sup (f := fun i => (a i).toNat) (mem_range.mpr small)
      omega
    have sub : active a n ⊆ Ico (n - B) n := by
      intro i hi
      obtain ⟨r, e⟩ := mem_filter.mp hi
      have := ih i (mem_range.mp r)
      exact mem_Ico.mpr ⟨by omega, mem_range.mp r⟩
    have count := card_le_card sub
    rw [Nat.card_Ico] at count
    rw [h n big]
    omega

/-- For large i, a term at i+M counts only positions in [i,i+M). -/
private lemma window (h : Rule a) {M N : ℕ} (bound : ∀ i ≥ N, a i ≤ M) :
    ∃ K ≥ N, ∀ i ≥ K, a (i + M) = #(active a (i + M)) ∧
      active a (i + M) ⊆ Ico i (i + M) := by
  obtain ⟨L, h⟩ := h
  let B := (range N).sup fun i => (a i).toNat
  refine ⟨N + B + L, by omega, fun i hi => ⟨h _ (by omega), ?_⟩⟩
  intro j hj
  obtain ⟨r, e⟩ := mem_filter.mp hj
  refine mem_Ico.mpr ⟨?_, mem_range.mp r⟩
  rcases lt_or_ge j N with small | big
  · have : (a j).toNat ≤ B := le_sup (f := fun t => (a t).toNat) (mem_range.mpr small)
    omega
  · have := bound j big
    omega

/-- A transition from true to false can happen only once per residue class. -/
private lemma stable {P : ℕ → Prop} {M K : ℕ} (pos : 0 < M)
    (back : ∀ i ≥ K, P (i + M) → P i) :
    ∃ L ≥ K, ∀ i ≥ L, P i → P (i + M) := by
  classical
  let bad := {i | K ≤ i ∧ P i ∧ ¬P (i + M)}
  have unique (i j : ℕ) (hi : i ∈ bad) (hj : j ∈ bad) (le : i ≤ j)
      (eq : i % M = j % M) : i = j := by
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' le).mp eq
    have later (n) (p : P (i + M * n)) : n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc] at p
        have e := ih (back _ (hi.1.trans (Nat.le_add_right _ _)) p)
        subst n
        exact (hi.2.2 (by simpa using p)).elim
    have : i + M * t = j := by omega
    have zero := later t (this.symm ▸ hj.2.1)
    simpa [zero] using this
  have finite : bad.Finite := by
    refine Set.Finite.of_injOn (f := fun i => i % M) (t := ↑(range M))
      (fun i _ => mem_range.mpr (Nat.mod_lt i pos)) ?_ (finite_toSet _)
    intro i hi j hj eq
    rcases le_total i j with l | l
    · exact unique i j hi hj l eq
    · exact (unique j i hj hi l eq.symm).symm
  refine ⟨K + finite.toFinset.sup id + 1, by omega, fun i hi p => ?_⟩
  by_contra no
  have m : i ∈ bad := ⟨by omega, p, no⟩
  have : i ≤ finite.toFinset.sup id := le_sup (f := id) (finite.mem_toFinset.mpr m)
  omega

private lemma two (h : Rule a) :
    ∃ x y : ℤ, Repeated a ⊆ {x, y} := by
  classical
  let M := Nat.find (bounded h)
  obtain ⟨N, bound⟩ := show ∃ N, ∀ i ≥ N, a i ≤ M from Nat.find_spec (bounded h)
  obtain ⟨K, kn, W⟩ := window h bound
  by_cases small : M < 2
  · obtain ⟨T, rule⟩ := h
    refine ⟨0, 1, fun x hx => ?_⟩
    obtain ⟨i, hi, eq⟩ := hx (T + N)
    have := rule i (by omega)
    have := bound i (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have full (i) (hi : K ≤ i) (big : a (i + M) = M) :
      active a (i + M) = Ico i (i + M) := by
    obtain ⟨count, sub⟩ := W i hi
    refine eq_of_subset_of_card_le sub ?_
    rw [Nat.card_Ico]
    omega
  obtain ⟨L, lk, step⟩ := stable (P := fun i => a i = M) (K := K) (M := M)
    (by omega) (by
      intro i hi big
      have hit : i ∈ active a (i + M) := by rw [full i hi big]; simp; omega
      have := (mem_filter.mp hit).2
      have := bound i (by omega)
      omega)
  have near (d i : ℕ) (hi : L ≤ i) (hit : a i = M) : (M : ℤ) - 1 ≤ a (i + d) := by
    induction d generalizing i with
    | zero => simp [hit]
    | succ d ih =>
      by_contra low
      rw [← Nat.add_assoc] at low
      let j := i + d
      have out : j + 1 ∉ active a (j + M) := by
        intro h'
        have e := (mem_filter.mp h').2
        dsimp [j] at e
        omega
      have jm : a j ≠ M := by
        intro high
        apply out
        rw [full j (by unfold j; omega) (step j (by unfold j; omega) high), mem_Ico]
        omega
      have skipped : j ∉ active a (j + M) := by
        intro h'
        have := (mem_filter.mp h').2
        have := bound j (by unfold j; omega)
        omega
      obtain ⟨count, sub⟩ := W j (by unfold j; omega)
      have smaller : active a (j + M) ⊆ Ico (j + 2) (j + M) := by
        intro v hv
        have := mem_Ico.mp (sub hv)
        have : v ≠ j := fun e => skipped (e ▸ hv)
        have : v ≠ j + 1 := fun e => out (e ▸ hv)
        rw [mem_Ico]
        omega
      have few := card_le_card smaller
      rw [Nat.card_Ico] at few
      have many := ih (i + M) (by omega) (step i hi hit)
      rw [show i + M + d = j + M by unfold j; omega] at many
      omega
  have occurs : ∃ i ≥ L, a i = M := by
    by_contra! no
    have smaller : ∃ N, ∀ i ≥ N, a i ≤ ((M - 1 : ℕ) : ℤ) := by
      refine ⟨L, fun i hi => ?_⟩
      have := no i hi
      have := bound i (by omega)
      omega
    have : M ≤ M - 1 := Nat.find_min' (bounded h) smaller
    omega
  obtain ⟨i, hi, hit⟩ := occurs
  refine ⟨M, M - 1, fun x hx => ?_⟩
  obtain ⟨n, hn, eq⟩ := hx i
  have := bound n (by omega)
  have e := near (n - i) i hi hit
  rw [Nat.add_sub_of_le hn] at e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private def exampleSeq (n : ℕ) : ℤ := if n % 2 = 0 then 2 else 1

private lemma exampleRule : Rule exampleSeq := by
  refine ⟨2, fun n hn => ?_⟩
  have eq : active exampleSeq n =
      if n % 2 = 0 then {n - 2, n - 1} else {n - 1} := by
    apply Finset.ext
    intro i
    rw [active, mem_filter, mem_range]
    unfold exampleSeq
    split_ifs <;> simp only [mem_insert, mem_singleton] <;> omega
  rw [eq]
  unfold exampleSeq
  split <;> simp [show n - 2 ≠ n - 1 by omega]

public theorem solution :
    (∀ a, Rule a → (Repeated a).Finite ∧ (Repeated a).ncard ≤ 2) ∧
    ∃ a, Rule a ∧ (Repeated a).ncard = 2 := by
  have upper (a) (h : Rule a) : (Repeated a).Finite ∧ (Repeated a).ncard ≤ 2 := by
    obtain ⟨x, y, sub⟩ := two h
    refine ⟨((Set.finite_singleton y).insert x).subset sub,
      (Set.ncard_le_ncard sub).trans ?_⟩
    by_cases eq : x = y
    · simp [eq]
    · exact (Set.ncard_pair eq).le
  refine ⟨upper, exampleSeq, exampleRule, le_antisymm (upper _ exampleRule).2 ?_⟩
  have sub : ({1, 2} : Set ℤ) ⊆ Repeated exampleSeq := by
    intro x hx N
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨2 * N + 1, by omega, by unfold exampleSeq; split <;> omega⟩
    · exact ⟨2 * N, by omega, by unfold exampleSeq; split <;> omega⟩
  exact (Set.ncard_pair (show (1 : ℤ) ≠ 2 by decide)).symm.le.trans
    (Set.ncard_le_ncard sub (upper _ exampleRule).1)

end Bariz.Turkey.MO2005.P6
