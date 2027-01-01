module

public import Mathlib.Logic.Function.Iterate

/-!
# Turkey Junior Mathematical Olympiad 2009, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517364p2910527)

## Restatement

Each of $n$ squares in a row contains a zero or a one. At each step we
simultaneously write a one in every square that currently contains a zero
or has exactly one neighbour containing a one. We write a zero in all
other squares. Find all positive integers $n$ for which every initial
row eventually becomes all zeros.

## Solution

**Answer.** $n=1$.

A single square alternates between zero and one. For $n=2$ or $3$ the
two alternating rows turn into each other.

For $n\ge4$, start with a zero at the left end and ones elsewhere. After
one step the only ones are in the first two squares and the last square.
After another step the original row is reversed. By symmetry two more
steps bring us back to the starting row. None of these rows consists
entirely of zeros. $\square$
-/

namespace Bariz.Turkey.JMO2009.P2

/-- The true entries record ones in squares 1 through n. -/
@[expose] public def step (n : ℕ) (s : ℕ → Prop) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n ∧ (¬s i ∨ ¬((1 < i ∧ s (i - 1)) ↔ (i < n ∧ s (i + 1))))

@[expose] public def Clears (n : ℕ) : Prop :=
  ∀ s : ℕ → Prop, ∃ k : ℕ, ∀ i, 1 ≤ i → i ≤ n → ¬(step n)^[k] s i

private lemma loop {n : ℕ} (a b c d : ℕ → Prop)
    (ab : step n a = b) (bc : step n b = c) (cd : step n c = d) (da : step n d = a)
    (ha : ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i) (hb : ∃ i, 1 ≤ i ∧ i ≤ n ∧ b i)
    (hc : ∃ i, 1 ≤ i ∧ i ≤ n ∧ c i) (hd : ∃ i, 1 ≤ i ∧ i ≤ n ∧ d i) : ¬Clears n := by
  intro h
  obtain ⟨k, hk⟩ := h a
  have orbit (t : ℕ) : (step n)^[t] a = a ∨ (step n)^[t] a = b ∨
      (step n)^[t] a = c ∨ (step n)^[t] a = d := by
    induction t with
    | zero => exact .inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      grind only
  rcases orbit k with e | e | e | e <;> rw [e] at hk <;> grind only

public theorem solution (n : ℕ) (hn : 1 ≤ n) : Clears n ↔ n = 1 := by
  constructor
  · intro h
    by_contra ne
    by_cases small : n ≤ 3
    · let a := fun i : ℕ => i = 1 ∨ (n = 3 ∧ i = 3)
      let b := fun i : ℕ => i = 2
      have ab : step n a = b := by funext i; apply propext; unfold step a b; omega
      have ba : step n b = a := by funext i; apply propext; unfold step b a; omega
      have ha : ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i := ⟨1, by decide, hn, .inl rfl⟩
      have hb : ∃ i, 1 ≤ i ∧ i ≤ n ∧ b i := ⟨2, by decide, by omega, rfl⟩
      exact loop a b a b ab ba ab ba ha hb ha hb h
    let a := fun i : ℕ => 2 ≤ i ∧ i ≤ n
    let b := fun i : ℕ => i = 1 ∨ i = 2 ∨ i = n
    let c := fun i : ℕ => 1 ≤ i ∧ i < n
    let d := fun i : ℕ => i = 1 ∨ i + 1 = n ∨ i = n
    refine loop a b c d ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · funext i; apply propext; unfold step a b; omega
    · funext i; apply propext; unfold step b c; omega
    · funext i; apply propext; unfold step c d; omega
    · funext i; apply propext; unfold step d a; omega
    · exact ⟨2, by omega, by omega, Nat.le_refl _, by omega⟩
    · exact ⟨1, by omega, hn, .inl rfl⟩
    · exact ⟨1, by omega, hn, Nat.le_refl _, by omega⟩
    · exact ⟨1, by omega, hn, .inl rfl⟩
  · rintro rfl s
    by_cases h : s 1
    · refine ⟨1, fun i hi hj => ?_⟩
      have : i = 1 := by omega
      subst i
      simp [step, h]
    · refine ⟨0, fun i hi hj => ?_⟩
      have : i = 1 := by omega
      exact this.symm ▸ h

end Bariz.Turkey.JMO2009.P2
