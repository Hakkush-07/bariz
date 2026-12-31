module

public import Mathlib.Data.Int.Init

import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2025, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3734791p36720228)

## Restatement

Find all positive integers $n$ for which $3n^3-7n^2-15n+35$ is a perfect square.

## Solution

**Answer.** $n=1,2$.

The values at $n=1,2$ are $16,1$, respectively. For $n\ge 3$ suppose
$$
z^2=(n^2-5)(3n-7)=ab.
$$
Writing $g=\gcd(a,b)$, the identity $9a-(3n+7)b=4$ gives $g\in\{1,2,4\}$.
Also
$$
\gcd(a,z)^2=\gcd(a^2,z^2)=\gcd(a^2,ab)=ag.
$$

If $g=2$, then $2(n^2-5)$ is a square. Its only residues modulo $16$ are
$6,8,14$, none of which is a square. For $n=3$ the original expression is $8$, so this
value is excluded as well.

For $g=1$ or $4$, the number $n^2-5$ must itself be a square. But for $n\ge4$,
$$
(n-1)^2<n^2-5<n^2.
$$
Thus the only solutions are $1$ and $2$. $\square$
-/

namespace Bariz.Turkey.JMO2025.P3

lemma gcd_squares (a b : ℕ) : Nat.gcd (a ^ 2) (b ^ 2) = Nat.gcd a b ^ 2 := by
  obtain ⟨u, v, coprime, ha, hb⟩ := Nat.exists_coprime a b
  calc
    _ = Nat.gcd ((u * Nat.gcd a b) ^ 2) ((v * Nat.gcd a b) ^ 2) :=
      congrArg₂ Nat.gcd (congrArg (· ^ 2) ha) (congrArg (· ^ 2) hb)
    _ = _ := by
      rw [mul_pow, mul_pow, Nat.gcd_mul_right, (coprime.pow 2 2).gcd_eq_one, one_mul]

/-- If ab = z² with a nonnegative, then a gcd(a,b) is itself a square.
Take the gcd of a² and z² to see this directly. -/
lemma square_factor {a b z : ℤ} (ha : 0 ≤ a) (h : a * b = z ^ 2) :
    (Int.gcd a z : ℤ) ^ 2 = a * Int.gcd a b := by
  have eq : Int.gcd a z ^ 2 = a.natAbs * Int.gcd a b := by
    calc
      _ = Int.gcd (a ^ 2) (z ^ 2) := by
        rw [Int.gcd_eq_natAbs, Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_pow, gcd_squares]
      _ = _ := by rw [← h, sq, Int.gcd_mul_left]
  rw [← Nat.cast_pow, eq, Nat.cast_mul, Int.natAbs_of_nonneg ha]

/-- The factors have no common divisor beyond 1, 2 or 4. -/
lemma gcd_choices (n : ℤ) :
    let g := Int.gcd (n ^ 2 - 5) (3 * n - 7)
    g = 1 ∨ g = 2 ∨ g = 4 := by
  intro g
  have hd : g ∣ 4 := Int.gcd_dvd_iff.mpr ⟨9, -(3 * n + 7), by ring⟩
  have le := Nat.le_of_dvd (by decide : 0 < 4) hd
  clear_value g
  interval_cases g <;> first | decide | contradiction

/-- Twice the quadratic factor is never a square, as seen modulo 16. -/
lemma not_twice (n z : ℤ) : z ^ 2 ≠ (n ^ 2 - 5) * 2 := by
  have check : ∀ a b : ZMod 16, b ^ 2 ≠ (a ^ 2 - 5) * 2 := by decide
  intro h
  have eq := congrArg (fun x : ℤ => (x : ZMod 16)) h
  apply check n z
  push_cast at eq
  exact eq

/-- For n ≥ 4 the number n² − 5 lies strictly between consecutive squares. -/
lemma between_squares {n z : ℤ} (hn : 4 ≤ n) (h : z ^ 2 = n ^ 2 - 5) : False := by
  have lo : n - 1 < (z.natAbs : ℤ) := by
    rw [← sq_lt_sq₀ (by omega : 0 ≤ n - 1) (by omega : 0 ≤ (z.natAbs : ℤ)), Int.natAbs_sq]
    linarith
  have hi : (z.natAbs : ℤ) < n := by
    rw [← sq_lt_sq₀ (by omega : 0 ≤ (z.natAbs : ℤ)) (by omega : 0 ≤ n), Int.natAbs_sq]
    linarith
  omega

lemma remove_four {a z : ℤ} (h : z ^ 2 = a * 4) : ∃ w : ℤ, w ^ 2 = a := by
  have he : Even (z ^ 2) := h.symm ▸ Int.even_mul.mpr (Or.inr ⟨2, by decide⟩)
  obtain ⟨w, hw⟩ := (Int.even_pow.mp he).1
  rw [hw] at h
  exact ⟨w, by linarith⟩

lemma no_large_solution {n z : ℤ} (hn : 3 ≤ n) (h : (n ^ 2 - 5) * (3 * n - 7) = z ^ 2) :
    False := by
  rcases hn.eq_or_lt with rfl | gt
  · exact not_twice 3 z (by linarith)
  have sq := square_factor (by nlinarith : 0 ≤ n ^ 2 - 5) h
  rcases gcd_choices n with one | two | four
  · rw [one, Nat.cast_one, mul_one] at sq
    exact between_squares (by omega) sq
  · rw [two] at sq
    exact not_twice _ _ sq
  · rw [four] at sq
    obtain ⟨w, hw⟩ := remove_four sq
    exact between_squares (by omega) hw

public theorem solution (n : ℤ) (hn : 0 < n) :
    (∃ z : ℤ, 3 * n ^ 3 - 7 * n ^ 2 - 15 * n + 35 = z ^ 2) ↔ n = 1 ∨ n = 2 := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra ne
    apply no_large_solution (n := n) (z := z) (by omega)
    rw [← hz]
    ring
  · rintro (rfl | rfl)
    · exact ⟨4, by decide⟩
    · exact ⟨1, by decide⟩

end Bariz.Turkey.JMO2025.P3
