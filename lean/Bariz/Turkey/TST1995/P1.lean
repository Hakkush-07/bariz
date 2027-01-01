module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1995, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h417050p2350225)

## Restatement

Given real numbers $b\ge a>0$, find all real solutions of the system
$$
x_{i+1}=x_i^2+2ax_i+b^2\qquad(1\le i\le n),\qquad x_{n+1}=x_1.
$$

## Solution

The map $F(t)=t^2+2at+b^2=(t+a)^2+b^2-a^2$ is nonnegative everywhere,
so all terms of a cycle are nonnegative. On this half-line $F$ is
strictly increasing. If $x_2>x_1$, the cycle increases strictly and
can never return to $x_1$. Likewise $x_2<x_1$ is impossible.

Thus the solutions are constant, with value a root of
$t^2+(2a-1)t+b^2=0$. Put $D=(1-2a)^2-4b^2$. If $D<0$ there is no
solution. Otherwise either value
$$
t=\frac{1-2a\pm\sqrt D}{2}
$$
gives a solution by direct substitution. $\square$

## Formalization

Indices run from $0$ through $n$, with the last entry repeating the first.
-/

namespace Bariz.Turkey.TST1995.P1

private lemma roots (a b t : ℝ) :
    t ^ 2 + 2 * a * t + b ^ 2 = t ↔
      let D := (1 - 2 * a) ^ 2 - 4 * b ^ 2
      0 ≤ D ∧ (t = (1 - 2 * a + √D) / 2 ∨ t = (1 - 2 * a - √D) / 2) := by
  let D := (1 - 2 * a) ^ 2 - 4 * b ^ 2
  have eq : t ^ 2 + 2 * a * t + b ^ 2 = t ↔ (2 * t - 1 + 2 * a) ^ 2 = D := by
    unfold D
    constructor <;> intro h <;> linarith
  rw [eq]
  constructor
  · intro e
    have hd : 0 ≤ D := by rw [← e]; exact sq_nonneg _
    rw [← Real.sq_sqrt hd] at e
    refine ⟨hd, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with f | f
    · left; linarith
    · right; linarith
  · rintro ⟨hd, rfl | rfl⟩ <;> linarith only [Real.sq_sqrt hd]

public theorem solution {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (x : ℕ → ℝ) :
    (x n = x 0 ∧ ∀ i < n, x i ^ 2 + 2 * a * x i + b ^ 2 = x (i + 1)) ↔
      let D := (1 - 2 * a) ^ 2 - 4 * b ^ 2
      0 ≤ D ∧ ∃ t, (t = (1 - 2 * a + √D) / 2 ∨ t = (1 - 2 * a - √D) / 2) ∧
        ∀ i ≤ n, x i = t := by
  constructor
  · rintro ⟨wrap, step⟩
    have image (i) (hi : i < n) : 0 ≤ x (i + 1) := by
      rw [← step _ hi]
      nlinarith [sq_nonneg (x i + a)]
    have base : 0 ≤ x 0 := by
      rw [← wrap, ← Nat.sub_add_cancel hn]
      exact image _ (by omega)
    have pos (i) (hi : i ≤ n) : 0 ≤ x i := by
      cases i with
      | zero => exact base
      | succ i => exact image i hi
    have mono (i j) (hi : i < n) (hj : j < n) (h : x i ≤ x j) :
        x (i + 1) ≤ x (j + 1) := by
      rw [← step _ hi, ← step _ hj]
      have := pos i hi.le
      gcongr
    have eq : x 1 = x 0 := by
      rcases le_total (x 0) (x 1) with up | down
      · have bound (i) (hi : i + 1 ≤ n) : x 1 ≤ x (i + 1) := by
          induction i with
          | zero => exact le_rfl
          | succ i ih => exact mono 0 (i + 1) hn hi (up.trans (ih (by omega)))
        have h := bound (n - 1) (by omega)
        rw [Nat.sub_add_cancel hn, wrap] at h
        exact le_antisymm h up
      · have bound (i) (hi : i + 1 ≤ n) : x (i + 1) ≤ x 1 := by
          induction i with
          | zero => exact le_rfl
          | succ i ih => exact mono (i + 1) 0 hi hn ((ih (by omega)).trans down)
        have h := bound (n - 1) (by omega)
        rw [Nat.sub_add_cancel hn, wrap] at h
        exact le_antisymm down h
    have e := (step 0 hn).trans eq
    obtain ⟨hd, root⟩ := (roots a b (x 0)).mp e
    refine ⟨hd, x 0, root, ?_⟩
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [← step i hi, ih (by omega), e]
  · rintro ⟨hd, t, root, eq⟩
    refine ⟨(eq n le_rfl).trans (eq 0 hn.le).symm, ?_⟩
    intro i hi
    rw [eq i hi.le, eq (i + 1) hi]
    exact (roots a b t).mpr ⟨hd, root⟩

end Bariz.Turkey.TST1995.P1
