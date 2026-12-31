module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 1, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191645p5815092)

## Restatement

Let $m$ be real. The roots $x_1,x_2$ of
$$
x^2+(m-4)x+(m^2-3m+3)=0
$$
satisfy $x_1^2+x_2^2=6$. Find all $m$ if the roots are real.
What if complex roots are allowed?

## Solution

**Answer.** $m=-1+\sqrt5$ for real roots. If complex roots are allowed,
$m=-1-\sqrt5$ works as well.

The question specifies that $m$ is real but leaves the domain of the
roots open. In either case, by Vieta's formulas,
$$
6=(x_1+x_2)^2-2x_1x_2=(4-m)^2-2(m^2-3m+3)=10-2m-m^2.
$$
Thus $(m+1)^2=5$, giving $m=-1\pm\sqrt5$. Both values work over
$\mathbb C$. For these values the discriminant is
$$
(4-m)^2-4(m^2-3m+3)=10m-8,
$$
which is positive for $m=-1+\sqrt5$ and negative for $m=-1-\sqrt5$.
$\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P1_1

/-- Factorization counts the two roots with multiplicity. -/
@[expose] public def Admissible {K : Type*} [Field K] (m : K) : Prop :=
  ∃ u v : K, (∀ x : K, x ^ 2 + (m - 4) * x + (m ^ 2 - 3 * m + 3) =
    (x - u) * (x - v)) ∧ u ^ 2 + v ^ 2 = 6

private lemma criterion {K : Type*} [Field K] [CharZero K] (m : K) :
    Admissible m ↔ (m + 1) ^ 2 = 5 ∧ ∃ d : K, d ^ 2 = 10 * m - 8 := by
  constructor
  · rintro ⟨u, v, fac, squares⟩
    have product : u * v = m ^ 2 - 3 * m + 3 := by linear_combination -fac 0
    have sum : u + v = 4 - m := by linear_combination fac 1 - fac 0
    have eq : (m + 1) ^ 2 = 5 := by
      linear_combination (u + v + (4 - m)) * sum - squares - 2 * product
    refine ⟨eq, u - v, ?_⟩
    linear_combination squares - 2 * product - 2 * eq
  · rintro ⟨eq, d, disc⟩
    refine ⟨(4 - m + d) / 2, (4 - m - d) / 2, fun x => ?_, ?_⟩
    · linear_combination (3 * eq + disc) / 4
    · linear_combination (eq + disc) / 2

private lemma candidates (m : ℝ) : (m + 1) ^ 2 = 5 ↔ m = -1 + √5 ∨ m = -1 - √5 := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [← sq, sq_eq_sq_iff_eq_or_eq_neg, Real.sqrt_sq (Real.sqrt_nonneg _)]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

public theorem solution (m : ℝ) :
    (Admissible m ↔ m = -1 + √5) ∧
    (Admissible (m : ℂ) ↔ m = -1 + √5 ∨ m = -1 - √5) := by
  have large : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor
  · rw [criterion, candidates]
    constructor
    · rintro ⟨h | h, d, hd⟩
      · exact h
      · linarith [sq_nonneg d]
    · intro h
      exact ⟨.inl h, √(10 * m - 8), Real.sq_sqrt (by linarith)⟩
  · rw [criterion, ← candidates]
    have square : ∃ d : ℂ, d ^ 2 = 10 * (m : ℂ) - 8 :=
      IsAlgClosed.exists_pow_nat_eq _ (by decide)
    rw [and_iff_left square]
    exact_mod_cast Iff.rfl

end Bariz.Turkey.Akdeniz1997.P1_1
