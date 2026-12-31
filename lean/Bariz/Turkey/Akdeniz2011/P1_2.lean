module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High School 1, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192097p5818953)

## Restatement

Let $a,b$ be the two roots of $x^2-6x+1=0$. For every positive integer $n$,
prove that $a^n+b^n$ is an integer and is not divisible by $5$.

## Solution

Put $s_n=a^n+b^n$. Since $a+b=6$ and $ab=1$, we have
$$
s_0=2,\qquad s_1=6,\qquad s_{n+2}=6s_{n+1}-s_n.
$$
Thus each $s_n$ is an integer. Applying the recurrence twice gives
$$
s_{n+3}=35s_{n+1}-6s_n\equiv-s_n\pmod5.
$$
None of $s_0=2$, $s_1=6$, $s_2=34$ is divisible by $5$, so the claim
follows by induction. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P1_2

private def traceSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 6
  | n + 2 => 6 * traceSeq (n + 1) - traceSeq n

private lemma trace_eq {a b : ℝ} (s : a + b = 6) (p : a * b = 1) (n : ℕ) :
    a ^ n + b ^ n = ↑(traceSeq n) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [traceSeq]
  | one => simpa [traceSeq] using s
  | more n left right =>
    rw [traceSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← left, ← right]
    calc
      _ = (a + b) * (a ^ (n + 1) + b ^ (n + 1)) - a * b * (a ^ n + b ^ n) := by ring
      _ = _ := by rw [s, p, one_mul]

private lemma not_dvd (n : ℕ) : ¬ (5 : ℤ) ∣ traceSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | k + 3 =>
      have prior := ih k (by omega)
      have e : traceSeq (k + 3) = 35 * traceSeq (k + 1) - 6 * traceSeq k := by
        rw [traceSeq, traceSeq]
        ring
      omega

public theorem solution (a b : ℝ) (ha : a ^ 2 - 6 * a + 1 = 0)
    (hb : b ^ 2 - 6 * b + 1 = 0) (ne : a ≠ b) (n : ℕ) :
    ∃ z : ℤ, a ^ n + b ^ n = z ∧ ¬ 5 ∣ z := by
  have eq : (a - b) * (a + b - 6) = 0 := by linarith
  have s := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))
  have p : a * b = 1 := by nlinarith
  exact ⟨traceSeq n, trace_eq s p n, not_dvd n⟩

end Bariz.Turkey.Akdeniz2011.P1_2
