module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 1996, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421476p2381080)

## Restatement

Prove that no function $f:\mathbb R_{>0}\to\mathbb R_{>0}$ satisfies
$$f(x+y)>f(x)(1+yf(x))$$
for all positive real numbers $x,y$.

## Solution

The inequality implies that $f$ is strictly increasing. Taking $y=1/f(x)$
gives $f(x+1/f(x))>2f(x)$. Starting at $x=1$ and taking this step
repeatedly, we keep $x+2/f(x)$ at most $C=1+2/f(1)$, since
$$x+\frac1{f(x)}+\frac2{f(x+1/f(x))}<x+\frac2{f(x)}.$$
Thus all the arguments stay below $C$ while their function values more than
double at every step. This contradicts the upper bound $f(C)$. $\square$
-/

namespace Bariz.Turkey.MO1996.P6

public theorem solution : ¬ ∃ f : ℝ → ℝ, (∀ x > 0, 0 < f x) ∧
    ∀ x > 0, ∀ y > 0, f x * (1 + y * f x) < f (x + y) := by
  rintro ⟨f, pos, h⟩
  let C := 1 + 2 / f 1
  have h1 := pos 1 zero_lt_one
  have step (n : ℕ) : ∃ x > 0, x + 2 / f x ≤ C ∧ (n + 1 : ℝ) * f 1 ≤ f x := by
    induction n with
    | zero => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, hc, hn⟩ := ih
      have hp := pos x hx
      have hq : 0 < 1 / f x := by positivity
      have hd : 2 * f x < f (x + 1 / f x) := by
        have e := h x hx _ hq
        rw [div_mul_cancel₀ _ hp.ne'] at e
        linarith
      have ht := pos (x + 1 / f x) (by positivity)
      refine ⟨x + 1 / f x, by positivity, ?_, ?_⟩
      · have e : 2 / f (x + 1 / f x) < 1 / f x :=
          (div_lt_div_iff₀ ht hp).mpr (by linarith)
        have q : 2 / f x = 1 / f x + 1 / f x := by rw [← add_div, one_add_one_eq_two]
        linarith
      · rw [Nat.cast_succ]
        linarith only [hd, hn, mul_nonneg (Nat.cast_nonneg n) h1.le]
  obtain ⟨n, hn⟩ := exists_nat_gt (f C / f 1)
  obtain ⟨x, hx, hc, hfx⟩ := step n
  have hp := pos x hx
  have lt : 0 < C - x := by linarith [show 0 < 2 / f x by positivity]
  have e := h x hx _ lt
  rw [add_sub_cancel] at e
  linarith only [e, (div_lt_iff₀ h1).mp hn, hfx, h1, mul_pos lt (sq_pos_of_pos hp)]

end Bariz.Turkey.MO1996.P6
