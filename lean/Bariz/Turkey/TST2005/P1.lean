module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Turkey Team Selection Test 2005, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433650p2450312)

## Restatement

Find all functions $f:[0,\infty)\to[0,\infty)$ satisfying
$$
4f(x)\ge3x,\qquad f(4f(x)-3x)=x
$$
for every $x\ge0$.

## Solution

Set $g(x)=4f(x)-3x$. Then $g(x)\ge0$ and
$$
g(g(x))=4x-3g(x).
$$
Thus $0\le g(x)\le 4x/3\le2x$. Also
$|g(g(x))-g(x)|=4|g(x)-x|$.

Starting with $|g(x)-x|\le x$, we claim that $n|g(x)-x|\le x$
for every positive integer $n$. Indeed, applying this bound at $g(x)$
gives
$$
4n|g(x)-x|\le g(x)\le2x,
$$
which implies the bound for $n+1$ since $n+1\le2n$.
Consequently $g(x)=x$, so $f(x)=x$. This clearly works. $\square$
-/

namespace Bariz.Turkey.TST2005.P1

/-- Only values at nonnegative arguments enter the conditions. -/
@[expose] public def Admissible (f : ℝ → ℝ) :=
  ∀ x, 0 ≤ x → 3 * x ≤ 4 * f x ∧ f (4 * f x - 3 * x) = x

public theorem solution (f : ℝ → ℝ) :
    Admissible f ↔ ∀ x, 0 ≤ x → f x = x := by
  constructor
  · intro hf
    let g := fun x => 4 * f x - 3 * x
    have pos x (hx : 0 ≤ x) : 0 ≤ g x := sub_nonneg.mpr (hf x hx).1
    have comp x (hx : 0 ≤ x) : g (g x) = 4 * x - 3 * g x := by
      unfold g
      rw [(hf x hx).2]
    have upper x (hx : 0 ≤ x) : g x ≤ 2 * x := by
      linarith only [comp x hx, pos (g x) (pos x hx), show 0 ≤ x from hx]
    have bound (n : ℕ) : ∀ x, 0 ≤ x → (n + 1 : ℝ) * |g x - x| ≤ x := by
      induction n with
      | zero =>
        intro x hx
        simpa using abs_le.mpr (show -x ≤ g x - x ∧ g x - x ≤ x from
          ⟨by linarith [pos x hx], by linarith [upper x hx]⟩)
      | succ n ih =>
        intro x hx
        have h := ih (g x) (pos x hx)
        rw [comp x hx, show 4 * x - 3 * g x - g x = -4 * (g x - x) by ring,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
        push_cast
        linarith only [h, upper x hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
          (abs_nonneg (g x - x))]
    intro x hx
    have eq : g x = x := by
      by_contra hne
      have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (x / |g x - x|)
      linarith only [(div_lt_iff₀ hd).mp hn, bound n x hx, hd]
    unfold g at eq
    linarith
  · intro h x hx
    rw [h x hx, show 4 * x - 3 * x = x by ring, h x hx]
    exact ⟨by linarith, rfl⟩

end Bariz.Turkey.TST2005.P1
