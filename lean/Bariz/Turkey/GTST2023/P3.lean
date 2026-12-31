module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2023, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3038042p27345981)

## Restatement

Let $x,y,z$ be positive real numbers satisfying at least one of the
inequalities $2xy>1$ and $yz>1$. Find the minimum value of
$$
xy^3z^2+\frac{4z}{x}-8yz-\frac{4}{xy}.
$$

## Solution

**Answer.** $-8$.

The archived statement ends in $-4/(yz)$. With $x=y=1$ the first inequality
holds, yet $z^2-4z-4/z$ tends to $-\infty$ as $z\to0^+$. We use $-4/(xy)$
as the last term.

Put $a=xy$ and $b=yz$. The expression becomes
$$
E=ab^2+\frac{4b}{a}-8b-\frac4a.
$$
If $b\le1$, then $2a>1$, so
$$
a(E+8)=a^2b^2+4(2a-1)(1-b)>0.
$$
If $b>1$, we can instead write
$$
a(E+8)=a^2(b-2)^2+4(b-1)(a-1)^2\ge0.
$$
Thus $E\ge-8$, with equality precisely when $xy=1$ and $yz=2$.
For instance, take $(x,y,z)=(1,1,2)$. $\square$
-/

namespace Bariz.Turkey.GTST2023.P3

@[expose] public noncomputable def value (x y z : ℝ) : ℝ :=
  x * y ^ 3 * z ^ 2 + 4 * z / x - 8 * y * z - 4 / (x * y)

public theorem bound_and_equality {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1 < 2 * x * y ∨ 1 < y * z) :
    -8 ≤ value x y z ∧ (value x y z = -8 ↔ x * y = 1 ∧ y * z = 2) := by
  let a := x * y
  let b := y * z
  have ha : 0 < a := mul_pos hx hy
  have hb : 0 < b := mul_pos hy hz
  have scaled : a * (value x y z + 8) = a ^ 2 * b ^ 2 + 4 * (2 * a - 1) * (1 - b) := by
    unfold a b value
    field_simp
    ring
  rw [neg_le_iff_add_nonneg, eq_neg_iff_add_eq_zero,
    ← mul_nonneg_iff_of_pos_left ha, ← mul_eq_zero_iff_left ha.ne']
  rcases le_or_gt b 1 with small | large
  · have h₁ : 0 < 2 * a - 1 := by
      rw [mul_assoc] at h
      exact sub_pos.mpr (h.resolve_right small.not_gt)
    have h₂ := sub_nonneg.mpr small
    have pos : 0 < a * (value x y z + 8) := by
      rw [scaled]
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    refine ⟨pos.le, fun e => (pos.ne' e).elim, ?_⟩
    rintro ⟨_, e⟩
    change b = 2 at e
    linarith
  · have squares : a * (value x y z + 8) =
        a ^ 2 * (b - 2) ^ 2 + 4 * (b - 1) * (a - 1) ^ 2 := by
      rw [scaled]
      ring
    have u : 0 < a ^ 2 := by positivity
    have v : 0 < 4 * (b - 1) := mul_pos (by norm_num) (sub_pos.mpr large)
    have left := mul_nonneg u.le (sq_nonneg (b - 2))
    have right := mul_nonneg v.le (sq_nonneg (a - 1))
    rw [squares]
    refine ⟨add_nonneg left right, ?_⟩
    rw [add_eq_zero_iff_of_nonneg left right, mul_eq_zero_iff_left u.ne',
      mul_eq_zero_iff_left v.ne', sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    exact and_comm

public theorem solution :
    IsLeast {t : ℝ | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (1 < 2 * x * y ∨ 1 < y * z) ∧ value x y z = t} (-8) := by
  constructor
  · exact ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [value]⟩
  · rintro _ ⟨x, y, z, hx, hy, hz, h, rfl⟩
    exact (bound_and_equality hx hy hz h).1

end Bariz.Turkey.GTST2023.P3
