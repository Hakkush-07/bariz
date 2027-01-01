module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 1994, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112309p638050)

## Restatement

Let $f$ be an increasing function from the positive reals to the positive
reals. For $u>0$ put
$$
g(u)=\inf_{t>0}\left(f(t)+\frac ut\right).
$$
Prove the following for all positive $x,y$.

(a) If $x\le g(xy)$, then $x\le2f(2y)$.

(b) If $x\le f(y)$, then $x\le2g(xy)$.

## Solution

(a) Taking $t=2y$ gives $x\le g(xy)\le f(2y)+x/2$, as required.

(b) If $t\ge y$, then $f(t)\ge f(y)\ge x$. If $t<y$, then $xy/t>x$.
Thus in either case $f(t)+xy/t\ge x$. Taking the infimum gives the
stronger bound $g(xy)\ge x$. $\square$
-/

namespace Bariz.Turkey.MO1994.P4

public noncomputable def g (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {v | ∃ t > 0, v = f t + u / t}

public theorem solution {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    (mono : MonotoneOn f (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ≤ g f (x * y) → x ≤ 2 * f (2 * y)) ∧ (x ≤ f y → x ≤ 2 * g f (x * y)) := by
  constructor
  · intro h
    have ub : g f (x * y) ≤ f (2 * y) + x * y / (2 * y) := by
      apply csInf_le _ (show _ ∈ {v | ∃ t > 0, v = f t + x * y / t} from
        ⟨2 * y, by positivity, rfl⟩)
      refine ⟨0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact add_nonneg (hf t ht).le (by positivity)
    rw [show x * y / (2 * y) = x / 2 by field_simp] at ub
    linarith
  · intro h
    have lb : x ≤ g f (x * y) := by
      refine le_csInf ⟨_, y, hy, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total y t with e | e
      · exact le_add_of_le_of_nonneg (h.trans (mono hy ht e)) (by positivity)
      · have : x ≤ x * y / t := (le_div_iff₀ ht).mpr (by gcongr)
        exact le_add_of_nonneg_of_le (hf _ ht).le this
    linarith

end Bariz.Turkey.MO1994.P4
