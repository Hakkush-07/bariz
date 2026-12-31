module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2015, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1173775p5650317)

## Restatement

Let $x,y,z$ be real numbers, no two of which sum to $1$. Prove that
$$
\frac{(x^2+y)(x+y^2)}{(x+y-1)^2}
+\frac{(y^2+z)(y+z^2)}{(y+z-1)^2}
+\frac{(z^2+x)(z+x^2)}{(z+x-1)^2}
\ge 2(x+y+z)-\frac34.
$$
Find all triples for which equality holds.

## Solution

**Answer.** $x=y=z=\dfrac{3+\sqrt7}2$ or $x=y=z=\dfrac{3-\sqrt7}2$.

Completing the square gives
$$
\frac{(x^2+y)(x+y^2)}{(x+y-1)^2}
=x+y-\frac14+\left(\frac{(2x-3)(2y-3)-7}{4(x+y-1)}\right)^2.
$$
The inequality follows by summing cyclically. Equality holds precisely when
$$
(2x-3)(2y-3)=(2y-3)(2z-3)=(2z-3)(2x-3)=7.
$$
All factors are nonzero, so cancellation gives $x=y=z$. It remains to solve
$(2x-3)^2=7$, and both roots give admissible triples. $\square$
-/

namespace Bariz.Turkey.MO2015.P2

open Real

@[expose] public noncomputable def term (x y : ℝ) : ℝ :=
  (x ^ 2 + y) * (x + y ^ 2) / (x + y - 1) ^ 2

private noncomputable def gap (x y : ℝ) : ℝ :=
  ((2 * x - 3) * (2 * y - 3) - 7) / (4 * (x + y - 1))

private lemma identity {x y : ℝ} (h : x + y ≠ 1) :
    term x y = x + y - 1 / 4 + gap x y ^ 2 := by
  unfold term gap
  field_simp [sub_ne_zero.mpr h]
  ring

private lemma zero {x y : ℝ} (h : x + y ≠ 1) (e : gap x y ^ 2 = 0) :
    (2 * x - 3) * (2 * y - 3) = 7 := by
  have hn : (4 : ℝ) * (x + y - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp e)).resolve_right hn)

private lemma same {x y z : ℝ} (e : (2 * x - 3) * (2 * y - 3) = 7)
    (f : (2 * y - 3) * (2 * z - 3) = 7) : x = z := by
  have hn : 2 * y - 3 ≠ 0 := by intro h; rw [h, mul_zero] at e; norm_num at e
  rw [mul_comm] at f
  linarith [mul_right_cancel₀ hn (e.trans f.symm)]

public theorem solution {x y z : ℝ} (hxy : x + y ≠ 1) (hyz : y + z ≠ 1) (hzx : z + x ≠ 1) :
    2 * (x + y + z) - 3 / 4 ≤ term x y + term y z + term z x ∧
    (term x y + term y z + term z x = 2 * (x + y + z) - 3 / 4 ↔
      x = y ∧ y = z ∧ (x = (3 + √7) / 2 ∨ x = (3 - √7) / 2)) := by
  rw [identity hxy, identity hyz, identity hzx]
  have a := sq_nonneg (gap x y)
  have b := sq_nonneg (gap y z)
  have c := sq_nonneg (gap z x)
  have r := sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · intro e
    have xy := zero hxy (by linarith)
    have yz := zero hyz (by linarith)
    have zx := zero hzx (by linarith)
    have h₁ := same zx xy
    have h₂ := same yz zx
    refine ⟨h₂.symm, h₁.symm, ?_⟩
    rw [h₂] at xy
    have eq : (2 * x - 3 - √7) * (2 * x - 3 + √7) = 0 := by linarith
    rcases mul_eq_zero.mp eq with eq | eq
    · left; linarith
    · right; linarith
  · rintro ⟨hy, hz, h⟩
    subst z
    subst y
    have e : gap x x = 0 := by
      unfold gap
      have num : (2 * x - 3) * (2 * x - 3) - 7 = 0 := by
        rcases h with h | h <;> rw [h] <;> linarith only [r]
      rw [num, zero_div]
    rw [e]
    ring

end Bariz.Turkey.MO2015.P2
