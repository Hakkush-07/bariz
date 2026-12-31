module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2022, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983568p26754346)

## Restatement

For which real numbers $a$ do there exist pairwise distinct real numbers $x,y,z$
satisfying
$$
\frac{x^3+a}{y+z}=\frac{y^3+a}{x+z}=\frac{z^3+a}{x+y}=-3?
$$

## Solution

**Answer.** $-2<a<2$, $a\ne 0$.

Clearing denominators and subtracting the first two equations gives
$(x-y)(x^2+xy+y^2-3)=0$. Hence
$$
x^2+xy+y^2=y^2+yz+z^2=3.
$$
Subtract once more to get $(x-z)(x+y+z)=0$, so $x+y+z=0$.
Thus $x,y,z$ are three distinct nonzero roots of $f(t)=t^3-3t+a$.
Conversely, any three such roots work, since the same subtractions give
$x+y+z=0$.

Now $yz=x^2-3$, so $a=-xyz\ne 0$. Moreover,
$$
3(4-x^2)=(y-z)^2,\qquad 3(x^2-1)=(x-y)(x-z).
$$
Thus $4-a^2=(4-x^2)(x^2-1)^2>0$.

Finally, for $-2<a<2$, the values of $f$ at $-2,-1,1,2$ are
$a-2,a+2,a-2,a+2$, respectively. Hence each of the three intervening
intervals contains a root. As $a\ne0$, none is zero. $\square$
-/

namespace Bariz.Turkey.MO2022.P4

private lemma pair {x y : ℝ} (h : x ≠ y) (e : x ^ 3 - 3 * x = y ^ 3 - 3 * y) :
    x ^ 2 + x * y + y ^ 2 = 3 := by
  have : (x - y) * (x ^ 2 + x * y + y ^ 2 - 3) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h))

private lemma sum_zero {x y z : ℝ} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (e : x ^ 3 - 3 * x = y ^ 3 - 3 * y) (f : y ^ 3 - 3 * y = z ^ 3 - 3 * z) :
    x + y + z = 0 := by
  have : (x - z) * (x + y + z) = 0 := by linarith [pair xy e, pair yz f]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr xz)

public theorem solution (a : ℝ) :
    (∃ x y z : ℝ, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (x ^ 3 + a) / (y + z) = -3 ∧ (y ^ 3 + a) / (x + z) = -3 ∧
      (z ^ 3 + a) / (x + y) = -3) ↔ -2 < a ∧ a < 2 ∧ a ≠ 0 := by
  constructor
  · rintro ⟨x, y, z, xy, yz, xz, hx, hy, hz⟩
    have dx : y + z ≠ 0 := by intro h; simp [h] at hx
    have dy : x + z ≠ 0 := by intro h; simp [h] at hy
    have dz : x + y ≠ 0 := by intro h; simp [h] at hz
    rw [div_eq_iff dx] at hx
    rw [div_eq_iff dy] at hy
    rw [div_eq_iff dz] at hz
    have eq : x ^ 3 - 3 * x = y ^ 3 - 3 * y := by linarith
    have sum := sum_zero xy yz xz eq (by linarith)
    have prod : y * z = x ^ 2 - 3 := by linear_combination y * sum - pair xy eq
    have ha : a = 3 * x - x ^ 3 := by linarith
    have dif : (y - z) ^ 2 = 3 * (4 - x ^ 2) := by
      linear_combination (y + z - x) * sum - 4 * prod
    have der : (x - y) * (x - z) = 3 * (x ^ 2 - 1) := by
      linear_combination -x * sum + prod
    have pos : 0 < 4 - x ^ 2 := by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr yz)]
    have ne : x ^ 2 - 1 ≠ 0 := by
      intro e
      exact mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz) (by rw [der, e, mul_zero])
    have bound : 0 < 4 - a ^ 2 := by
      rw [ha, show 4 - (3 * x - x ^ 3) ^ 2 = (4 - x ^ 2) * (x ^ 2 - 1) ^ 2 by ring]
      exact mul_pos pos (sq_pos_of_ne_zero ne)
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [show a = -x * (y * z) by rw [prod, ha]; ring]
    exact mul_ne_zero (by exact fun h => dx (by linarith)) (mul_ne_zero
      (fun h => dy (by linarith)) (fun h => dz (by linarith)))
  · rintro ⟨lo, hi, ne⟩
    let f (t : ℝ) := t ^ 3 - 3 * t + a
    have cf : Continuous f := by unfold f; fun_prop
    obtain ⟨x, ⟨_, xu⟩, hx⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ -1 by norm_num)
      cf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (-2)) (f (-1)) by
        constructor <;> unfold f <;> linarith)
    obtain ⟨y, ⟨yl, yu⟩, hy⟩ := intermediate_value_Ioo' (show (-1 : ℝ) ≤ 1 by norm_num)
      cf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 1) (f (-1)) by
        constructor <;> unfold f <;> linarith)
    obtain ⟨z, ⟨zl, _⟩, hz⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
      cf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 1) (f 2) by
        constructor <;> unfold f <;> linarith)
    unfold f at hx hy hz
    have xy := (xu.trans yl).ne
    have yz := (yu.trans zl).ne
    have xz := (xu.trans (yl.trans (yu.trans zl))).ne
    have sum := sum_zero xy yz xz (by linarith) (by linarith)
    have y0 : y ≠ 0 := by intro h; exact ne (by simpa [h] using hy)
    refine ⟨x, y, z, xy, yz, xz, ?_, ?_, ?_⟩
    · exact (div_eq_iff (by linarith)).mpr (by linarith)
    · exact (div_eq_iff (fun h => y0 (by linarith))).mpr (by linarith)
    · exact (div_eq_iff (by linarith)).mpr (by linarith)

end Bariz.Turkey.MO2022.P4
