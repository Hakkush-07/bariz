module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2003, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528537p3007212)

## Restatement

Find the least possible value of $t$ for which
$$
(x^2+y^2)^2+2tx(x^2+y^2)=t^2y^2
$$
has a solution in positive integers $x,y$, when $t$ is

(a) a positive real number,

(b) a positive integer.

## Solution

Write $r=\sqrt{x^2+y^2}$. Completing the square gives
$(r^2+tx)^2=t^2r^2$, so
$$
t=\frac{r^2}{r-x}=4x+\frac{(r-2x)^2}{r-x}.
$$
In particular $t\ge4x$ and $t>r>y$.

(a) For $x=1,y=2$ we get $t=5(1+\sqrt5)/4<5$. A smaller value would
require $x=1$ and $y\le4$. For $x=1$ the expression for $t$ decreases
up to $r=2$ and increases thereafter, since $t=r+1+1/(r-1)$.
It suffices to compare $y=1$ and $y=2$. The former gives
$2(1+\sqrt2)$, so the minimum is $\boxed{5(1+\sqrt5)/4}$.

(b) The pair $(4,3)$ gives $t=25$. For $t<25$ we would have $x\le6$
and $y<25$. Also $r=x+r^2/t$ is rational, hence an integer.
Factoring $(r-y)(r+y)=x^2$ for $1\le x\le6$ gives
$(x,y,r)=(3,4,5),(4,3,5),(5,12,13),(6,8,10)$.
The corresponding values of $t$ are $25/2,25,169/8,25$. Thus the
minimum integer is $\boxed{25}$. $\square$
-/

namespace Bariz.Turkey.TST2003.P4

public def Works (t : ℝ) : Prop := 0 < t ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
  ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ 2 + 2 * t * x * (x ^ 2 + y ^ 2) = t ^ 2 * y ^ 2

private lemma bounds {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (eq : (x ^ 2 + y ^ 2) ^ 2 + 2 * t * x * (x ^ 2 + y ^ 2) = t ^ 2 * y ^ 2) :
    4 * x ≤ t ∧ y < t := by
  let s := x ^ 2 + y ^ 2
  have id : (2 * s + 2 * t * x - t ^ 2) ^ 2 = t ^ 3 * (t - 4 * x) := by
    unfold s
    linear_combination 4 * eq
  have h : 0 ≤ t ^ 3 * (t - 4 * x) := by rw [← id]; exact sq_nonneg _
  have le := nonneg_of_mul_nonneg_right h (pow_pos ht 3)
  refine ⟨by linarith, ?_⟩
  by_contra! bad
  have lt : y ^ 2 ≤ s := by unfold s; nlinarith
  have hh : t ^ 2 * y ^ 2 ≤ s ^ 2 := by
    rw [sq s]
    exact mul_le_mul (by nlinarith) lt (sq_nonneg _) (by unfold s; positivity)
  change s ^ 2 + 2 * t * x * s = _ at eq
  have : 0 < 2 * t * x * s := by unfold s; positivity
  linarith

private noncomputable def A : ℝ := 5 * (1 + Real.sqrt 5) / 4

private lemma real_min : IsLeast {t : ℝ | Works t} A := by
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp : 0 < A := by unfold A; positivity
  have upper : A < 5 := by unfold A; nlinarith
  have val : 4 * A ^ 2 = 25 + 10 * A := by unfold A; nlinarith
  constructor
  · exact ⟨hp, 1, 2, by decide, by decide, by push_cast; linarith only [val]⟩
  · rintro t ⟨ht, x, y, hx, hy, eq⟩
    by_contra! bad
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
    obtain ⟨le, _⟩ := bounds (by linarith : (0 : ℝ) < x) (by linarith) ht eq
    have ex : x = 1 := by
      have : x < 2 := by exact_mod_cast (by linarith : (x : ℝ) < 2)
      omega
    subst x
    push_cast at eq le
    have low : 4 * t ^ 2 < 25 + 10 * t := by
      nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < 4 * (A + t) - 10 by linarith)]
    have pos : 0 < (y : ℝ) ^ 2 := by positivity
    have neg := mul_neg_of_neg_of_pos (sub_neg.mpr low) pos
    have ne : ((y : ℝ) ^ 2 - 4) * (4 * (y : ℝ) ^ 2 - 1 - 2 * t) < 0 := by
      linarith only [neg, eq]
    rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | hy₂
    · push_cast at ne
      linarith
    · have : (2 : ℝ) ≤ y := by exact_mod_cast hy₂
      exact (not_lt.mpr (mul_nonneg (by nlinarith) (by nlinarith))) ne

private lemma integer_min : IsLeast {t : ℕ | Works t} 25 := by
  constructor
  · exact ⟨by norm_num, 4, 3, by decide, by decide, by norm_num⟩
  · rintro t ⟨ht, x, y, hx, hy, eq⟩
    by_contra! bad
    have h := bounds (by positivity : (0 : ℝ) < x) (by positivity) ht eq
    have x₀ : 4 * x ≤ t := by exact_mod_cast h.1
    have y₀ : y < t := by exact_mod_cast h.2
    have check : ∀ a : Fin 7, ∀ b c : Fin 25, 0 < a.val → 0 < b.val →
        (a.val ^ 2 + b.val ^ 2) ^ 2 + 2 * c.val * a.val * (a.val ^ 2 + b.val ^ 2) ≠
          c.val ^ 2 * b.val ^ 2 := by decide +kernel
    have neq := check ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨t, bad⟩ hx hy
    apply neq
    exact_mod_cast eq

public theorem solution :
    IsLeast {t : ℝ | Works t} (5 * (1 + Real.sqrt 5) / 4) ∧
    IsLeast {t : ℕ | Works t} 25 :=
  ⟨real_min, integer_min⟩

end Bariz.Turkey.TST2003.P4
