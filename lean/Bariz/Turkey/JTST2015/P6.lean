module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-!
# Turkey JBMO Team Selection Test 2015, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261879p6554012)

## Restatement

Find the largest integer that can be the side length of an equilateral
triangle whose three vertices lie strictly inside a square of side $100$.

## Solution

**Answer.** $103$.

Take the square to be horizontal and choose the longest horizontal or
vertical projection among the three sides of the triangle. By rotating
and reflecting the picture we may suppose this is the horizontal projection
of a side $AB$, with $\overrightarrow{AB}=(x,y)$ and $x,y\ge0$.
Then $x<100$. Rotating this vector by $60^\circ$ in both directions
gives the other two side directions, so one of their vertical projections
has length $(\sqrt3x+y)/2$. Thus $y\le(2-\sqrt3)x<27$. Hence
$$
AB^2=x^2+y^2<100^2+27^2<104^2.
$$

Conversely, let
$$
a=\frac{103}{4}(\sqrt6+\sqrt2),\qquad
b=\frac{103}{4}(\sqrt6-\sqrt2).
$$
Then $0<b<a<100$ and $a^2+b^2=2(a-b)^2=103^2$. Hence $(0,0)$,
$(a,b)$ and $(b,a)$ form an equilateral triangle of side $103$.
Translating it slightly to the right and upwards puts it strictly
inside the square. $\square$

## Formalization

We derive the projection formulas from the three equal distances.
For the upper bound we compare the two projections of a single side
and use polynomial inequalities to avoid trigonometry.
-/

namespace Bariz.Turkey.JTST2015.P6

public abbrev Point := ℝ × ℝ

@[expose] public def Inside (p : Point) : Prop :=
  0 < p.1 ∧ p.1 < 100 ∧ 0 < p.2 ∧ p.2 < 100

@[expose] public def distSq (p q : Point) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

@[expose] public def Fits (n : ℕ) : Prop :=
  ∃ a b c, Inside a ∧ Inside b ∧ Inside c ∧
    distSq a b = (n : ℝ) ^ 2 ∧ distSq a c = (n : ℝ) ^ 2 ∧ distSq b c = (n : ℝ) ^ 2

variable {x y z w : ℝ}

private lemma projection (pos : 0 < x ^ 2 + y ^ 2)
    (h : z ^ 2 + w ^ 2 = x ^ 2 + y ^ 2)
    (g : (z - x) ^ 2 + (w - y) ^ 2 = x ^ 2 + y ^ 2) :
    (2 * w - y) ^ 2 = 3 * x ^ 2 := by
  have d : x * (2 * z - x) + y * (2 * w - y) = 0 := by
    linear_combination h - g
  have s : (2 * z - x) ^ 2 + (2 * w - y) ^ 2 = 3 * (x ^ 2 + y ^ 2) := by
    linear_combination 2 * h + 2 * g
  apply mul_left_cancel₀ pos.ne'
  linear_combination x ^ 2 * s + (y * (2 * w - y) - x * (2 * z - x)) * d

private lemma bound {t u v : ℝ} (hv : 0 ≤ v) (vu : v ≤ u) (small : u ≤ 100)
    (ht : 0 ≤ t) (ht' : t ^ 2 = 3 * u ^ 2) (sum : t + v ≤ 200) :
    u ^ 2 + v ^ 2 < 104 ^ 2 := by
  by_contra! big
  have hu := hv.trans vu
  have u2 : u ^ 2 ≤ 10000 := by nlinarith
  have vl : 28 < v := by nlinarith
  have tl : 17 * u ≤ 10 * t := by nlinarith
  have tr : t ≤ 174 := by nlinarith
  have lo : -97 ≤ t - 3 * v := by linarith
  have hi : t - 3 * v ≤ 97 := by linarith
  have e : 12 * (u ^ 2 + v ^ 2) = 3 * (t + v) ^ 2 + (t - 3 * v) ^ 2 := by
    linear_combination -4 * ht'
  have s : (t + v) ^ 2 ≤ 200 ^ 2 := by nlinarith
  have d : (t - 3 * v) ^ 2 ≤ 97 ^ 2 := by nlinarith
  linarith

private lemma side (hx : |x| ≤ 100) (hw : |w| ≤ 100) (hd : |w - y| ≤ 100)
    (pos : 0 < x ^ 2 + y ^ 2) (h : z ^ 2 + w ^ 2 = x ^ 2 + y ^ 2)
    (g : (z - x) ^ 2 + (w - y) ^ 2 = x ^ 2 + y ^ 2) (orient : |y| ≤ |x|) :
    x ^ 2 + y ^ 2 < 104 ^ 2 := by
  have sum : |2 * w - y| + |y| ≤ 200 := by
    rw [abs_le] at hw hd
    simp only [abs_eq_max_neg, max_add, add_max, max_le_iff]
    constructor <;> constructor <;> linarith
  have p : |2 * w - y| ^ 2 = 3 * |x| ^ 2 := by
    rw [sq_abs, sq_abs, projection pos h g]
  simpa only [sq_abs] using bound (abs_nonneg _) orient hx (abs_nonneg _) p sum

private lemma upper {n : ℕ} (h : Fits n) : n ≤ 103 := by
  by_contra! big
  have le : (104 : ℝ) ≤ n := by exact_mod_cast (show 104 ≤ n by omega)
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, ⟨e,f⟩, ha, hb, hc, ab, ac, bc⟩ := h
  simp only [Inside, distSq] at ha hb hc ab ac bc
  let x := c - a
  let y := d - b
  let z := e - a
  let w := f - b
  have pos : 104 ^ 2 ≤ x ^ 2 + y ^ 2 := by unfold x y; nlinarith
  have h : z ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 := ac.trans ab.symm
  have g : (z - x) ^ 2 + (w - y) ^ 2 = x ^ 2 + y ^ 2 := by
    unfold x y z w
    linear_combination bc - ab
  rcases le_total |y| |x| with o | o
  · apply pos.not_gt
    apply side _ _ _ (by linarith) h g o <;> rw [abs_le] <;> simp only [x, w, y] <;>
      constructor <;> linarith
  · rw [add_comm] at pos
    rw [add_comm, add_comm (x ^ 2)] at h g
    apply pos.not_gt
    apply side _ _ _ (by linarith) h g o <;> rw [abs_le] <;> simp only [y, z, x] <;>
      constructor <;> linarith

private lemma construction : Fits 103 := by
  let a := 103 / 4 * (Real.sqrt 6 + Real.sqrt 2)
  let b := 103 / 4 * (Real.sqrt 6 - Real.sqrt 2)
  have h₆ : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p₆ := Real.sqrt_nonneg 6
  have p₂ := Real.sqrt_nonneg 2
  have u : Real.sqrt 6 < 2.45 := by nlinarith
  have v : Real.sqrt 2 < 1.42 := by nlinarith
  have w : Real.sqrt 2 < Real.sqrt 6 := by nlinarith
  have hi : a + 1 / 4 < 100 := by unfold a; linarith
  have mid : b ≤ a := by unfold a b; linarith
  have lo : 0 < b := by unfold b; linarith
  refine ⟨(1/4,1/4), (a+1/4,b+1/4), (b+1/4,a+1/4), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Inside]
  · simp only [Inside]; constructor <;> first | linarith | exact ⟨hi, by linarith, by linarith⟩
  · simp only [Inside]; exact ⟨by linarith, by linarith, by linarith, hi⟩
  · norm_num [distSq, a, b]
    linear_combination (10609 / 8) * (h₆ + h₂)
  · norm_num [distSq, a, b]
    linear_combination (10609 / 8) * (h₆ + h₂)
  · norm_num [distSq, a, b]
    linear_combination (10609 / 2) * h₂

public theorem solution : Fits 103 ∧ ∀ n, Fits n → n ≤ 103 :=
  ⟨construction, fun _ => upper⟩

end Bariz.Turkey.JTST2015.P6
