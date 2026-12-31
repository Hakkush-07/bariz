module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2019, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974109p13693160)

## Restatement

Let $a,b,c$ be positive real numbers with
$(\sqrt{ab}-1)(\sqrt{bc}-1)(\sqrt{ca}-1)=1$.
What is the maximum number of expressions in the list
$$
a-\frac bc,\quad a-\frac cb,\quad b-\frac ac,\quad b-\frac ca,\quad
c-\frac ab,\quad c-\frac ba
$$
that can exceed $1$ simultaneously?

## Solution

**Answer.** $4$.

Suppose $a-b/c$, $b-c/a$ and $c-a/b$ all exceed $1$. Multiplying
$a-1>b/c$, $b-1>c/a$ and $c-1>a/b$, we get
$$
(a-1)(b-1)(c-1)>1.
$$
On the other hand, by AM–GM,
$$
(\sqrt{ab}-1)^2-(a-1)(b-1)=a+b-2\sqrt{ab}\ge0.
$$
Multiplying this inequality and its cyclic versions gives
$(a-1)^2(b-1)^2(c-1)^2\le1$, a contradiction.

Thus at most two of these three expressions exceed $1$. Interchanging
$b,c$ gives the same bound for the other three. Finally, taking
$(a,b,c)=(36/5,5/4,5/4)$ gives equality in the hypothesis and exactly
four expressions greater than $1$. $\square$
-/

namespace Bariz.Turkey.MO2019.P1

open Real

/-- Count one cyclic group. The other group is obtained by exchanging b and c. -/
@[expose] public noncomputable def count (a b c : ℝ) : ℕ :=
  (if 1 < a - b / c then 1 else 0) + (if 1 < b - c / a then 1 else 0) +
    (if 1 < c - a / b then 1 else 0)

private lemma pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - 1) * (b - 1) ≤ (√(a * b) - 1) ^ 2 := by
  have root : 2 * √(a * b) ≤ a + b := by
    nlinarith [sq_nonneg (a - b), sq_sqrt (mul_pos ha hb).le]
  linarith [sq_sqrt (mul_pos ha hb).le]

private lemma upper {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (√(a * b) - 1) * (√(b * c) - 1) * (√(c * a) - 1) = 1) : count a b c ≤ 2 := by
  by_contra! high
  have all : 1 < a - b / c ∧ 1 < b - c / a ∧ 1 < c - a / b := by
    unfold count at high
    split_ifs at high <;> first | omega | exact ⟨by assumption, by assumption, by assumption⟩
  obtain ⟨u, v, w⟩ := all
  have x := (div_lt_iff₀ hc).mp (show b / c < a - 1 by linarith)
  have y := (div_lt_iff₀ ha).mp (show c / a < b - 1 by linarith)
  have z := (div_lt_iff₀ hb).mp (show a / b < c - 1 by linarith)
  have mul : 1 < (a - 1) * (b - 1) * (c - 1) := by
    have xy := mul_lt_mul_of_pos_of_nonneg' x y.le hc (hb.trans x).le
    have xyz := mul_lt_mul_of_pos_of_nonneg' xy z.le ha ((mul_pos hb hc).trans xy).le
    apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos ha hb) hc).le
    linarith
  have xa : 0 < a - 1 := by linarith [div_pos hb hc]
  have yb : 0 < b - 1 := by linarith [div_pos hc ha]
  have zc : 0 < c - 1 := by linarith [div_pos ha hb]
  have both := mul_le_mul (pair ha hb) (pair hb hc) (by positivity) (sq_nonneg _)
  have three := mul_le_mul both (pair hc ha) (by positivity) (by positivity)
  rw [← mul_pow, ← mul_pow, h] at three
  have bound : ((a - 1) * (b - 1) * (c - 1)) ^ 2 ≤ 1 := by linarith
  nlinarith

public theorem solution :
    IsGreatest {k | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (√(a * b) - 1) * (√(b * c) - 1) * (√(c * a) - 1) = 1 ∧
      count a b c + count a c b = k} 4 := by
  constructor
  · refine ⟨36 / 5, 5 / 4, 5 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · have x : √(36 / 5 * (5 / 4)) = (3 : ℝ) := by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num
      have y : √(5 / 4 * (5 / 4)) = (5 / 4 : ℝ) := by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num
      rw [mul_comm (5 / 4) (36 / 5 : ℝ), x, y]
      norm_num
    · norm_num [count]
  · rintro _ ⟨a, b, c, ha, hb, hc, h, rfl⟩
    have one := upper ha hb hc h
    have two := upper ha hc hb (by rw [mul_comm a c, mul_comm c b, mul_comm b a]; linarith)
    omega

end Bariz.Turkey.MO2019.P1
