module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2013, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527852p3000070)

## Restatement

Find all functions $f:\mathbb R\to\mathbb R_{>0}$ satisfying
$$
f(x^2)=f(x)^2-2xf(x),\qquad f(-x)=f(x-1)
$$
for all real $x$, and $f(x)<f(y)$ whenever $1<x<y$.

## Solution

**Answer.** $f(x)=x^2+x+1$.

Comparing the first equation at $x$ and $-x$ gives
$$
(f(x)+f(-x))(f(x)-f(-x)-2x)=0.
$$
Since $f$ is positive, we have $f(x)-f(x-1)=2x$. Thus
$g(x)=f(x)-x^2-x-1$ has period $1$. Moreover $g$ is bounded on
$[2,3]$, since $f$ is increasing there. By periodicity $g$ is bounded
everywhere.

Substituting in the first equation gives
$$
g(x^2)=g(x)\big(f(x)+x^2-x+1\big).
$$
If $g(t)\ne0$, take $x=t+n$ for positive integers $n$. The first factor
is always $g(t)$ and the second tends to infinity, a contradiction.
So $g$ vanishes identically. The function $x^2+x+1$ is positive, increases
for $x>1$ and satisfies both equations by substitution. $\square$
-/

namespace Bariz.Turkey.TST2013.P8

private def error (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - (x ^ 2 + x + 1)

variable {f : ℝ → ℝ}

private lemma periodic (pos : ∀ x, 0 < f x) (sq : ∀ x, f (x ^ 2) = f x ^ 2 - 2 * x * f x)
    (symm : ∀ x, f (-x) = f (x - 1)) (x : ℝ) (n : ℕ) :
    error f (x + n) = error f x := by
  have step (y : ℝ) : f y - f (y - 1) = 2 * y := by
    rw [← symm]
    apply mul_left_cancel₀ (add_pos (pos y) (pos (-y))).ne'
    have h := sq (-y)
    rw [neg_sq] at h
    linear_combination h - sq y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    refine Eq.trans ?_ ih
    have h := step (x + n + 1)
    rw [add_sub_cancel_right] at h
    unfold error
    linarith only [h]

private lemma bounded (pos : ∀ x, 0 < f x)
    (inc : ∀ x y : ℝ, 1 < x → x < y → f x < f y)
    (per : ∀ x : ℝ, ∀ n : ℕ, error f (x + n) = error f x)
    {x : ℝ} (hx : 2 ≤ x) : |error f x| ≤ f 3 + 13 := by
  let n := ⌊x - 2⌋₊
  let u := x - n
  have lo : 2 ≤ u := by
    unfold u n
    linarith [Nat.floor_le (by linarith : 0 ≤ x - 2)]
  have hi : u < 3 := by
    unfold u n
    linarith [Nat.lt_floor_add_one (x - 2)]
  have shift := per u n
  rw [show u + n = x by unfold u; ring] at shift
  rw [shift, abs_le]
  have h := inc u 3 (by linarith) hi
  unfold error
  constructor <;> nlinarith [pos u, pos 3]

private lemma unique (pos : ∀ x, 0 < f x) (sq : ∀ x, f (x ^ 2) = f x ^ 2 - 2 * x * f x)
    (symm : ∀ x, f (-x) = f (x - 1)) (inc : ∀ x y : ℝ, 1 < x → x < y → f x < f y)
    (t : ℝ) : error f t = 0 := by
  have per := periodic pos sq symm
  by_contra ne
  have hp := abs_pos.mpr ne
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 ((f 3 + 13) / |error f t|) - t)
  let x := t + n
  have hm : max 2 ((f 3 + 13) / |error f t|) < x := by unfold x; linarith
  obtain ⟨hx, big⟩ := max_lt_iff.mp hm
  have factor : error f (x ^ 2) = error f x * (f x + x ^ 2 - x + 1) := by
    unfold error
    rw [sq]
    ring
  have grow : x < f x + x ^ 2 - x + 1 := by linarith [pos x, sq_nonneg (x - 1)]
  have bound := bounded pos inc per (by nlinarith : 2 ≤ x ^ 2)
  rw [factor, abs_mul, abs_of_pos (by linarith : 0 < f x + x ^ 2 - x + 1), per t n] at bound
  linarith only [(div_lt_iff₀ hp).mp (big.trans grow), bound]

public theorem solution (f : ℝ → ℝ) :
    ((∀ x, 0 < f x) ∧ (∀ x, f (x ^ 2) = f x ^ 2 - 2 * x * f x) ∧
      (∀ x, f (-x) = f (x - 1)) ∧ (∀ x y : ℝ, 1 < x → x < y → f x < f y)) ↔
      ∀ x : ℝ, f x = x ^ 2 + x + 1 := by
  constructor
  · rintro ⟨pos, sq, symm, inc⟩ t
    exact sub_eq_zero.mp (unique pos sq symm inc t)
  · intro h
    simp only [h]
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x y hx hy => ?_⟩
    · linarith [sq_nonneg (2 * x + 1)]
    · ring
    · ring
    · nlinarith

end Bariz.Turkey.TST2013.P8
