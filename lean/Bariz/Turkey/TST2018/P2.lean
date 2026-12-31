module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2018, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615350p10097009)

## Restatement

Find all surjective functions $f:\mathbb R\to\mathbb R$ such that
$$
f(xf(y)+y^2)=f((x+y)^2)-xf(x)
$$
for all real numbers $x,y$.

## Solution

**Answer.** $f(x)=2x$.

Write $P(x,y)$ for the given equation. We first show that $f$ has a unique
zero. Suppose $f(a)=f(b)=0$, and put $d=b-a$. From $P(a,b)$ and $P(b,a)$,
$$
f(a^2)=f((a+b)^2)=f(b^2).
$$
Comparing $P(x,a)$ and $P(x,b)$ gives $f((x+a)^2)=f((x+b)^2)$.
Thus $f((x+d)^2)=f(x^2)$ for all $x$. Comparing $P(x,a)$ and $P(x+d,a)$
now gives
$$
(x+d)f(x+d)=xf(x).
$$
Choose $y$ with $f(y)=1$. The right sides of $P(x,y)$ and $P(x+d,y)$
are equal, so $f(x+d+y^2)=f(x+y^2)$, i.e. $f(x+d)=f(x)$ for all $x$.
Taking $x=y$ in the last displayed identity gives $y+d=y$, as claimed.

By surjectivity there is a zero $a$. In $P(f(y)-2y,y)$ the arguments of
$f$ on the two sides coincide, so
$$
(f(y)-2y)f(f(y)-2y)=0.
$$
Thus $f(y)-2y$ is either $0$ or $a$. Taking $y=a$ gives $a=0$, hence
$f(y)=2y$. This function is surjective and satisfies the equation by expansion.
$\square$
-/

namespace Bariz.Turkey.TST2018.P2

private lemma unique_zero {f : ℝ → ℝ} (hs : Function.Surjective f)
    (h : ∀ x y, f (x * f y + y ^ 2) = f ((x + y) ^ 2) - x * f x)
    {a b : ℝ} (ha : f a = 0) (hb : f b = 0) : a = b := by
  have at_a (x : ℝ) : f (a ^ 2) = f ((x + a) ^ 2) - x * f x := by
    simpa only [ha, mul_zero, zero_add] using h x a
  have at_b (x : ℝ) : f (b ^ 2) = f ((x + b) ^ 2) - x * f x := by
    simpa only [hb, mul_zero, zero_add] using h x b
  have eq : f (a ^ 2) = f (b ^ 2) := by
    rw [at_a b, at_b a, hb, ha, add_comm b, mul_zero, mul_zero]
  let d := b - a
  have squares (x : ℝ) : f ((x + d) ^ 2) = f (x ^ 2) := by
    have left := at_a (x - a)
    have right := at_b (x - a)
    rw [sub_add_cancel] at left
    rw [show x - a + b = x + d by unfold d; ring] at right
    linarith
  have products (x : ℝ) : (x + d) * f (x + d) = x * f x := by
    have shift := at_a (x + d)
    rw [add_right_comm x d a, squares] at shift
    linarith [at_a x]
  obtain ⟨y, hy⟩ := hs 1
  have period (x : ℝ) : f (x + d + y ^ 2) = f (x + y ^ 2) := by
    have shift := h (x + d) y
    rw [add_right_comm x d y, squares, products, ← h x y, hy, mul_one, mul_one] at shift
    exact shift
  have same := period (y - y ^ 2)
  rw [add_right_comm, sub_add_cancel, hy] at same
  have last := products y
  rw [same, hy, mul_one, mul_one] at last
  unfold d at last
  linarith

public theorem solution (f : ℝ → ℝ) :
    (Function.Surjective f ∧
      ∀ x y, f (x * f y + y ^ 2) = f ((x + y) ^ 2) - x * f x) ↔
    ∀ x, f x = 2 * x := by
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨a, ha⟩ := hs 0
    have alternatives (y : ℝ) : f y - 2 * y = 0 ∨ f y - 2 * y = a := by
      have eq := h (f y - 2 * y) y
      rw [show (f y - 2 * y) * f y + y ^ 2 = (f y - 2 * y + y) ^ 2 by ring] at eq
      have prod : (f y - 2 * y) * f (f y - 2 * y) = 0 := by linarith
      exact (mul_eq_zero.mp prod).imp_right fun hz => unique_zero hs h hz ha
    have ha₀ : a = 0 := by rcases alternatives a with h' | h' <;> linarith
    intro x
    rcases alternatives x with h' | h' <;> linarith
  · intro h
    constructor
    · intro y
      exact ⟨y / 2, by rw [h]; ring⟩
    · intro x y
      simp only [h]
      ring

end Bariz.Turkey.TST2018.P2
