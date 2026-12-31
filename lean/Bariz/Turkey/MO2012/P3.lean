module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2012, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h508593p2857941)

## Restatement

Find all nondecreasing functions $f:\mathbb R\to\mathbb R$ such that
$$
f(f(x^2)+y+f(y))=x^2+2f(y)
$$
for all real numbers $x,y$.

## Solution

**Answer.** $f(x)=x$.

Write the equation as
$$
P(t,y)\colon\quad f(f(t)+y+f(y))=t+2f(y),\qquad t\ge0.
$$
Taking $y=0$ shows that $f$ is injective on $[0,\infty)$. Let $a=f(0)$.

If $a<0$, then $P(-2a,0)$ gives $f(b)=0$ for some $b$. As $f$ is
nondecreasing, $b>0$. But $P(b,b)$ gives $f(b)=b$, a contradiction.

Hence $a\ge0$. From $P(0,0)$ we get $f(2a)=2a$. Now $P(2a,0)$ and
$P(0,2a)$ give $f(3a)=4a=f(5a)$. By injectivity, $a=0$.

Thus $f(f(t))=t$ for $t\ge0$. If $f(t)>t$, monotonicity gives
$t=f(f(t))\ge f(t)$, a contradiction. Similarly $f(t)<t$ is impossible.

Finally for any real $y$, choose $t\ge0$ so large that $t+y+f(y)\ge0$.
Then $P(t,y)$ becomes $t+y+f(y)=t+2f(y)$, so $f(y)=y$. Conversely
the identity function satisfies the equation. $\square$
-/

namespace Bariz.Turkey.MO2012.P3

private lemma zero {f : ℝ → ℝ} (mono : Monotone f)
    (p : ∀ t : ℝ, 0 ≤ t → ∀ y, f (f t + y + f y) = t + 2 * f y) : f 0 = 0 := by
  have inj {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : f u = f v) : u = v := by
    have same := p u hu 0
    rw [e, p v hv 0] at same
    linarith
  have ha : 0 ≤ f 0 := by
    by_contra! neg
    let b := f (-2 * f 0) + 0 + f 0
    have hb : f b = 0 := by
      unfold b
      rw [p _ (by linarith)]
      ring
    have pos : 0 < b := lt_of_not_ge fun h => by linarith [mono h]
    have eq := p b pos.le b
    rw [hb, zero_add, add_zero, hb] at eq
    linarith
  have two : f (2 * f 0) = 2 * f 0 := by
    simpa [two_mul] using p 0 le_rfl 0
  have three := p (2 * f 0) (by linarith) 0
  have five := p 0 le_rfl (2 * f 0)
  rw [two] at three five
  have eq : 2 * f 0 + 0 + f 0 = f 0 + 2 * f 0 + 2 * f 0 :=
    inj (by linarith) (by linarith) (by linarith)
  linarith

public theorem solution (f : ℝ → ℝ) :
    (Monotone f ∧ ∀ x y : ℝ, f (f (x ^ 2) + y + f y) = x ^ 2 + 2 * f y) ↔
      ∀ x : ℝ, f x = x := by
  constructor
  · rintro ⟨mono, h⟩ y
    have p (t : ℝ) (ht : 0 ≤ t) (z : ℝ) : f (f t + z + f z) = t + 2 * f z := by
      simpa only [Real.sq_sqrt ht] using h (Real.sqrt t) z
    have fixed (t : ℝ) (ht : 0 ≤ t) : f t = t := by
      have inv : f (f t) = t := by simpa [zero mono p] using p t ht 0
      rcases le_total t (f t) with e | e <;> linarith [mono e]
    let t := max 0 (-y - f y)
    have ht : 0 ≤ t := le_max_left _ _
    have hi : 0 ≤ t + y + f y := by linarith [show -y - f y ≤ t from le_max_right _ _]
    have eq := p t ht y
    rw [fixed t ht, fixed _ hi] at eq
    linarith
  · intro h
    constructor
    · intro a b le
      simpa [h] using le
    · intro x y
      simp only [h]
      ring

end Bariz.Turkey.MO2012.P3
