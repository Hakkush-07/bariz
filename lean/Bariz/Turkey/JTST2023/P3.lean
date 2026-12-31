module

public import Mathlib.Basic.Real.Basic

/-!
# Turkey JBMO Team Selection Test 2023, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063103p27627649)

## Restatement

Find all nondecreasing functions $f:\mathbb R\to\mathbb R$ satisfying
$$
f(x+f(x))=f(-x)
$$
for all real $x$.

## Solution

**Answer.** All constant functions.

For $x\le y$ we have $x+f(x)\le y+f(y)$ and $-y\le -x$. Hence
$$
f(-x)=f(x+f(x))\le f(y+f(y))=f(-y)\le f(-x).
$$
Thus $f(-x)=f(-y)$ for every $x\le y$, so $f$ is constant.
Conversely, every constant function works. $\square$
-/

namespace Bariz.Turkey.JTST2023.P3

public theorem solution (f : ℝ → ℝ) :
    (Monotone f ∧ ∀ x, f (x + f x) = f (-x)) ↔ ∃ c, ∀ x, f x = c := by
  constructor
  · rintro ⟨mono, eq⟩
    have same (x y : ℝ) (h : x ≤ y) : f (-x) = f (-y) := by
      apply le_antisymm _ (mono (neg_le_neg h))
      rw [← eq, ← eq]
      exact mono (add_le_add h (mono h))
    refine ⟨f 0, fun x => ?_⟩
    rcases le_total (-x) 0 with h | h
    · simpa using same (-x) 0 h
    · simpa using (same 0 (-x) h).symm
  · rintro ⟨c, hc⟩
    exact ⟨fun _ _ _ => by simp [hc], fun x => by simp [hc]⟩

end Bariz.Turkey.JTST2023.P3
