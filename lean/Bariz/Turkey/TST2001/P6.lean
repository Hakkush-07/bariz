module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2001, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528184p3003606)

## Restatement

Prove that no continuous function $f:\mathbb R\to\mathbb R$ satisfies
$$f(x-f(x))=\frac{x}{2}$$
for all real numbers $x$.

## Solution

Put $g(x)=x-f(x)$. Since $f(g(x))=x/2$, the continuous function $g$
is injective, hence strictly increasing or strictly decreasing. Either
way, composing it four times gives a strictly increasing function. But
$$
g(g(x))=g(x)-\frac{x}{2},\qquad
g(g(g(x)))=\frac{g(x)-x}{2},
$$
so $g(g(g(g(x))))=-x/4$, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2001.P6

public theorem solution : ¬ ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, f (x - f x) = x / 2 := by
  rintro ⟨f, hc, h⟩
  let g (x : ℝ) := x - f x
  have hg : Continuous g := continuous_id.sub hc
  have inj : Function.Injective g := by
    intro x y e
    change x - f x = y - f y at e
    have eq := h x
    rw [e, h] at eq
    linarith
  have mono : StrictMono (g ∘ g) := by
    rcases hg.strictMono_of_inj inj with m | m
    · exact m.comp m
    exact m.comp m
  have eq (x : ℝ) : g (g x) = g x - x / 2 := congrArg (g x - ·) (h x)
  have fourth (x : ℝ) : g (g (g (g x))) = -x / 4 := by
    linarith only [eq x, eq (g x), eq (g (g x))]
  have bad : g (g (g (g 0))) < g (g (g (g 1))) := mono (mono zero_lt_one)
  rw [fourth, fourth] at bad
  linarith

end Bariz.Turkey.TST2001.P6
