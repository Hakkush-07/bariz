module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Iterate

/-!
# Turkey Mathematical Olympiad 2000, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434184p2452291)

## Restatement

Find all continuous functions $f:[0,1]\to[0,1]$ for which there is a positive
integer $n$ such that $f^n(x)=x$ for every $x\in[0,1]$, where the power
denotes iteration.

## Solution

The solutions are exactly the continuous involutions, including the identity.
Indeed, $f^n=\mathrm{id}$ forces $f$ to be injective, so continuity on the
interval makes $f$ strictly increasing or strictly decreasing. In either case
$g=f\circ f$ is strictly increasing and $g^n=\mathrm{id}$. If $g(x)>x$,
then successive iterates of $x$ strictly increase and never return to $x$.
Similarly $g(x)<x$ is impossible. Hence $f(f(x))=x$ everywhere.
Conversely, any such function works with $n=2$. $\square$
-/

namespace Bariz.Turkey.MO2000.P6

open Function

public theorem solution (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hc : Continuous f) :
    (∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = x) ↔ ∀ x, f (f x) = x := by
  constructor
  · rintro ⟨n, hn, h⟩ x
    have inj : Injective f := by
      intro a b hab
      cases n with
      | zero => exact (lt_irrefl _ hn).elim
      | succ n =>
        simpa only [← iterate_succ_apply, h] using congrArg f^[n] hab
    let g := f ∘ f
    have mono : StrictMono g := by
      rcases hc.strictMono_of_inj inj with m | m
      · exact m.comp m
      exact m.comp m
    have fixed : g^[n] x = x := by
      change (f^[2])^[n] x = x
      rw [← iterate_mul, two_mul, iterate_add_apply, h, h]
    rcases lt_trichotomy x (g x) with lt | eq | gt
    · exact ((mono.strictMono_iterate_of_lt_map lt hn).ne fixed.symm).elim
    · exact eq.symm
    · exact ((mono.strictAnti_iterate_of_map_lt gt hn).ne fixed).elim
  · exact fun h => ⟨2, by decide, h⟩

end Bariz.Turkey.MO2000.P6
