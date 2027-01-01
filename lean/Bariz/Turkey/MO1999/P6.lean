module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.NormNum

/-!
# Turkey Mathematical Olympiad 1999, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h414673p2332341)

## Restatement

We have eight processors, each initially displaying zero, and want to
sum $40$ given numbers. In one unit of time a processor can add to its
display either one of the given numbers entered directly or the display
of another processor. In the latter case the sending processor goes dark.
Each processor takes part in at most one operation per time unit.
What is the least time needed to obtain the sum?

## Solution

**Answer.** Eight units.

Count one item for each number still to be entered and one for each
active processor, including its initial zero. We may leave unused
processors out from the start. If we use $p$ processors, the first
round reduces the $40+p$ items by at most $p$. The next three rounds
reduce their number by at most $24$, so at least $16$ items remain.

A round can at best halve the number of items, since one addition
replaces two items by one. Thus we need at least four more rounds.

Conversely, enter five numbers into each processor over five rounds.
Then combine the eight subtotals in pairs over three rounds. $\square$

## Formalization

Ignore operations that do not contribute to the final display. Every
input must contribute exactly once, so the subtotals use disjoint sets
of inputs. Only the numbers of unentered inputs and active processors
matter. Given $e$ entries and $s$ transfers, selecting $e+2s$ distinct
processors realizes the round.
-/

namespace Bariz.Turkey.MO1999.P6

/-- After t rounds there are n unused inputs and p active processors. -/
public inductive Run : ℕ → ℕ → ℕ → Prop
  | start (p : ℕ) (pos : 0 < p) (cap : p ≤ 8) : Run 0 40 p
  | step {t n p : ℕ} (h : Run t n p) (e s : ℕ) (inputs : e ≤ n) (slots : e + 2 * s ≤ p) :
      Run (t + 1) (n - e) (p - s)

private def remaining (t : ℕ) :=
  if t ≤ 1 then 40 else if t ≤ 4 then 48 - 8 * t else
  if t = 5 then 8 else if t = 6 then 4 else if t = 7 then 2 else 1

private lemma items {t n p} (run : Run t n p) :
    p ≤ 8 ∧ (t = 0 → n = 40) ∧ remaining t ≤ n + p := by
  induction run with
  | start p pos cap => exact ⟨cap, fun _ => rfl, by simp [remaining]⟩
  | @step t n p h e s inputs slots ih =>
    obtain ⟨cap, start, prev⟩ := ih
    refine ⟨by omega, by omega, ?_⟩
    have rate : n + p ≤ n - e + (p - s) + 8 := by omega
    have half : n + p ≤ 2 * (n - e + (p - s)) := by omega
    by_cases ht : t = 0
    · simp [ht, remaining]
      omega
    unfold remaining at prev ⊢
    split_ifs at prev ⊢ <;> omega

public theorem solution : IsLeast {t | Run t 0 1} 8 := by
  constructor
  · have five : Run 5 0 8 := by
      have h := Run.start 8 (by decide) (by decide)
      iterate 5
        have h := h.step 8 0 (by decide) (by decide)
      exact h
    exact ((five.step 0 4 (by decide) (by decide)).step 0 2
      (by decide) (by decide)).step 0 1 (by decide) (by decide)
  · intro t ht
    have low := (items ht).2.2
    unfold remaining at low
    split_ifs at low <;> omega

end Bariz.Turkey.MO1999.P6
