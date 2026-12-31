module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Turkey EGMO Team Selection Test 2015, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1279769p6727230)

## Restatement

Find all pairs of integers $(m,n)$ satisfying
$$
m^4+2n^3+1=mn^3+n.
$$

## Solution

**Answer.** $(-1,-1),(0,-1),(2,17)$.

Fix $m$ and put $f(t)=(m-2)t^3+t$. We seek $f(n)=m^4+1$. Since
$$
f(t+1)-f(t)=(m-2)(3t(t+1)+1)+1,
$$
$f$ is strictly increasing on the integers if $m\ge2$, strictly decreasing
if $m\le0$, and nonincreasing if $m=1$.

Compare the required value with two consecutive values of $f$.
$$
\begin{aligned}
f(m)-(m^4+1)&=-2m^3+m-1,\\
f(m+1)-(m^4+1)&=m^3-3m^2-4m-2.
\end{aligned}
$$
These have opposite signs for $m\le-2$ and for $m\ge5$, so no integer
$n$ works in either range.

For $m=-1,0$, we get $n=-1$, and for $m=2$ we get $n=17$.
When $m=1$ the target lies strictly between $f(-2)$ and $f(-1)$.
For $m=3,4$ it lies strictly between $f(m+1)$ and $f(m+2)$.
Thus there are no other solutions. $\square$
-/

namespace Bariz.Turkey.GTST2015.P4

private def f (m t : ℤ) := (m - 2) * t ^ 3 + t

private lemma step (t : ℤ) : 1 ≤ (t + 1) ^ 3 - t ^ 3 := by
  have pos : 0 ≤ t * (t + 1) := by
    rcases le_or_gt 0 t with h | h
    · exact mul_nonneg h (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  linarith

private lemma rising {m : ℤ} (h : 2 ≤ m) : StrictMono (f m) := by
  refine strictMono_int_of_lt_succ fun t => ?_
  unfold f
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (t+1)^3 - t^3 by
    linarith only [step t])]

private lemma falling {m : ℤ} (h : m ≤ 0) : StrictAnti (f m) := by
  refine strictAnti_int_of_succ_lt fun t => ?_
  unfold f
  linarith only [mul_le_mul_of_nonneg_left (step t) (show 0 ≤ 2 - m by omega), h]

private lemma gap {g : ℤ → ℤ} {a b n : ℤ} (hg : Monotone g)
    (lo : g a < b) (hi : b < g (a + 1)) : g n ≠ b := by
  rcases le_or_gt n a with h | h
  · exact (lt_of_le_of_lt (hg h) lo).ne
  exact (lt_of_lt_of_le hi (hg (by omega))).ne'

private lemma gap' {g : ℤ → ℤ} {a b n : ℤ} (hg : Antitone g)
    (hi : b < g a) (lo : g (a + 1) < b) : g n ≠ b := by
  rcases le_or_gt n a with h | h
  · exact (lt_of_lt_of_le hi (hg h)).ne'
  exact (lt_of_le_of_lt (hg (by omega)) lo).ne

public theorem solution (m n : ℤ) :
    m ^ 4 + 2 * n ^ 3 + 1 = m * n ^ 3 + n ↔
    (m = -1 ∧ n = -1) ∨ (m = 0 ∧ n = -1) ∨ (m = 2 ∧ n = 17) := by
  constructor
  · intro e
    have eq : f m n = m ^ 4 + 1 := by unfold f; linarith
    by_cases small : m ≤ -2
    · apply (gap' (falling (by omega : m ≤ 0) |>.antitone) (a := m) ?_ ?_ eq).elim
      · unfold f
        linarith [mul_nonpos_of_nonpos_of_nonneg (show m + 2 ≤ 0 by omega) (sq_nonneg m),
          sq_nonneg (m + 1)]
      · unfold f
        linarith [mul_nonpos_of_nonpos_of_nonneg (show m ≤ 0 by omega) (sq_nonneg m),
          sq_nonneg (m + 1)]
    by_cases large : 5 ≤ m
    · apply (gap (rising (by omega : 2 ≤ m)).monotone (a := m) ?_ ?_ eq).elim
      · unfold f
        linarith [mul_nonneg (show 0 ≤ m - 5 by omega) (sq_nonneg m), sq_nonneg (m - 1)]
      · unfold f
        linarith [mul_nonneg (show 0 ≤ m - 5 by omega) (sq_nonneg m), sq_nonneg (m - 2)]
    have lo : -1 ≤ m := by omega
    have hi : m ≤ 4 := by omega
    interval_cases m
    · exact .inl ⟨rfl, (falling (by decide : (-1 : ℤ) ≤ 0)).injective
        (eq.trans (by decide))⟩
    · exact .inr (.inl ⟨rfl, (falling (by decide : (0 : ℤ) ≤ 0)).injective
        (eq.trans (by decide))⟩)
    · have dec : Antitone (f 1) := by
        refine antitone_int_of_succ_le fun t => ?_
        unfold f
        linarith [step t]
      exact (gap' dec (a := -2) (by decide) (by decide) eq).elim
    · exact .inr (.inr ⟨rfl, (rising (by decide : (2 : ℤ) ≤ 2)).injective
        (eq.trans (by decide))⟩)
    · exact (gap (rising (by decide : (2 : ℤ) ≤ 3)).monotone (a := 4)
        (by decide) (by decide) eq).elim
    · exact (gap (rising (by decide : (2 : ℤ) ≤ 4)).monotone (a := 5)
        (by decide) (by decide) eq).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.GTST2015.P4
