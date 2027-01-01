module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1998, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421456p2381003)

## Restatement

Points $M,N$ vary on the rays $OX,OY$, respectively, with
$OM+ON=k$ constant. Find the locus of the midpoint of $MN$.

## Solution

Let $U,V$ be the points on the two rays at distance $k/2$ from $O$.
For $k>0$, write $OM=k(1-t)$, $ON=kt$ with $0\le t\le1$.
The midpoint of $MN$ is $(1-t)U+tV$, and conversely each such $t$
gives an admissible pair. Hence the locus is the closed segment
$UV$. If $k=0$, this segment consists only of $O$. $\square$

## Formalization

Use the two unit vectors along the rays as an oblique basis at $O$.
The point with coordinates $(x,y)$ on the locus is the midpoint of
$(m,0)$ and $(0,n)$.
-/

namespace Bariz.Turkey.MO1998.P5

@[expose] public def locus (k : ℝ) : Set (ℝ × ℝ) :=
  {P | ∃ m n : ℝ, 0 ≤ m ∧ 0 ≤ n ∧ m + n = k ∧ P = (m / 2, n / 2)}

public theorem solution {k : ℝ} (hk : 0 ≤ k) :
    locus k = {P | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P = ((1 - t) * (k / 2), t * (k / 2))} := by
  ext P
  constructor
  · rintro ⟨m, n, hm, hn, h, rfl⟩
    rcases hk.eq_or_lt with z | pos
    · refine ⟨0, le_rfl, zero_le_one, Prod.ext ?_ ?_⟩ <;> dsimp <;> linarith
    · refine ⟨n / k, by positivity, (div_le_one pos).mpr (by linarith), ?_⟩
      apply Prod.ext <;> dsimp <;> field_simp
      linarith
  · rintro ⟨t, ht, ht', rfl⟩
    refine ⟨(1 - t) * k, t * k, mul_nonneg (sub_nonneg.mpr ht') hk,
      mul_nonneg ht hk, by ring, ?_⟩
    apply Prod.ext <;> dsimp <;> ring

end Bariz.Turkey.MO1998.P5
