module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1998, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h449140p2527877)

## Restatement

Squares $BAXX'$ and $CAYY'$ are built externally on the equal
sides of a triangle $ABC$ with $AB=AC$. Let $D$ be the midpoint
of $BC$. For $K$ on $BC$, let $E,F$ be its projections onto $BY,CX$.
Prove that $DE=DF$ and find the locus of the midpoint of $EF$.

## Solution

Set $D=(0,0)$, $B=(-1,0)$, $C=(1,0)$ and $A=(0,a)$ with $a>0$.
Rotating the sides by a right angle gives $X=(-a,1+a)$ and
$Y=(a,1+a)$. Thus $BY$ and $CX$ have equations $y=1+x$
and $y=1-x$. If $K=(k,0)$ then
$$
E=\left(\frac{k-1}2,\frac{k+1}2\right),\qquad
F=\left(\frac{k+1}2,\frac{1-k}2\right).
$$
This gives $DE^2=DF^2=(1+k^2)/2$. The midpoint of $EF$ is
$(k/2,1/2)$, which runs over the entire segment joining the
midpoints of $BU$ and $CU$, where $U=BY\cap CX=(0,1)$. $\square$
-/

namespace Bariz.Turkey.TST1998.P1

@[expose] public def feet (k x y u v : ℝ) :=
  y = 1 + x ∧ v = 1 - u ∧ x - k + y = 0 ∧ u - k - v = 0

@[expose] public def locus : Set (ℝ × ℝ) :=
  {P | ∃ k x y u v : ℝ, -1 ≤ k ∧ k ≤ 1 ∧ feet k x y u v ∧
    P = ((x + u) / 2, (y + v) / 2)}

private lemma projections {k x y u v : ℝ} (h : feet k x y u v) :
    x = (k - 1) / 2 ∧ y = (k + 1) / 2 ∧ u = (k + 1) / 2 ∧ v = (1 - k) / 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

public theorem solution :
    (∀ k x y u v : ℝ, feet k x y u v → x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) ∧
    locus = {P | -1 / 2 ≤ P.1 ∧ P.1 ≤ 1 / 2 ∧ P.2 = 1 / 2} := by
  constructor
  · intro k x y u v h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := projections h
    ring
  ext ⟨a, b⟩
  simp only [locus, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨k, x, y, u, v, lo, hi, h, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := projections h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨lo, hi, rfl⟩
    refine ⟨2 * a, a - 1 / 2, a + 1 / 2, a + 1 / 2, 1 / 2 - a, by linarith,
      by linarith, ?_, ?_, ?_⟩
    · unfold feet
      exact ⟨by ring, by ring, by ring, by ring⟩
    · ring
    · ring

end Bariz.Turkey.TST1998.P1
