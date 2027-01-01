module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1996, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433852p2451148)

## Restatement

The diagonals of a convex quadrilateral $ABCD$ with $[ABC]=[ADC]$
meet at $E$. The parallels through $E$ to $AD,DC,CB,BA$ meet
$AB,BC,CD,DA$ at $K,L,M,N$, respectively. Find $[KLMN]/[ABC]$.

## Solution

The equal areas give equal heights from $B,D$ to $AC$, so $E$ is
the midpoint of $BD$. The midpoint theorem in $ABD$ and $CBD$
now makes $K,L,M,N$ the four side midpoints. Their parallelogram
has sides parallel to the diagonals and half as long. Its area is
half that of $ABCD$, hence the answer is $1$. $\square$

## Formalization

Work in affine coordinates $A=(-a,0)$, $C=(c,0)$, $B=(0,-1)$,
$D=(0,d)$, with $E$ at the origin. Use $k,l,m,n$ for the fractions
along $AB,CB,CD,AD$ cut off by the four parallels. The determinant
of the diagonals $KM,LN$ gives twice the area of $KLMN$.
-/

namespace Bariz.Turkey.TST1996.P4

@[expose] public noncomputable def twice (K L M N : ℝ × ℝ) : ℝ :=
  (M.1 - K.1) * (N.2 - L.2) - (M.2 - K.2) * (N.1 - L.1)

public theorem solution {a c d k l m n : ℝ} (ha : 0 < a) (hc : 0 < c)
    (areas : a + c = (a + c) * d)
    (ek : k = (1 - k) * d) (el : l = (1 - l) * d)
    (em : m * d = 1 - m) (en : n * d = 1 - n) :
    twice (-a * (1 - k), -k) (c * (1 - l), -l)
      (c * (1 - m), m * d) (-a * (1 - n), n * d) / (a + c) = 1 := by
  have h := (add_pos ha hc).ne'
  have hd : d = 1 := mul_left_cancel₀ h (by rw [mul_one, ← areas])
  subst d
  have hk : k = 1 / 2 := by linarith
  have hl : l = 1 / 2 := by linarith
  have hm : m = 1 / 2 := by linarith
  have hn : n = 1 / 2 := by linarith
  rw [hk, hl, hm, hn, div_eq_iff h]
  dsimp [twice]
  ring

end Bariz.Turkey.TST1996.P4
