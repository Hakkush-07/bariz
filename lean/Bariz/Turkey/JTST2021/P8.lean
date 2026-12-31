module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2021, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2571265p22074200)

## Restatement

Two circles $\omega_1,\omega_2$ of different radii are externally
tangent at $X$. Their common external tangents $AC$ and $BD$ touch
$\omega_1$ at $A,B$ and $\omega_2$ at $C,D$, respectively.
The line $CX$ meets $AB$ at $E$ and $\omega_1$ again at $F$.
The circle $(EFB)$ meets $AF$ again at $G$.
If $H=AX\cap CD$, prove that $E,G,H$ are collinear.

## Solution

The homothety centered at $X$ taking $\omega_2$ to $\omega_1$ sends $C$
to $F$. Thus the tangent at $F$ is parallel to $AC$, so $AF$ is a
diameter. In particular $AX\perp CX$.

We claim that $ACHE$ is a rhombus. Indeed, let $O$ be the center of
$\omega_1$. By symmetry $AB,CD$ are perpendicular to the line of centers
$OX$. Since $AF\perp AC$ and $O$ is the midpoint of $AF$, reflection
in $AX$ takes the line $OX$ to a line parallel to $AF$. Thus it takes
$AB$ to a line parallel to $AC$. This means $E$ is the reflection of
$C$ in $AX$. Similarly $H$ is the reflection of $A$ in $CX$, proving
the claim.

Now $\angle EBF=90^\circ$, so $EF$ is a diameter of $(EFB)$.
Hence $EG\perp AF$. But $EH\parallel AC$, so $EG$ and $EH$ coincide.
$\square$
-/

namespace Bariz.Turkey.JTST2021.P8

/-- Put X at the origin, A=(a,0), C=(0,c) and F=(0,−b).
The tangent AC is perpendicular to AF. The chords AB and CD
are perpendicular to (a,−b), the direction of the line of centers.
Write E=(0,e), H=(h,0) and G=(u,v). -/
public structure Figure (a b c e h u v : ℝ) : Prop where
  lengths : 0 < a ∧ 0 < b ∧ 0 < c
  tangent : a ^ 2 = b * c
  onAB : -b * e = a ^ 2
  onCD : a * h = -b * c
  onAF : b * u = a * (v + b)
  diameterEF : u ^ 2 + (v - e) * (v + b) = 0
  second : u ≠ 0 ∨ v ≠ -b

public theorem solution {a b c e h u v : ℝ} (f : Figure a b c e h u v) :
    h * (v - e) + e * u = 0 := by
  obtain ⟨ha, hb, _⟩ := f.lengths
  have eh : e = -c := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination -f.onAB - f.tangent
  have hh : h = -a := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination f.onCD + f.tangent
  have ne : v + b ≠ 0 := by
    intro z
    have eq : u = 0 := (mul_eq_zero_iff_left hb.ne').mp (by rw [f.onAF, z, mul_zero])
    exact (f.second.resolve_left (not_not.mpr eq)) (eq_neg_of_add_eq_zero_left z)
  have perp : a * u + b * (v - e) = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination b * f.diameterEF - u * f.onAF
  rw [eh, hh]
  rw [eh] at perp
  apply mul_left_cancel₀ hb.ne'
  linear_combination -a * perp + u * f.tangent

end Bariz.Turkey.JTST2021.P8
