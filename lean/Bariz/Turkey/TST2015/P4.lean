module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2015, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072722p4670803)

## Restatement

Let $ABC$ be a triangle with $AB=AC$. Choose $D,E$ on the minor arcs
$AB,AC$ of its circumcircle, respectively, away from the endpoints.
Set $F=AD\cap BC$. Line $AE$ meets $(FDE)$ again at $G$. Prove that
$AC$ is tangent to $(ECG)$.

## Solution

Since $D$ lies on the minor arc $AB$, $F$ is beyond $B$ on ray $CB$.
Now $\angle ADB=180^\circ-\angle ACB=180^\circ-\angle ABC
=\angle ABF$. Thus triangles $ADB$ and $ABF$ are similar. It follows that
$$
AC^2=AB^2=AD\cdot AF=AE\cdot AG,
$$
where the last equality is power at $A$ with respect to $(FDE)$. By
the converse of the tangent-secant theorem, $AC$ is tangent to $(ECG)$
at $C$. $\square$

## Formalization

Set $A=(0,0)$, $B=(u,v)$, $C=(u,-v)$ and $F=(u,f)$. Write $D=tF$ and
$G=kE$. We express the three circles by their equations and prove
the power identities by subtraction. Tangency at $C$ means that $AC$
is perpendicular to the radius at $C$.
-/

namespace Bariz.Turkey.TST2015.P4

@[expose] public def OnCircle (a b c x y : ℝ) : Prop :=
  x ^ 2 + y ^ 2 + a * x + b * y + c = 0

variable {a b c x y k : ℝ}

private lemma secant (p : OnCircle a b c x y) (q : OnCircle a b c (k * x) (k * y))
    (ne : k ≠ 1) : c = k * (x ^ 2 + y ^ 2) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold OnCircle at p q
  linear_combination k * p - q

/-- The last circle has center (-r/2, -s/2). -/
public theorem solution {u v f t r s w : ℝ}
    (hu : u ≠ 0) (ht : t ≠ 0) (dt : t ≠ 1) (gk : k ≠ 1)
    (d : u * ((t * u) ^ 2 + (t * f) ^ 2) = (u ^ 2 + v ^ 2) * (t * u))
    (f₁ : OnCircle a b c u f) (d₁ : OnCircle a b c (t * u) (t * f))
    (e₁ : OnCircle a b c x y) (g₁ : OnCircle a b c (k * x) (k * y))
    (e₂ : OnCircle r s w x y) (g₂ : OnCircle r s w (k * x) (k * y))
    (c₂ : OnCircle r s w u (-v)) :
    (u + r / 2) * u + (-v + s / 2) * (-v) = 0 := by
  have h : t * (u ^ 2 + f ^ 2) = u ^ 2 + v ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hu ht)
    linear_combination d
  have power : w = u ^ 2 + v ^ 2 :=
    (secant e₂ g₂ gk).trans ((secant e₁ g₁ gk).symm.trans ((secant f₁ d₁ dt).trans h))
  unfold OnCircle at c₂
  linear_combination (c₂ - power) / 2

end Bariz.Turkey.TST2015.P4
