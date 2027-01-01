module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1991, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396480p2204796)

## Restatement

Points $A',B',C'$ on the sides $BC,CA,AB$ of a triangle $ABC$ satisfy
$$
\frac{AB'}{B'C}=\frac{BC'}{C'A}=\frac{CA'}{A'B}=k.
$$
Prove that the triangle formed by $AA',BB',CC'$ has area
$\dfrac{(k-1)^2}{k^2+k+1}$ times the area of $ABC$.

## Solution

Use affine coordinates $A=(1,0)$, $B=(0,1)$ and $C=(0,0)$, which
preserve area ratios. Write $z=1-x-y$. The side ratios give
$A'=(0,k/(k+1))$, $B'=(1/(k+1),0)$ and $C'=(k/(k+1),1/(k+1))$.
The equations of the three cevians are therefore
$$
y=kz,\qquad z=kx,\qquad x=ky.
$$
Let $P=AA'\cap BB'$, $Q=BB'\cap CC'$ and $R=CC'\cap AA'$.
At $P$ we have $x+y+z=(1+k+k^2)x=1$. Setting $d=1+k+k^2$
and solving cyclically yields
$$
P=\frac{(1,k^2)}d,\qquad Q=\frac{(k,1)}d,\qquad R=\frac{(k^2,k)}d.
$$
Since $[ABC]=1/2$, the desired ratio is the absolute determinant
of $Q-P$ and $R-P$. It equals
$$
\frac{|(k-1)(k-k^2)-(1-k^2)(k^2-1)|}{d^2}
=\frac{(k-1)^2d}{d^2}=\frac{(k-1)^2}d.
$$
This includes $k=1$, when the three lines concur. $\square$
-/

namespace Bariz.Turkey.TST1991.P1

public abbrev Point := ℝ × ℝ

@[expose] public def OnAA (k : ℝ) (X : Point) : Prop := X.2 = k * (1 - X.1 - X.2)

@[expose] public def OnBB (k : ℝ) (X : Point) : Prop := 1 - X.1 - X.2 = k * X.1

@[expose] public def OnCC (k : ℝ) (X : Point) : Prop := X.1 = k * X.2

private lemma cyclic {x y z k : ℝ} (hk : 0 ≤ k)
    (sum : x + y + z = 1) (hy : y = k * z) (hz : z = k * x) :
    x = 1 / (k ^ 2 + k + 1) ∧ y = k ^ 2 / (k ^ 2 + k + 1) ∧ z = k / (k ^ 2 + k + 1) := by
  subst y z
  have hx : x = 1 / (k ^ 2 + k + 1) := by
    rw [eq_div_iff (by positivity)]
    refine Eq.trans ?_ sum
    ring
  exact ⟨hx, by rw [hx]; ring, by rw [hx]; ring⟩

public theorem solution {k : ℝ} (hk : 0 ≤ k) (P Q R : Point)
    (pa : OnAA k P) (pb : OnBB k P) (qb : OnBB k Q) (qc : OnCC k Q)
    (rc : OnCC k R) (ra : OnAA k R) :
    |(Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)| =
      (k - 1) ^ 2 / (k ^ 2 + k + 1) := by
  unfold OnAA at pa ra
  unfold OnBB at pb qb
  unfold OnCC at qc rc
  obtain ⟨px, py, _⟩ := cyclic hk (by ring) pa pb
  obtain ⟨qy, _, qx⟩ := cyclic hk (by ring) qb qc
  obtain ⟨_, rx, ry⟩ := cyclic hk (by ring) rc ra
  rw [px, py, qx, qy, rx, ry]
  have pos : 0 < k ^ 2 + k + 1 := by positivity
  refine (congrArg abs ?_).trans (abs_of_nonneg (by positivity))
  field_simp
  ring

end Bariz.Turkey.TST1991.P1
