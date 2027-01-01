module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2008, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h197666p1087181)

## Restatement

In triangle $ABC$ with $\angle B>\angle C$, the internal and external
bisectors of $\angle A$ meet line $BC$ at $D$ and $E$, respectively.
Let $P$ vary on the ray from $E$ through $A$ beyond $A$. Put
$M=DP\cap AC$ and $Q=ME\cap AD$. Prove that the lines $PQ$ pass
through a fixed point.

## Solution

We show that $PQ$ passes through $B$. Use affine coordinates with
$A=(0,0)$, $E=(1,0)$ and $D=(0,1)$. Write $B=(b,1-b)$ and
$C=(c,1-c)$, where $0<b<1$ and $c<0$. By the angle bisector
theorems, $EB/EC=DB/DC$, so
$$
b(1-c)=-c(1-b).
$$
Write $P=(-p,0)$, $Q=(0,q)$, and $M=(x,y)=m(c,1-c)$.
The two lines $DP,EQ$ give $x=-p(1-y)$ and $y=q(1-x)$. Therefore
$$
p(1-q)(1-x)=-(1+p)x,\qquad q(1-x)=y.
$$
Since $by=-(1-b)x$ and $x\ne1$, we get
$(1-b)p(1-q)=(1+p)bq$, or $(b+p)q=p(1-b)$.
This is exactly the condition that $B$ lie on $PQ$. $\square$
-/

namespace Bariz.Turkey.TST2008.P1

public theorem solution {b c : ℝ} (hc : c < 0)
    (bisectors : b * (1 - c) = -c * (1 - b)) :
    ∀ p q m : ℝ, 0 < p →
      m * c = -p * (1 - m * (1 - c)) → m * (1 - c) = q * (1 - m * c) →
      (b + p) * q = p * (1 - b) := by
  intro p q m _hp dp eq
  have h : m * c ≠ 1 := by
    intro he
    rw [he, sub_self, mul_zero] at eq
    have := (mul_eq_zero.mp eq).resolve_right (by linarith)
    rw [this, zero_mul] at he
    exact zero_ne_one he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  linear_combination m * (1 + p) * bisectors - (1 - b) * dp - (b + p) * eq

end Bariz.Turkey.TST2008.P1
