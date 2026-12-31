module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2013, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564829p3302604)

## Restatement

Let $x,y,z$ be real numbers satisfying $x+y+z=0$ and $x^2+y^2+z^2=6$.
Find the maximum value of $|(x-y)(y-z)(z-x)|$.

## Solution

**Answer.** $6\sqrt3$.

Substituting $z=-x-y$ gives $x^2+xy+y^2=3$. Thus $(x-y)^2=3(1-xy)$,
and similarly for the other two differences. Since $xy+yz+zx=-3$, we get
$$
\begin{aligned}
(x-y)^2(y-z)^2(z-x)^2
&=27(1-xy)(1-yz)(1-zx)\\
&=27(4-x^2y^2z^2)\le108.
\end{aligned}
$$
Equality holds for $(x,y,z)=(\sqrt3,-\sqrt3,0)$. $\square$
-/

namespace Bariz.Turkey.JMO2013.P1

public theorem solution :
    (∃ x y z : ℝ, x + y + z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 6 ∧
      |(x - y) * (y - z) * (z - x)| = 6 * Real.sqrt 3) ∧
    ∀ x y z : ℝ, x + y + z = 0 → x ^ 2 + y ^ 2 + z ^ 2 = 6 →
      |(x - y) * (y - z) * (z - x)| ≤ 6 * Real.sqrt 3 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · refine ⟨Real.sqrt 3, -Real.sqrt 3, 0, by ring, by linarith, ?_⟩
    rw [abs_of_nonneg (by simp)]
    linarith [congrArg (· * Real.sqrt 3) sq]
  intro x y z sum squares
  have zz : z = -(x + y) := by linarith
  subst z
  have h : x ^ 2 + x * y + y ^ 2 = 3 := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow 6, sq]
  linarith only [congrArg (· ^ 3) h, sq_nonneg (x * y * -(x + y))]

end Bariz.Turkey.JMO2013.P1
