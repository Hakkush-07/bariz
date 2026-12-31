module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2013, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527837p2999857)

## Restatement

The incircle of a triangle $ABC$ has center $I$ and touches $BC$ at $D$.
Let $T$ be the midpoint of $ID$. The perpendicular to $AD$ through $I$
meets lines $AB,AC$ at $K,L$, respectively. The perpendicular to $AD$
through $T$ meets these lines at $M,N$, respectively. Prove that
$$
KM\cdot LN=BM\cdot CN.
$$

## Solution

Choose $D=(0,0)$, $B=(-u,0)$, $C=(v,0)$, $A=(a,h)$ and $I=(0,r)$.
Let $t$ be the length of the tangents from $A$ to the incircle.
Then $a^2+h^2=t^2+2hr$. Using $AB=u+t$ and $AC=v+t$ gives
$$
u(t-a)=hr=v(t+a).
$$
Write $f(X)=\overrightarrow{DX}\cdot\overrightarrow{DA}$. The two
perpendiculars are the lines $f(X)=hr$ and $f(X)=hr/2$. Thus
$$
\begin{aligned}
f(K)-f(M)&=f(L)-f(N)=hr/2,\\
f(M)-f(B)&=hr/2+ua=u(t+a)/2,\\
f(N)-f(C)&=hr/2-va=v(t-a)/2.
\end{aligned}
$$
The product of the last two differences is $(hr/2)^2$. Along either
sideline, absolute differences of $f$ are proportional to distances.
The same two factors of proportionality occur on both sides and are
nonzero since $f(K)\ne f(M)$ and $f(L)\ne f(N)$. This gives the result.
$\square$
-/

namespace Bariz.Turkey.TST2013.P5

/-- On a line through a vertex where f takes the value x, write the signed
distances to the two perpendiculars as p,q. Then f has slope m along the line. -/
@[expose] public def Cuts (x m p q w : ℝ) : Prop :=
  x + m * p = w ∧ x + m * q = w / 2

private lemma gap {x m p q w : ℝ} (cuts : Cuts x m p q w) :
    m * (p - q) = w / 2 := by
  linear_combination cuts.1 - cuts.2

/-- The coordinates k,m on BA are measured from B and l,n on CA from C.
The slopes of f along these oriented lines are i and j. -/
public theorem solution {u v a h r t k l m n i j : ℝ} (hh : 0 < h) (hr : 0 < r)
    (power : a ^ 2 + (h - r) ^ 2 = t ^ 2 + r ^ 2)
    (ab : (a + u) ^ 2 + h ^ 2 = (t + u) ^ 2)
    (ac : (a - v) ^ 2 + h ^ 2 = (t + v) ^ 2)
    (left : Cuts (-u * a) i k m (h * r)) (right : Cuts (v * a) j l n (h * r)) :
    |k - m| * |l - n| = |m| * |n| := by
  have first : u * (t - a) = h * r := by linear_combination (power - ab) / 2
  have second : v * (t + a) = h * r := by linear_combination (power - ac) / 2
  have bm : i * m = u * (t + a) / 2 := by linear_combination left.2 - first / 2
  have cn : j * n = v * (t - a) / 2 := by linear_combination right.2 - second / 2
  have pos : 0 < h * r / 2 := by positivity
  have hi : i ≠ 0 := left_ne_zero_of_mul (show i * (k - m) ≠ 0 by rw [gap left]; exact pos.ne')
  have hj : j ≠ 0 := left_ne_zero_of_mul (show j * (l - n) ≠ 0 by rw [gap right]; exact pos.ne')
  have eq : (k - m) * (l - n) = m * n := by
    apply mul_left_cancel₀ (mul_ne_zero hi hj)
    calc
      _ = i * (k - m) * (j * (l - n)) := by ring
      _ = u * (t - a) / 2 * (v * (t + a) / 2) := by rw [gap left, gap right, first, second]
      _ = i * m * (j * n) := by rw [bm, cn]; ring
      _ = _ := by ring
  rw [← abs_mul, ← abs_mul, eq]

end Bariz.Turkey.TST2013.P5
