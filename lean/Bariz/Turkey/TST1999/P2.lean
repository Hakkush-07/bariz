module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1999, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h486989p2728774)

## Restatement

In cyclic quadrilateral $ABCD$, let $L$ and $N$ be the midpoints
of $AC$ and $BD$, respectively. If $BD$ bisects $\angle ANC$,
prove that $AC$ bisects $\angle BLD$.

## Solution

Let $X=AC\cap BD$. Take unit vectors along $XC,XD$ as oblique
coordinate axes, with dot product $u$ and positive sine $s$ between
them. Write
$$
A=(-a,0),\quad C=(c,0),\quad B=(0,-b),\quad D=(0,d).
$$
By intersecting chords, $ac=bd$. The midpoints are $L=(l,0)$ and
$N=(0,n)$ with $2l=c-a$ and $2n=d-b$.

Compare the angles made by $NA,NC$ with the negative second axis.
Their cotangents are $(n+au)/(as)$ and $(n-cu)/(cs)$, from the
dot products and determinants. Equality is equivalent to
$(c-a)n+2acu=0$. But this gives $(d-b)l+2bdu=0$, or
$$
\frac{l+bu}{bs}=\frac{l-du}{ds}.
$$
Thus $LB,LD$ make equal angles with the negative first axis.
Since they are on opposite sides of it, the line $AC$ bisects the
angle. $\square$
-/

namespace Bariz.Turkey.TST1999.P2

public theorem solution {a b c d l n u s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (cyclic : a * c = b * d)
    (midL : 2 * l = c - a) (midN : 2 * n = d - b)
    (bisect : (n + a * u) / (a * s) = (n - c * u) / (c * s)) :
    (l + b * u) / (b * s) = (l - d * u) / (d * s) := by
  have eq := (div_eq_div_iff (by positivity) (by positivity)).mp bisect
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination eq + s * n * midL - s * l * midN - 2 * s * u * cyclic

end Bariz.Turkey.TST1999.P2
