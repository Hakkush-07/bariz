module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2018, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1747648p11382296)

## Restatement

Let $P$ be an interior point of triangle $ABC$. The lines $AP,BP,CP$
meet sides $BC,CA,AB$ at $D,E,F$, respectively. A point $Q$ is taken
on the ray $BE$ with $E$ on segment $BQ$ and $\angle EDQ=\angle BDF$.
If $BE\perp AD$ and $DQ=2BD$, prove that $\angle FDE=60^\circ$.

## Solution

Take $D=(0,0)$, $P=(0,1)$, $A=(0,a)$ and $B=(-b,1)$. Write
$C=(bc,-c)$, $E=(e,1)$, $Q=(q,1)$ and $F=(x,y)$.

We first show that
$$
(b+2e)x+bey=0.
$$
Indeed, the lines $AC,AB,CP$ give
$$
(a+c)e=(a-1)bc,\qquad by=ab+(a-1)x,\qquad bc(y-1)=-(c+1)x.
$$
Multiplying the last two equations by $c$ and $a$, respectively, and
subtracting gives $bc(a-1)y=-(2ac+a-c)x$. The claim follows since
$(2ac+a-c)e=c(a-1)(b+2e)$.

Put $d=DE$ and $f=DF$. Comparing the cosines and sines of
$\angle EDQ$ and $\angle BDF$ and using $DQ=2BD$ gives
$$
f(1+eq)=2d(y-bx),\qquad f(q-e)=2d(by+x).
$$
Subtracting $e$ times the second equality from the first, we get
$$
fd^2=2d(y-bx-bey-ex)=2d(y+ex).
$$
Thus $\cos\angle FDE=(y+ex)/(fd)=1/2$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2018.P2

/-- D is the origin, P=(0,1), E=(e,1), F=(x,y), Q=(q,1).
Write d=DE, f=DF, u=BD and v=DQ. -/
public structure Figure (a b c e x y q d f u v : ℝ) : Prop where
  inside : 1 < a ∧ 0 < c
  lengths : 0 < d ∧ 0 < f ∧ 0 < u
  onAC : (a + c) * e = (a - 1) * b * c
  onAB : b * y = a * b + (a - 1) * x
  onCP : b * c * (y - 1) = -(c + 1) * x
  distance : d ^ 2 = 1 + e ^ 2
  distanceF : f ^ 2 = x ^ 2 + y ^ 2
  distanceB : u ^ 2 = b ^ 2 + 1
  distanceQ : v ^ 2 = q ^ 2 + 1
  twice : v = 2 * u
  cosine : u * f * (1 + e * q) = v * d * (y - b * x)
  sine : u * f * (q - e) = v * d * (b * y + x)

variable {a b c e x y q d f u v : ℝ}

private lemma relation (h : Figure a b c e x y q d f u v) :
    (b + 2 * e) * x + b * e * y = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero h.inside.2.ne' (sub_pos.mpr h.inside.1).ne')
  linear_combination a * e * h.onCP - c * e * h.onAB - x * h.onAC

/-- The cosine of angle FDE. -/
public theorem solution (h : Figure a b c e x y q d f u v) :
    (x * e + y) / (f * d) = 1 / 2 := by
  obtain ⟨hd, hf, hu⟩ := h.lengths
  have dot : f * (1 + e * q) = 2 * d * (y - b * x) := by
    apply mul_left_cancel₀ hu.ne'
    linear_combination h.cosine + d * (y - b * x) * h.twice
  have cross : f * (q - e) = 2 * d * (b * y + x) := by
    apply mul_left_cancel₀ hu.ne'
    linear_combination h.sine + d * (b * y + x) * h.twice
  apply (div_eq_div_iff (mul_pos hf hd).ne' (by norm_num)).mpr
  apply mul_left_cancel₀ hd.ne'
  linear_combination -dot + e * cross - f * h.distance + 2 * d * relation h

end Bariz.Turkey.MO2018.P2
