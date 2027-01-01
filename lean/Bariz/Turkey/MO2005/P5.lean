module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2005, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h375204p2070790)

## Restatement

Let $a,b,c$ be the side lengths of a triangle and $r$ its inradius.
Prove that
$$
\frac1{a^2}+\frac1{b^2}+\frac1{c^2}\le\frac1{4r^2}.
$$

## Solution

Let $s$ be the semiperimeter and set $x=s-a$, $y=s-b$, $z=s-c$.
Then $a=y+z$, $b=z+x$, $c=x+y$ and $s=x+y+z$.
By Heron's formula the area is $rs=\sqrt{sxyz}$, whence $r^2=xyz/s$.
Now $(y+z)^2\ge4yz$, so
$$
\frac1{a^2}+\frac1{b^2}+\frac1{c^2}
\le \frac1{4yz}+\frac1{4zx}+\frac1{4xy}
=\frac{s}{4xyz}=\frac1{4r^2}.
$$
$\square$

## Formalization

We express the inradius in terms of the three side lengths using Heron's formula.
-/

namespace Bariz.Turkey.MO2005.P5

@[expose] public noncomputable def inradius (a b c : ℝ) :=
  let s := (a + b + c) / 2
  √((s - a) * (s - b) * (s - c) / s)

private lemma pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / (x + y) ^ 2 ≤ 1 / (4 * x * y) :=
  one_div_le_one_div_of_le (by positivity) (by linarith only [sq_nonneg (x - y)])

public theorem solution {a b c : ℝ}
    (ha : a < b + c) (hb : b < c + a) (hc : c < a + b) :
    1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2 ≤ 1 / (4 * inradius a b c ^ 2) := by
  let s := (a + b + c) / 2
  let x := s - a
  let y := s - b
  let z := s - c
  have hx : 0 < x := by unfold x s; linarith
  have hy : 0 < y := by unfold y s; linarith
  have hz : 0 < z := by unfold z s; linarith
  have hs : s = x + y + z := by unfold x y z s; ring
  calc
    _ = 1 / (y + z) ^ 2 + 1 / (z + x) ^ 2 + 1 / (x + y) ^ 2 := by
      rw [show y + z = a by unfold y z s; ring,
        show z + x = b by unfold z x s; ring, show x + y = c by unfold x y s; ring]
    _ ≤ 1 / (4 * y * z) + 1 / (4 * z * x) + 1 / (4 * x * y) :=
      add_le_add (add_le_add (pair hy hz) (pair hz hx)) (pair hx hy)
    _ = _ := by
      change _ = 1 / (4 * √(x * y * z / s) ^ 2)
      rw [hs, Real.sq_sqrt (by positivity)]
      field_simp

end Bariz.Turkey.MO2005.P5
