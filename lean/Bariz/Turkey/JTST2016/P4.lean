module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2016, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246261p6393898)

## Restatement

In trapezoid $ABCD$, $AB\parallel CD$ and $AB<CD$. The diagonals meet at $E$.
Let $F$ be the midpoint of the arc $BC$ of $(EBC)$ not containing $E$, and let
$G=EF\cap BC$. The circle $(BFD)$ meets ray $DA$ again at $H$ beyond $A$.
The circle $(AHB)$ meets $AC$ and $BD$ again at $M$ and $N$, respectively.
Set $P=BM\cap GH$ and $Q=GN\cap AC$. Prove that $P,Q,D$ are collinear.

## Solution

We claim that $G$ lies on $(AHB)$. Since $EF$ bisects $\angle BEC$,
the triangles $EBG$ and $EFC$ are similar. Thus
$$
EG\cdot EF=EB\cdot EC=EA\cdot ED,
$$
where the last equality follows from $AB\parallel CD$.
Also $\angle GEA=\angle DEF$, so $\triangle EGA\sim\triangle EDF$
with the same orientation. In directed angles modulo $180^\circ$,
$$
\angle AGB=\angle AGE+\angle EGB
=\angle FDE+\angle ECF
=\angle FDE+\angle EBF=\angle DFB.
$$
Consequently $\angle AGB=\angle DHB=\angle AHB$, proving the claim.

Now apply Pascal's theorem to the hexagon $HAMBNG$. The intersections
of opposite sides
are $AH\cap BN=D$, $AM\cap NG=Q$ and $MB\cap GH=P$, as desired. $\square$

## Formalization

Take $E$ as the origin with unit vectors along $EB$ and $EC$ as basis,
and normalize $EB=1$. Thus $A=(0,-a)$, $B=(1,0)$, $C=(0,ad)$ and
$D=(-d,0)$.
Write $t=\cos\angle BEC$. The squared length of $(x,y)$ is $x^2+2txy+y^2$.
We have $F=(f,f)$, $G=(g,g)$, $M=(0,m)$ and $N=(-am,0)$ by power at $E$.
We derive the circle condition for $G$ and prove the Pascal step algebraically.
-/

namespace Bariz.Turkey.JTST2016.P4

@[expose] public def Circle (t a m x y : ℝ) : Prop :=
  x ^ 2 + 2 * t * x * y + y ^ 2 - (1 - a * m) * x + (a - m) * y - a * m = 0

/-- H=(d(r−1),−ar), Q=(0,q), P=(x,y). The coefficient w is from
the equation of (BFD), while z parametrizes the line HG. -/
public structure Figure (a d t f g m r w q x y z : ℝ) : Prop where
  ha : 0 < a
  hd : 0 < d
  ht : t ^ 2 < 1
  hf : 0 < f
  hg : 0 < g
  hr : 1 < r
  arc : 2 * (1 + t) * f = 1 + a * d
  bc : (1 + a * d) * g = a * d
  onF : 2 * (1 + t) * f ^ 2 - (1 - d) * f - w * f - d = 0
  onH : (d * (r - 1)) ^ 2 + 2 * t * (d * (r - 1)) * (-a * r) +
    (-a * r) ^ 2 - (1 - d) * (d * (r - 1)) - w * (-a * r) - d = 0
  ahb : Circle t a m (d * (r - 1)) (-a * r)
  gn : q * g - a * m * g + a * q * m = 0
  bm : m * x + y - m = 0
  px : x = (1 - z) * (d * (r - 1)) + z * g
  py : y = (1 - z) * (-a * r) + z * g

variable {a d t f g m r w q x y z : ℝ}

private lemma powers (h : Figure a d t f g m r w q x y z) :
    m * (1 + d) = 2 * d * t + w := by
  let s := a ^ 2 + d ^ 2 - 2 * a * d * t
  have e : a ^ 2 + w * a - d = (1 - r) * s := by
    apply mul_left_cancel₀ (show r ≠ 0 by linarith [h.hr])
    unfold s
    linear_combination h.onH
  have k : (d + 1) * (d - a * m) = r * s := by
    apply mul_left_cancel₀ (show 1 - r ≠ 0 by linarith [h.hr])
    have eq := h.ahb
    unfold Circle at eq
    unfold s
    linear_combination eq
  apply mul_left_cancel₀ h.ha.ne'
  unfold s at e k
  linear_combination -e - k

private lemma on_circle (h : Figure a d t f g m r w q x y z) :
    Circle t a m g g := by
  have v : ((a + 1) * d - w) * f = d := by
    linear_combination h.onF - f * h.arc
  have u : 2 * (1 + t) * d * g - (1 - a) * d = m * (1 + d) := by
    apply mul_left_cancel₀ h.hf.ne'
    linear_combination d * (g - 1) * h.arc + d * h.bc + v - f * powers h
  have pos : 0 < 1 + a * d := add_pos one_pos (mul_pos h.ha h.hd)
  unfold Circle
  apply mul_left_cancel₀ pos.ne'
  linear_combination (2 * (1 + t) * g - (1 - a) * (1 + m)) * h.bc + a * u

/-- Eliminating the product xy from the conic and a pair of chords. -/
private lemma pascal_line {u v : ℝ} (on : Circle t a m u v)
    (nonzero : u * v ≠ 0) (ht : t ^ 2 < 1)
    (lines : (a * u + d * v + a * d) * (q * u - a * m * v + a * q * m) = 0) :
    a * (1 + m ^ 2 - 2 * m * t) * (q * u - d * v + d * q) =
      (a * m * q - a * d - d * q + a ^ 2 * m) * (m * u + v - m) := by
  let L := u + m * v + a * m
  have e : L * (m * u + v - m) = (1 + m ^ 2 - 2 * m * t) * (u * v) := by
    unfold L
    unfold Circle at on
    linear_combination m * on
  have k : a * L * (q * u - d * v + d * q) =
      (a * m * q - a * d - d * q + a ^ 2 * m) * (u * v) := by
    unfold L
    linear_combination lines
  have pos : 0 < 1 + m ^ 2 - 2 * m * t := by nlinarith [sq_nonneg (m - t)]
  have hL : L ≠ 0 := left_ne_zero_of_mul (e.symm ▸ mul_ne_zero pos.ne' nonzero)
  apply mul_left_cancel₀ hL
  linear_combination (1 + m ^ 2 - 2 * m * t) * k -
    (a * m * q - a * d - d * q + a ^ 2 * m) * e

/-- The equation of DQ at P. -/
public theorem solution (h : Figure a d t f g m r w q x y z) :
    q * x - d * y + d * q = 0 := by
  have u := pascal_line (a := a) (d := d) (q := q) h.ahb
    (mul_ne_zero (mul_ne_zero h.hd.ne' (sub_pos.mpr h.hr).ne')
      (mul_ne_zero (neg_ne_zero.mpr h.ha.ne') (show r ≠ 0 by linarith [h.hr])))
    h.ht (by apply mul_eq_zero.mpr; left; ring)
  have v := pascal_line (d := d) (q := q) (on_circle h) (mul_ne_zero h.hg.ne' h.hg.ne')
    h.ht (by rw [h.gn, mul_zero])
  have pos : 0 < 1 + m ^ 2 - 2 * m * t := by nlinarith [sq_nonneg (m - t), h.ht]
  apply mul_left_cancel₀ (mul_pos h.ha pos).ne'
  have e := h.bm
  rw [h.px, h.py] at e ⊢
  linear_combination
    (1 - z) * u + z * v + (a * m * q - a * d - d * q + a ^ 2 * m) * e

end Bariz.Turkey.JTST2016.P4
