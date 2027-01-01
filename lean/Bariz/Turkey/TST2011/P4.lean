module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2011, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419816p2370450)

## Restatement

Let $D$ be an interior point of side $BC$ of triangle $ABC$, and
let $I,I_1,I_2$ be the incenters of $ABC,ABD,ADC$, respectively.
Let $E$ be the second intersection of the circumcircles of $AI_1I$
and $ADI_2$, and $F$ that of the circumcircles of $AII_2$ and $AI_1D$.
Prove that if $AI_1=AI_2$, then
$$
\frac{EI}{FI}\cdot\frac{ED}{FD}=\frac{EI_1^2}{FI_2^2}.
$$

## Solution

The excenter of $ACD$ opposite $C$ lies on the lines $DI_1$ and $II_2$.
Call it $E'$. Since $I_2E'$ is a diameter of $(ADI_2)$ and
$$
\angle IE'I_1=\angle I_2AD=\angle IAI_1,
$$
we have $E'=E$. Similarly $F=DI_2\cap II_1$.

Take $D$ as origin, with $DI_1,DI_2$ the positive coordinate axes,
and set $AD=1$. Write
$$
A=(a,b),\quad I_1=(u,0),\quad I_2=(0,v),\quad E=(e,0),\quad F=(0,f).
$$
The two circles with diameters $EI_2$ and $FI_1$ give
$ae+bv=au+bf=1$. Hence
$$
a(e-u)=b(f-v),\qquad
a^2(e^2+v^2)=AI_2^2=AI_1^2=b^2(f^2+u^2).
$$
The lines $EI_2$ and $FI_1$ intersect at $I=(aeu,bfv)$.
Thus $EI=bf\sqrt{e^2+v^2}$ and $FI=ae\sqrt{f^2+u^2}$. Consequently
$$
\frac{EI}{FI}\cdot\frac{ED}{FD}
=\frac{b^2}{a^2}=\frac{(e-u)^2}{(f-v)^2},
$$
as desired. $\square$

## Formalization

In these coordinates $B=t(a,-b)$ with $t=BD$ and $C=w(-a,b)$ with
$w=CD$. The incenter formula gives $u=2at/(1+t+AB)$, and likewise
for $v$. We verify the incidences of $I,E,F$ directly.
-/

namespace Bariz.Turkey.TST2011.P4

@[expose] public def Incenter (a b t u : ℝ) : Prop :=
  ∃ s : ℝ, s ^ 2 = (a * t - a) ^ 2 + (-b * t - b) ^ 2 ∧ u * (1 + t + s) = 2 * a * t

/-- Incidence of I=(aeu,bfv) with the line from B through I₁. -/
private lemma bisector {a b t u v e f : ℝ} (ha : 0 < a) (ht : 0 < t)
    (unit : a ^ 2 + b ^ 2 = 1) (h : Incenter a b t u)
    (he : a * e + b * v = 1) (hf : a * u + b * f = 1) :
    b * t * (a * e * u - u) + (a * t - u) * (b * f * v) = 0 := by
  obtain ⟨s, hs, root⟩ := h
  have rel : t * (a - u) = u * (1 - a * u) := by
    apply mul_left_cancel₀ (show 4 * a * t ≠ 0 by positivity)
    linear_combination u ^ 2 * hs + u ^ 2 * (t + 1) ^ 2 * unit -
      (2 * a * t - u * (1 + t) + u * s) * root
  linear_combination b * t * u * he + v * (a * t - u) * hf +
    v * rel - t * u * v * unit

/-- The two circles through E=(e,0) have equations
X²+Y²−eX−vY=0 and X²+Y²−(u+e)X−kY+ue=0. -/
@[expose] public def Second (a b u v e x y : ℝ) : Prop :=
  a ^ 2 + b ^ 2 = a * e + b * v ∧
  ∃ k : ℝ, a ^ 2 + b ^ 2 - (u + e) * a - k * b + u * e = 0 ∧
    x ^ 2 + y ^ 2 - (u + e) * x - k * y + u * e = 0

private lemma second {a b u v e f : ℝ} (hb : 0 < b)
    (unit : a ^ 2 + b ^ 2 = 1) (he : a * e + b * v = 1) (hf : a * u + b * f = 1) :
    Second a b u v e (a * e * u) (b * f * v) := by
  let k := (1 - (u + e) * a + u * e) / b
  have hk : k * b = 1 - (u + e) * a + u * e := div_mul_cancel₀ _ hb.ne'
  refine ⟨unit.trans he.symm, k, by linarith, ?_⟩
  have xx : a * e * u - u = -b * v * u := by linear_combination u * he
  have yy : a * e * u - e = -b * f * e := by linear_combination e * hf
  have ke : b * u * e + b * f * v = k := by
    apply mul_right_cancel₀ hb.ne'
    linear_combination u * e * unit - (a * u - 1) * he + b * v * hf - hk
  linear_combination (a * e * u - e) * xx - b * v * u * yy + b * f * v * ke

/-- Squared lengths of EI and FI. -/
@[expose] public def distSq (e x y : ℝ) := (x - e) ^ 2 + y ^ 2

private lemma distance {a b u v e f : ℝ} (hf : a * u + b * f = 1) :
    distSq e (a * e * u) (b * f * v) = (b * f) ^ 2 * (e ^ 2 + v ^ 2) := by
  unfold distSq
  linear_combination e ^ 2 * (a * u - 1 - b * f) * hf

public theorem solution {a b t w u v e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hw : 0 < w)
    (unit : a ^ 2 + b ^ 2 = 1) (one : Incenter a b t u) (two : Incenter b a w v)
    (he : a * e + b * v = 1) (hf : a * u + b * f = 1)
    (equal : (a - u) ^ 2 + b ^ 2 = a ^ 2 + (b - v) ^ 2) :
    let x := a * e * u
    let y := b * f * v
    b * t * (x - u) + (a * t - u) * y = 0 ∧
    a * w * (y - v) + (b * w - v) * x = 0 ∧
    Second a b u v e x y ∧ Second b a v u f y x ∧
    distSq e x y * e ^ 2 * (f - v) ^ 4 = distSq f y x * f ^ 2 * (e - u) ^ 4 := by
  have unit' : b ^ 2 + a ^ 2 = 1 := by linarith
  have he' : b * v + a * e = 1 := by linarith
  have hf' : b * f + a * u = 1 := by linarith
  refine ⟨bisector ha ht unit one he hf, bisector hb hw unit' two hf' he',
    second hb unit he hf, second ha unit' hf' he', ?_⟩
  rw [distance hf, distance he']
  have eq : a ^ 2 * (e ^ 2 + v ^ 2) = b ^ 2 * (f ^ 2 + u ^ 2) := by
    linear_combination (a * e - b * v + 1) * he - (b * f - a * u + 1) * hf +
      (v ^ 2 - u ^ 2) * unit - equal
  have rel : a * (e - u) = b * (f - v) := by linear_combination he - hf
  apply mul_left_cancel₀ (pow_ne_zero 4 ha.ne')
  rw [show a ^ 4 * ((a * e) ^ 2 * (f ^ 2 + u ^ 2) * f ^ 2 * (e - u) ^ 4) =
      (a * e) ^ 2 * (f ^ 2 + u ^ 2) * f ^ 2 * (a * (e - u)) ^ 4 by ring, rel]
  linear_combination a ^ 2 * b ^ 2 * f ^ 2 * e ^ 2 * (f - v) ^ 4 * eq

end Bariz.Turkey.TST2011.P4
