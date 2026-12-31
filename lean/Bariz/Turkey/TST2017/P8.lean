module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2017, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455862p8375763)

## Restatement

In triangle $ABC$, the internal bisectors of $\angle B$ and $\angle C$
meet $AC$ and $AB$ at $D$ and $E$, respectively. Let $I_c$ be the excenter
opposite $C$ and let $F$ be the midpoint of $BI_c$. If
$$
CF^2=CE^2+DF^2,
$$
prove that $ABC$ is equilateral.

## Solution

Put $a=BC$, $b=CA$, $c=AB$ and $s=(a+b+c)/2$. Let $L$ and $K$ be the feet
of the perpendiculars from $I_c$ and $F$ to $BC$. The excircle touches
the extension of $CB$ beyond $B$ at $L$, with $CL=s$, and $K$ is the
midpoint of $BL$. Since $BI_c$ is the external bisector at $B$, we have
$BD\perp BF$. It follows that
$$
CE^2+BD^2=CF^2-BF^2=CK^2-BK^2=CB\cdot CL=as.
$$

By Stewart's theorem and the angle bisector theorem,
$$
BD^2=ac-AD\cdot DC,\qquad CE^2=ab-AE\cdot EB.
$$
Hence $AD\cdot DC+AE\cdot EB=a(s-a)$.

Let the incircle touch $AC,AB$ at $X,Y$. Then $AX=AY=s-a$ and
$XC+YB=a$, so
$$
AD\cdot DC+AE\cdot EB=AX\cdot XC+AY\cdot YB.
$$
But
$$
|AD-DC|=\frac{b|a-c|}{a+c}\le |a-c|=|AX-XC|,
$$
with equality only if $a=c$. Since the two pairs have the same sum,
$AD\cdot DC\ge AX\cdot XC$. Similarly $AE\cdot EB\ge AY\cdot YB$,
with equality only if $a=b$. Equality must hold in both, as desired.
$\square$

## Formalization

Take $B$ as origin and use $\overrightarrow{BA},\overrightarrow{BC}$ as basis.
The angle bisector theorem gives $D=(a,c)/(a+c)$ and $E=(a,0)/(a+b)$.
The excenter has barycentric coordinates $(a:b:-c)$, hence
$F=(a,-c)/(2(a+b-c))$. We compute all three squared distances from these
coordinates and express the difference as a sum of two nonnegative terms.
-/

namespace Bariz.Turkey.TST2017.P8

/-- Squared length from the cosine rule in the basis BA, BC. -/
@[expose] public noncomputable def normSq (a b c x y : ℝ) : ℝ :=
  c ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 + (a ^ 2 + c ^ 2 - b ^ 2) * x * y

@[expose] public noncomputable def cfSq (a b c : ℝ) : ℝ :=
  normSq a b c (a / (2 * (a + b - c))) (-c / (2 * (a + b - c)) - 1)

@[expose] public noncomputable def ceSq (a b c : ℝ) : ℝ :=
  normSq a b c (a / (a + b)) (-1)

@[expose] public noncomputable def dfSq (a b c : ℝ) : ℝ :=
  normSq a b c (a / (2 * (a + b - c)) - a / (a + c))
    (-c / (2 * (a + b - c)) - c / (a + c))

private noncomputable def gap (u v w : ℝ) :=
  (u - v) ^ 2 * ((u + v) ^ 2 - w ^ 2) / (u + v) ^ 2

private lemma gap_nonneg {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : w < u + v) : 0 ≤ gap u v w ∧ (gap u v w = 0 → u = v) := by
  have hs : 0 < (u + v) ^ 2 - w ^ 2 := by nlinarith
  unfold gap
  refine ⟨by positivity, ?_⟩
  intro e
  have eq := (div_eq_zero_iff.mp e).resolve_right (by positivity)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_right hs.ne'))

private lemma difference {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c < a + b) :
    4 * (cfSq a b c - ceSq a b c - dfSq a b c) = gap a c b + gap a b c := by
  have hp := sub_pos.mpr h
  have proj : cfSq a b c - dfSq a b c =
      a * (a + b + c) / 2 - (a * c - a * c * b ^ 2 / (a + c) ^ 2) := by
    unfold cfSq dfSq normSq
    field_simp
    ring
  rw [sub_right_comm, proj]
  unfold ceSq normSq gap
  field_simp
  ring

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : b < a + c) (h₂ : c < a + b) (h : cfSq a b c = ceSq a b c + dfSq a b c) :
    a = b ∧ b = c := by
  obtain ⟨p, eq⟩ := gap_nonneg ha hc hb h₁
  obtain ⟨q, eq'⟩ := gap_nonneg ha hb hc h₂
  have e := difference ha hb hc h₂
  have ab := eq' (by linarith)
  exact ⟨ab, ab.symm.trans (eq (by linarith))⟩

end Bariz.Turkey.TST2017.P8
