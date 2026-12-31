module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2020, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2026353p14263647)

## Restatement

In triangle $ABC$, choose $D,E$ in the interiors of $AB,AC$, respectively,
so that $DE\parallel BC$. Put $P=BE\cap CD$. The circles $(APD),(BCD)$
meet again at $M$, and $(APE),(BCE)$ meet again at $N$.
Let $K$ be the midpoint of $BC$. Prove that $(KMN)$ is tangent
to $BC$ at $K$ and that its tangents at $M,N$ meet on $AP$
if $AP\ne BC$. If $AP=BC$, prove that these tangents are parallel.

## Solution

Take complex coordinates $K=0$, $B=-1$, $C=1$. Since $DE\parallel BC$,
$P$ lies on the median $AK$ between $A$ and $K$. Write $A=a$,
$P=p$, $M=m$ and $N=n$. Put
$$
u=\frac2{a+p},\qquad w=\frac{a-p}{a+p}.
$$
Thus $w$ is real and positive, while $u$ is nonreal.

The circles through $D,M$ give $\triangle MAB\sim\triangle MPC$
by directed angles. Thus
$$
(a-m)(1-m)=(-1-m)(p-m).
$$
Expanding and repeating the argument for $N$ gives
$$
\frac1m=u+w,\qquad \frac1n=u-w.
$$
Consequently the reciprocals lie on a horizontal line. This means
$K,M,N$ lie on a circle tangent to the real axis at $K$.

Write $r=1/m$ or $1/n$ and let $z$ denote a variable point. The circle
has equation
$$
(u-\bar u)z\bar z=\bar z-z.
$$
Indeed, dividing by $z\bar z$ for $z\ne0$ gives exactly the condition
$1/z-1/\bar z=u-\bar u$. Taking the linear part of the circle equation
at $1/r$ gives
$$
(u-\bar u)\left(\frac z{\bar r}+\frac{\bar z}r-\frac1{r\bar r}\right)
=\bar z-z.
$$
Since $r-\bar r=u-\bar u$, we can also write the tangent as
$$
r^2z-\bar r^2\bar z=u-\bar u.
$$
Subtracting the two tangent equations gives $uz=\bar u\bar z$.
Hence any common point lies on $AP$. Substituting back, we get
$$
(u\bar u-w^2)z=\bar u.
$$
If $AP\ne BC$, the coefficient is nonzero and the resulting point
indeed lies on both tangents. Otherwise there is no finite intersection,
so the tangents are parallel. $\square$
-/

namespace Bariz.Turkey.TST2020.P6

open scoped ComplexConjugate

/-- The circle through D with center D+o. -/
@[expose] public def Circle (D o X : ℂ) : Prop :=
  (X - D) * conj (X - D) = o * conj (X - D) + conj o * (X - D)

/-- A common point of (APD) and (BCD), with A,D,B and P,D,C collinear. -/
@[expose] public def Second (A P B C M : ℂ) : Prop :=
  ∃ D o v, A ≠ D ∧ P ≠ D ∧ B ≠ D ∧ C ≠ D ∧ M ≠ D ∧
    conj (A - D) * (B - D) = conj (B - D) * (A - D) ∧
    conj (P - D) * (C - D) = conj (C - D) * (P - D) ∧
    Circle D o A ∧ Circle D o P ∧ Circle D o M ∧
    Circle D v B ∧ Circle D v C ∧ Circle D v M

private noncomputable def slope (D X : ℂ) := conj (X - D) / (X - D)

private lemma chord {D X M o : ℂ} (hx : X ≠ D) (hm : M ≠ D)
    (a : Circle D o X) (b : Circle D o M) :
    conj (X - M) = o * (slope D X - slope D M) := by
  have e {Y : ℂ} (hy : Y ≠ D) (h : Circle D o Y) :
      conj (Y - D) = o * slope D Y + conj o := by
    unfold slope
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy)
    rw [mul_add, mul_left_comm _ o, mul_div_cancel₀ _ (sub_ne_zero.mpr hy)]
    unfold Circle at h
    linear_combination h
  rw [show X - M = X - D - (M - D) by ring, map_sub, e hx a, e hm b]
  ring

/-- The spiral similarity obtained from the two circles with common chord DM. -/
private lemma spiral {A P B C M : ℂ} (h : Second A P B C M) :
    (A - M) * (C - M) = (B - M) * (P - M) := by
  obtain ⟨D, o, v, ha, hp, hb, hc, hm, dab, dpc, a, p, m, b, c, m'⟩ := h
  have ab : slope D A = slope D B :=
    (div_eq_div_iff (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)).mpr dab
  have pc : slope D P = slope D C :=
    (div_eq_div_iff (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hc)).mpr dpc
  apply (starRingEnd ℂ).injective
  rw [map_mul, map_mul, chord ha hm a m, chord hc hm c m', chord hb hm b m', chord hp hm p m,
    ab, pc]
  ring

/-- A circle with equation δ z z̄ = z̄ − z has center 1/δ, purely imaginary.
At 1/r its tangent has equation r² z − r̄² z̄ = δ. -/
@[expose] public def Tangent (r z : ℂ) : Prop :=
  r ^ 2 * z - conj r ^ 2 * conj z = r - conj r

/-- The intersection P is on the median from A. Here u=2/(A+P) and
w=(A−P)/(A+P) are the parameters used in the written solution. -/
public structure Figure (A P M N u w : ℂ) : Prop where
  left : Second A P (-1) 1 M
  right : Second A P 1 (-1) N
  scale : u * (A + P) = 2
  ratio : w * (A + P) = A - P
  real : conj w = w
  diff : w ≠ 0
  off : u ≠ conj u

variable {A P M N u w : ℂ}

private lemma reciprocal (f : Figure A P M N u w) :
    (u + w) * M = 1 ∧ (u - w) * N = 1 := by
  have nz := right_ne_zero_of_mul (f.scale.trans_ne (by norm_num))
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination M * f.scale + M * f.ratio - spiral f.left
  · apply mul_left_cancel₀ nz
    linear_combination N * f.scale - N * f.ratio + spiral f.right

/-- The radius to X is perpendicular to the line XZ. -/
@[expose] public def OnTangent (o X Z : ℂ) : Prop :=
  (Z - X) * conj (X - o) + conj (Z - X) * (X - o) = 0

private lemma at_point {X r o : ℂ} (hr : r * X = 1) (ho : (r - conj r) * o = 1)
    (im : conj o = -o) :
    Circle 0 o X ∧ ∀ Z, OnTangent o X Z ↔ Tangent r Z := by
  have hc : conj r * conj X = 1 := by rw [← map_mul, hr, map_one]
  have nz := left_ne_zero_of_mul (ho.trans_ne one_ne_zero)
  have rx : r ≠ 0 := left_ne_zero_of_mul (hr.trans_ne one_ne_zero)
  have ry : conj r ≠ 0 := left_ne_zero_of_mul (hc.trans_ne one_ne_zero)
  have t : (r - conj r) * (X - o) = -conj r * X := by
    linear_combination hr - ho
  have s : (r - conj r) * conj (X - o) = r * conj X := by
    rw [map_sub, im]
    linear_combination ho - hc
  constructor
  · simp only [Circle, sub_zero, im]
    apply mul_left_cancel₀ nz
    linear_combination conj X * hr - X * hc + (X - conj X) * ho
  · intro Z
    unfold OnTangent Tangent
    rw [map_sub (starRingEnd ℂ) Z X, ← sub_eq_zero (a := r ^ 2 * Z - _)]
    have eq : (r * conj r * (r - conj r)) *
        ((Z - X) * conj (X - o) + (conj Z - conj X) * (X - o)) =
        r ^ 2 * Z - conj r ^ 2 * conj Z - (r - conj r) := by
      linear_combination r * conj r * ((Z - X) * s + (conj Z - conj X) * t) +
        r ^ 2 * (Z - X) * hc - conj r ^ 2 * (conj Z - conj X) * hr - r * hr + conj r * hc
    rw [← eq, mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero rx ry) nz)]

private lemma both {z : ℂ} (f : Figure A P M N u w) (a : Tangent (u + w) z)
    (b : Tangent (u - w) z) :
    u * z = conj u * conj z ∧ (u * conj u - w ^ 2) * z = conj u := by
  simp only [Tangent, map_add, map_sub, f.real] at a b
  have line : u * z = conj u * conj z := by
    apply mul_left_cancel₀ (show 4 * w ≠ 0 from mul_ne_zero (by norm_num) f.diff)
    linear_combination a - b
  refine ⟨line, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr f.off)
  linear_combination conj u * a - (conj u + w) ^ 2 * line

private lemma diameter (f : Figure A P M N u w) :
    (A - P) * conj (A - P) = 4 ↔ u * conj u - w ^ 2 = 0 := by
  have nz := right_ne_zero_of_mul (f.scale.trans_ne (by norm_num))
  have eq : (A - P) * conj (A - P) - 4 =
      -(u * conj u - w ^ 2) * ((A + P) * conj (A + P)) := by
    rw [← f.ratio, map_mul, f.real]
    have e : conj u * conj (A + P) = 2 := by
      rw [← map_mul, f.scale, show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    linear_combination conj u * conj (A + P) * f.scale + 2 * e
  have nz' : conj (A + P) ≠ 0 := by simpa only [ne_eq, map_eq_zero] using nz
  rw [← sub_eq_zero, eq, mul_eq_zero_iff_right (mul_ne_zero nz nz'), neg_eq_zero]

/-- The other circle of the example touches the open segment BC at K'.
Its two tangents meet off AP. -/
public theorem counterexample :
    ∃ A P M N u w K' o Z : ℂ, Figure A P M N u w ∧
      0 < K'.re ∧ K'.re < 1 ∧ K'.im = 0 ∧ 0 < o.im ∧ o.re = 0 ∧
      Circle K' o M ∧ Circle K' o N ∧
      OnTangent (K' + o) M Z ∧ OnTangent (K' + o) N Z ∧
      Z * conj (A - P) ≠ conj Z * (A - P) := by
  let A : ℂ := ⟨9 / 13, 6 / 13⟩
  let P : ℂ := ⟨3 / 13, 2 / 13⟩
  let M : ℂ := ⟨2 / 5, 1 / 5⟩
  let N : ℂ := ⟨1 / 2, 1 / 2⟩
  let K' : ℂ := ⟨2 / 3, 0⟩
  let o : ℂ := ⟨0, 5 / 18⟩
  let Z : ℂ := ⟨9 / 26, 5 / 13⟩
  have left : Second A P (-1) 1 M := by
    refine ⟨⟨-2 / 13, 3 / 13⟩, ⟨4 / 13, 7 / 13⟩, ⟨2 / 13, -29 / 13⟩, ?_⟩
    norm_num [Circle, A, P, M, Complex.ext_iff]
  have right : Second A P 1 (-1) N := by
    refine ⟨⟨11 / 13, 3 / 13⟩, ⟨-4 / 13, -1 / 26⟩, ⟨-11 / 13, -19 / 26⟩, ?_⟩
    norm_num [Circle, A, P, N, Complex.ext_iff]
  refine ⟨A, P, M, N, ⟨3 / 2, -1⟩, ⟨1 / 2, 0⟩, K', o, Z,
    ⟨left, right, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [Circle, OnTangent, A, P, M, N, K', o, Z, Complex.ext_iff]

/-- For the midpoint circle the ordinary tangents meet on AP, unless
M,N are antipodal, in which case there is no finite intersection. -/
public theorem solution (f : Figure A P M N u w) :
    M ≠ N ∧ ∃ o : ℂ, conj o = -o ∧ o ≠ 0 ∧ Circle 0 o M ∧ Circle 0 o N ∧
      (∀ z, OnTangent o M z → OnTangent o N z →
        z * conj (A - P) = conj z * (A - P)) ∧
      ((∃ z, OnTangent o M z ∧ OnTangent o N z) ↔ (A - P) * conj (A - P) ≠ 4) ∧
      ((A - P) * conj (A - P) = 4 → M + N = 2 * o) := by
  obtain ⟨hm, hn⟩ := reciprocal f
  have nu := left_ne_zero_of_mul (f.scale.trans_ne (by norm_num))
  have ne := sub_ne_zero.mpr f.off
  let o := (u - conj u)⁻¹
  have ho : (u - conj u) * o = 1 := mul_inv_cancel₀ ne
  have im : conj o = -o := by
    unfold o
    rw [map_inv₀, map_sub, starRingEnd_self_apply, ← neg_sub u, inv_neg]
  obtain ⟨cm, tm⟩ := at_point hm (o := o) (by rw [map_add, f.real]; linear_combination ho) im
  obtain ⟨cn, tn⟩ := at_point hn (o := o) (by rw [map_sub, f.real]; linear_combination ho) im
  refine ⟨?_, o, im, inv_ne_zero ne, cm, cn, ?_, ?_, ?_⟩
  · intro e
    rw [← e] at hn
    exact mul_ne_zero f.diff (right_ne_zero_of_mul (hm.trans_ne one_ne_zero))
      (by linear_combination (hm - hn) / 2)
  · intro z a b
    have line := (both f ((tm z).mp a) ((tn z).mp b)).1
    have scale : conj u * conj (A + P) = 2 := by
      rw [← map_mul, f.scale, show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    rw [← f.ratio, map_mul, f.real]
    apply mul_left_cancel₀ nu
    linear_combination w * conj (A + P) * line - w * conj z * (f.scale - scale)
  · rw [ne_eq, diameter f]
    constructor
    · rintro ⟨z, a, b⟩ zero
      have eq := (both f ((tm z).mp a) ((tn z).mp b)).2
      rw [zero, zero_mul] at eq
      exact nu (by simpa using eq.symm)
    · intro nz
      let z := conj u / (u * conj u - w ^ 2)
      have a : z * (u * conj u - w ^ 2) = conj u := div_mul_cancel₀ _ nz
      have b : conj z * (u * conj u - w ^ 2) = u := by
        have h := congrArg (starRingEnd ℂ) a
        rw [map_mul, map_sub, map_mul, map_pow, f.real, starRingEnd_self_apply,
          mul_comm (conj u) u] at h
        exact h
      refine ⟨z, (tm z).mpr ?_, (tn z).mpr ?_⟩
      · simp only [Tangent, map_add, f.real]
        apply mul_right_cancel₀ nz
        linear_combination (u + w) ^ 2 * a - (conj u + w) ^ 2 * b
      · simp only [Tangent, map_sub, f.real]
        apply mul_right_cancel₀ nz
        linear_combination (u - w) ^ 2 * a - (conj u - w) ^ 2 * b
  · intro eq
    have dia := (diameter f).mp eq
    apply mul_left_cancel₀ (mul_ne_zero nu ne)
    linear_combination (u - w) * hm + (u + w) * hn - (M + N) * dia - 2 * u * ho

end Bariz.Turkey.TST2020.P6
