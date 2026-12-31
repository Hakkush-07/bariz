module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2021, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570808p22067772)

## Restatement

Let $D$ lie on the arc $BC$ of $(ABC)$ not containing $A$.
Choose $E$ inside both triangles $ABC$ and $ADC$ so that
$\angle ABE=\angle BCE$. Let $(ADE)$ meet $AB$ again at $K$.
Put $L=EK\cap BC$, $M=EC\cap AD$ and $N=BM\cap DL$.
Prove that $\angle NEL=\angle NDE$.

## Solution

We use directed angles modulo $180^\circ$. Since $D,E$ lie on opposite
sides of $BC$, the circle $(CDE)$ meets $BC$ again at some $L'$.
Now
$$
\angle KED=\angle KAD=\angle BAD=\angle BCD=\angle L'CD=\angle L'ED,
$$
so $L'=L$.

The angle from $BE$ to $AD$ is
$$
\angle EBA+\angle BAD=\angle ECB+\angle BCD=\angle ECD,
$$
which is nonzero as $E$ lies inside $ADC$. Thus $F=AD\cap BE$ exists,
and $\angle EFD=\angle ECD$ places $F$ on the same circle.

Apply Pascal's theorem to the hexagon $EEFDLC$. The intersections
of opposite sides are
$$
EE\cap DL,\qquad EF\cap LC=B,\qquad FD\cap CE=M,
$$
where $EE$ denotes the tangent at $E$. Thus $EE\cap DL=N$.
To return to ordinary angles, note that $NL$ and $ND$ are the same ray
and $NE^2=NL\cdot ND$. Thus $\triangle NEL\sim\triangle NDE$, giving
$\angle NEL=\angle NDE$.
$\square$

## Formalization

The proof below verifies the incidences, the required instance of
Pascal and the final equality of ordinary angles in coordinates.
Put $E$ at the origin and use $EB,EC$ as basis vectors, taking $EB=1$.
Write $r=EC^2$, $s=BC^2-1$. The squared norm of $(x,y)$ is
$Q(x,y)=x^2+(r-s)xy+ry^2$.

Write $A=(-a,-b)$. The given equal angles have cotangents proportional
to $(a+1)/b+(r-s)/2$ and $r-(r-s)/2$, respectively. Hence $a+1=bs$.
Write $D=(d,z)$, $K=(1-sk,-k)$, $L=(1-w,w)$, $M=(0,m)$,
$N=(x,y)$. Putting $h=1-(1+s)w$, the circle $CDEL$ has equation
$Q(X,Y)=hX+rY$ and $F=(h,0)$. The Pascal step gives $hx+ry=0$.
-/

namespace Bariz.Turkey.TST2021.P3

open InnerProductGeometry
open scoped ComplexConjugate

@[expose] public noncomputable def Q (s r x y : ℝ) :=
  x ^ 2 + (r - s) * x * y + r * y ^ 2

/-- B=(1,0), C=(0,1), E=(0,0). The angle condition puts AB on
the parametrized line (1−st,−t). The first two circles pass through
B,C and E, respectively. -/
public structure Figure (s r b d z k w m x y : ℝ) : Prop where
  inABC : 0 < b ∧ 1 < s * b
  inADC : 0 < d ∧ 0 < b * d - (s * b - 1) * z
  arc : 0 < d + z - 1
  abcd : ∃ n : ℝ,
    Q s r (1 - s * b) (-b) = (1 - s * b) - r * b + n * (s * b + b) ∧
    Q s r d z = d + r * z + n * (1 - d - z)
  adek : ∃ i j : ℝ,
    Q s r (1 - s * b) (-b) = i * (1 - s * b) - j * b ∧
    Q s r (1 - s * k) (-k) = i * (1 - s * k) - j * k ∧
    Q s r d z = i * d + j * z
  second : b ≠ k
  ek : w * (1 - (s + 1) * k) = -k
  ad : m * (s * b - 1 + d) = (s * b - 1) * z - b * d
  bm : y = m * (1 - x)
  dl : (d + z - 1) * (x - 1 + w) = (d - 1 + w) * (x + y - 1)

variable {s r b d z k w m x y : ℝ}

private noncomputable def intercept (s w : ℝ) := 1 - (s + 1) * w

/-- First obtain the equation of (ABC). -/
private lemma original (f : Figure s r b d z k w m x y) :
    Q s r d z = d + r * z - b * r * (d + z - 1) := by
  obtain ⟨n, a, e⟩ := f.abcd
  have eq : b * r = n := by
    apply mul_right_cancel₀ (show s * b + b ≠ 0 by linarith [f.inABC.1, f.inABC.2])
    unfold Q at a
    linear_combination a
  rw [← eq] at e
  linear_combination e

/-- Compare the roots b,k on the line AB. The resulting equality
places (h,0) on AD, hence identifies the point F. -/
private lemma on_ad (hr : 0 < r) (f : Figure s r b d z k w m x y) :
    intercept s w * (b + z) = b * d - (s * b - 1) * z := by
  obtain ⟨i, j, a, e, t⟩ := f.adek
  unfold Q at a e
  have prod : 1 - i = r * (s + 1) * b * k := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr f.second)
    linear_combination b * e - k * a
  have sum : s * i + j - s - r = -r * (s + 1) * (b + k) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr f.second)
    linear_combination a - e
  let g := b * d - (s * b - 1) * z
  have secant : (s + 1) * k * g = g - (b + z) := by
    apply mul_left_cancel₀ hr.ne'
    unfold g
    linear_combination t - original f - (d - s * z) * prod + z * sum
  change intercept s w * (b + z) = g
  unfold intercept
  linear_combination (1 - (s + 1) * w) * secant - (s + 1) * g * f.ek

/-- Substituting h into the equation of (ABC) places D on Q = hx + ry. -/
private lemma cyclic (hr : 0 < r) (f : Figure s r b d z k w m x y) :
    d * (1 - intercept s w) = b * r * (d + z - 1) := by
  have circ := original f
  unfold Q at circ
  have h := on_ad hr f
  have nz := right_ne_zero_of_mul (h.trans_ne f.inADC.2.ne')
  apply mul_right_cancel₀ nz
  linear_combination -b * circ - d * h

/-- Pascal for EEFDLC, verified directly. -/
private lemma tangent (hr : 0 < r) (f : Figure s r b d z k w m x y) :
    intercept s w * x + r * y = 0 := by
  let h := intercept s w
  have h₁ : h * (b + z) = b * d - (s * b - 1) * z := on_ad hr f
  have h₂ : d * (1 - h) = b * r * (d + z - 1) := cyclic hr f
  have side : h * (m - z) = m * d := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul (h₁.trans_ne f.inADC.2.ne'))
    linear_combination (m - z) * h₁ - z * f.ad
  have line : d * (h + m * s) = m * r * (d + z - 1) := by
    apply mul_left_cancel₀ f.inABC.1.ne'
    linear_combination m * h₂ + d * h₁ + d * f.ad + d * side
  have wpos : w ≠ 0 := by
    intro ew
    have he : h = 1 := by simp [h, intercept, ew]
    rw [he, sub_self, mul_zero] at h₂
    exact (mul_pos (mul_pos f.inABC.1 hr) f.arc).ne h₂
  have defh : h = 1 - (s + 1) * w := rfl
  change h * x + r * y = 0
  apply mul_left_cancel₀ (mul_ne_zero f.arc.ne' wpos)
  linear_combination h * f.dl + ((d + z - 1) * w * r + h * (d - 1 + w)) * f.bm -
    (1 - x) * w * line + (1 - x) * d * m * defh - (1 - x) * (1 - w) * side

private lemma rotate (P A : ℂ) :
    angle P A = angle (1 : ℂ) (conj P * A) := by
  rw [angle, angle, norm_mul, Complex.norm_conj]
  simp [Complex.inner]
  congr 2
  ring

/-- Tangent-chord theorem for ordinary angles. Write D=N+t(L−N).
The identity |D|²=t|L|² gives t>0 and |N|²=t|L−N|². -/
private lemma angles {N L D : ℂ} {t : ℝ}
    (sec : D = N + t • (L - N)) (ne : t ≠ 1) (dn : D ≠ 0)
    (eq : Complex.normSq D = t * Complex.normSq L) :
    angle N L = angle (N - D) (-D) := by
  have tp : 0 < t :=
    pos_of_mul_pos_left (eq ▸ Complex.normSq_pos.mpr dn) (Complex.normSq_nonneg L)
  have prod : D * conj D = t * (L * conj L) := by
    rw [Complex.mul_conj, Complex.mul_conj, eq, Complex.ofReal_mul]
  rw [Complex.real_smul] at sec
  have power : N * conj N = t * ((L - N) * conj (L - N)) := by
    have nz : (1 : ℂ) ≠ t := by
      rw [← Complex.ofReal_one]
      exact fun h => ne.symm (Complex.ofReal_injective h)
    apply mul_left_cancel₀ (sub_ne_zero.mpr nz)
    rw [sec] at prod
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal] at prod ⊢
    linear_combination prod
  have similar : conj (N - D) * (-D) = t • (conj L * N) := by
    rw [sec, Complex.real_smul]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal] at power ⊢
    linear_combination -(t : ℂ) * power
  rw [angle_comm N L, rotate, rotate (N - D), similar, angle_smul_right_of_pos _ _ tp]

private lemma line (hr : 0 < r) (f : Figure s r b d z k w m x y) :
    ∃ t : ℝ, t ≠ 1 ∧ d = x + t * (1 - w - x) ∧ z = y + t * (w - y) := by
  have neg : m < 0 := by
    have pos : 0 < s * b - 1 + d := by linarith [f.inABC.2, f.inADC.1]
    apply neg_of_mul_neg_left _ pos.le
    linarith [f.ad, f.inADC.2]
  have nz : x + y - 1 ≠ 0 := by
    intro eq
    have onBC : x - 1 + w = 0 := by
      apply (mul_eq_zero_iff_left f.arc.ne').mp
      rw [f.dl, eq, mul_zero]
    have bad : w = 0 := by
      apply mul_left_cancel₀ (show 1 - m ≠ 0 by linarith)
      linear_combination f.bm + (1 - m) * onBC - eq
    have he : intercept s w = 1 := by rw [intercept, bad]; ring
    have impossible := cyclic hr f
    rw [he, sub_self, mul_zero] at impossible
    exact (mul_pos (mul_pos f.inABC.1 hr) f.arc).ne impossible
  let a := x + y - 1
  let t := 1 - (d + z - 1) / a
  have param : (1 - t) * (x + y - 1) = d + z - 1 := by
    unfold t
    rw [sub_sub_cancel]
    exact div_mul_cancel₀ _ nz
  refine ⟨t, ?_, ?_, ?_⟩
  · intro e
    rw [e, sub_self, zero_mul] at param
    exact f.arc.ne param
  · apply mul_right_cancel₀ nz
    linear_combination -f.dl - (x - 1 + w) * param
  · apply mul_right_cancel₀ nz
    linear_combination f.dl - (y - w) * param

/-- Return to orthonormal coordinates with B=1 and C=(p,q). -/
@[expose] public noncomputable def point (p q x y : ℝ) : ℂ := ⟨x + p * y, q * y⟩

public theorem solution {p q : ℝ} (hq : 0 < q) (len : r = p ^ 2 + q ^ 2)
    (cross : s = r - 2 * p) (f : Figure s r b d z k w m x y) :
    let N := point p q x y
    let L := point p q (1 - w) w
    let D := point p q d z
    EuclideanGeometry.angle N 0 L = EuclideanGeometry.angle N D 0 := by
  have norm (u v : ℝ) : Complex.normSq (point p q u v) = Q s r u v := by
    rw [cross, len]
    simp [point, Q, Complex.normSq_apply]
    ring
  have hr : 0 < r := by rw [len]; positivity
  obtain ⟨t, ne, dx, zy⟩ := line hr f
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, zero_sub]
  apply angles (t := t) _ ne
  · intro eq
    have zz : z = 0 := by
      apply (mul_eq_zero_iff_left hq.ne').mp
      exact congrArg Complex.im eq
    have xx := congrArg Complex.re eq
    exact f.inADC.1.ne' (by simpa [point, zz] using xx)
  · rw [norm, norm]
    have hd : Q s r d z = intercept s w * d + r * z := by
      linear_combination original f + cyclic hr f
    have hl : Q s r (1 - w) w = intercept s w * (1 - w) + r * w := by
      unfold Q intercept
      ring
    linear_combination hd - t * hl + intercept s w * dx + r * zy + (1 - t) * tangent hr f
  · rw [dx, zy]
    apply Complex.ext <;> simp [point, Complex.real_smul] <;> ring

end Bariz.Turkey.TST2021.P3
