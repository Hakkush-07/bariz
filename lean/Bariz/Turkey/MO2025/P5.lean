module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2025, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3733856p36709957)

## Restatement

In triangle $ABC$, let $D,E,F$ be the feet of the altitudes from
$A,B,C$, respectively, and let $H$ be the orthocenter. A line through $H$
meets $EF,FD,DE$ at $X,Y,Z$, respectively. The circles $(XBF)$ and $(XCE)$
meet again at $A_1$, the circles $(YCD)$ and $(YAF)$ meet again at $B_1$,
and the circles $(ZAE)$ and $(ZBD)$ meet again at $C_1$. Prove that
$A_1D,B_1E,C_1F$ are concurrent.

## Solution

Write $P=A_1$, $Q=B_1$, $R=C_1$. Projecting onto $AB,AC,AD$ gives the
following equality of signed products.
$$
AB\cdot AF=AC\cdot AE=AH\cdot AD.
$$
Thus $A$ has equal powers with respect to the two circles through $X,P$.
Their radical axis is $XP$, so $A,X,P$ are collinear and
$AP\cdot AX=AH\cdot AD$. The inversion about $A$ with this signed power
exchanges $F,E,X$ with $B,C,P$, respectively. Hence $P$ lies on $(ABC)$.

Use complex coordinates centered at the circumcenter $O$. Write $a,b,c,p$
for the coordinates of $A,B,C,P$ and $r$ for the squared circumradius.
For a nonzero vector $v$ write $\delta(v)=v/\bar v$. This encodes its
direction modulo $180^\circ$. Let $t$ denote the direction of the given line.

The similar triangles $APD$ and $AHX$ give
$$
\delta(DP)t=\delta(AH)\delta(AP).
$$
Since $h=a+b+c$, we have $\delta(AH)=bc/r$. The direction of a chord
with endpoints $a,p$ is $-ap/r$. It follows that
$$
\delta(DP)=-\frac{p}{r}\cdot\frac{abc}{rt}.
$$
Thus $DP$ passes through the point $z=abc/(rt)$ on the circumcircle.
Its formula is symmetric in $a,b,c$, so $EQ$ and $FR$ pass through it too. $\square$

## Formalization

The formal statement uses the complex plane with an arbitrary origin.
The distinctness conditions make the triangles, circles and lines in the
problem well defined. No assumption about the triangle being acute is needed.
-/

open EuclideanGeometry
open scoped ComplexConjugate RealInnerProductSpace Affine

namespace Bariz.Turkey.MO2025.P5

variable {A B C D E F H X Y Z P Q R O W : ℂ}

/-- The foot D of AH lies on BC. -/
public structure Altitude (A B C D H : ℂ) : Prop where
  foot : D ∈ line[ℝ, B, C]
  axis : H ∈ line[ℝ, A, D]
  right : ⟪A - D, B - C⟫ = 0
  proper : D ≠ A
  base : B ≠ C

/-- The second intersection P of the two distinct circles XBF and XCE. -/
public structure Crossing (B C D E F H W X P : ℂ) : Prop where
  cut : X ∈ line[ℝ, E, F]
  through : X ∈ line[ℝ, H, H + W]
  second : P ≠ X
  definesLine : P ≠ D
  bf : B ≠ F
  ce : C ≠ E
  circles : ∃ s t : Sphere ℂ, s.center ≠ t.center ∧
    X ∈ s ∧ B ∈ s ∧ F ∈ s ∧ P ∈ s ∧ X ∈ t ∧ C ∈ t ∧ E ∈ t ∧ P ∈ t

lemma along (h : X ∈ line[ℝ, A, B]) : ∃ r : ℝ, X - A = r * (B - A) := by
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := A) (p₂ := B) |>.mp
    (show (X -ᵥ A) +ᵥ A ∈ line[ℝ, A, B] by simpa using h)
  exact ⟨r, by simpa only [vsub_eq_sub, Complex.real_smul] using hr.symm⟩

lemma aligned (h : X ∈ line[ℝ, A, B]) :
    (B - A) * conj (X - A) = (X - A) * conj (B - A) := by
  obtain ⟨r, hr⟩ := along h
  rw [hr, map_mul, Complex.conj_ofReal]
  ring

lemma on_line (ba : B ≠ A) (h : (B - A) * conj (X - A) = (X - A) * conj (B - A)) :
    X ∈ line[ℝ, A, B] := by
  have real : conj ((X - A) / (B - A)) = (X - A) / (B - A) := by
    rw [map_div₀, div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr ba))
      (sub_ne_zero.mpr ba), mul_comm, h]
  obtain ⟨r, eq⟩ := Complex.conj_eq_iff_real.mp real
  rw [← vsub_vadd X A, vadd_left_mem_affineSpan_pair]
  exact ⟨r, by rw [vsub_eq_sub, Complex.real_smul, ← eq, div_mul_cancel₀ _ (sub_ne_zero.mpr ba),
    vsub_eq_sub]⟩

lemma perp {u v : ℂ} (h : ⟪u, v⟫ = 0) : u * conj v + v * conj u = 0 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply] at h
  change (v * conj u).re = 0 at h
  have eq := Complex.add_conj (v * conj u)
  rw [map_mul, starRingEnd_self_apply, h, mul_zero, Complex.ofReal_zero] at eq
  rw [add_comm, mul_comm u]
  exact eq

lemma Altitude.normal (d : Altitude A B C D H) :
    (H - A) * conj (B - C) + (B - C) * conj (H - A) = 0 := by
  obtain ⟨r, hr⟩ := along d.axis
  rw [hr, map_mul, Complex.conj_ofReal]
  have hd := perp d.right
  simp only [map_sub] at hd ⊢
  linear_combination -(r : ℂ) * hd

/-- AB · AF = AH · AD as signed products, by projecting on AB and AD. -/
lemma projections (d : Altitude A B C D H) (f : Altitude C A B F H) :
    (B - A) * conj (F - A) = (H - A) * conj (D - A) := by
  obtain ⟨u, hu⟩ := along f.axis
  obtain ⟨v, hv⟩ := along d.foot
  have ha := perp f.right
  have hb := d.normal
  have hc := aligned f.foot
  have hd := aligned d.axis
  have hf : (H - F) * conj (B - A) + (B - A) * conj (H - F) = 0 := by
    rw [show H - F = (H - C) - (F - C) by ring, hu]
    simp only [map_sub, map_mul, Complex.conj_ofReal] at ha ⊢
    linear_combination ((u : ℂ) - 1) * ha
  have hd' : (H - A) * conj (B - D) + (B - D) * conj (H - A) = 0 := by
    rw [← neg_sub D B, hv]
    simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal] at hb ⊢
    linear_combination (v : ℂ) * hb
  simp only [map_sub] at hc hd hf hd' ⊢
  linear_combination (hc + hd - hf + hd') / 2

lemma Altitude.flip (d : Altitude A B C D H) : Altitude A C B D H := by
  refine ⟨?_, d.axis, ?_, d.proper, d.base.symm⟩
  · rw [AffineSubspace.affineSpan_pair_comm]
    exact d.foot
  · rw [← neg_sub B C, inner_neg_right, d.right, neg_zero]

def power (s : Sphere ℂ) (A : ℂ) :=
  (s.center - A) * conj (s.center - A) - s.radius ^ 2

variable {s t : Sphere ℂ}

lemma circle_eq (A : ℂ) (hx : X ∈ s) :
    (X - A) * conj (X - A) + power s A =
      (X - A) * conj (s.center - A) + (s.center - A) * conj (X - A) := by
  have eq := Complex.mul_conj (X - s.center)
  rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hx, Complex.ofReal_pow] at eq
  unfold power
  simp only [map_sub] at eq ⊢
  linear_combination eq

/-- The signed secant product for any two distinct points on a circle. -/
lemma secant (hx : X ∈ s) (hy : Y ∈ s) (ne : X ≠ Y)
    (col : (X - A) * conj (Y - A) = (Y - A) * conj (X - A)) :
    (X - A) * conj (Y - A) = power s A := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (Y - A) * circle_eq A hx - (X - A) * circle_eq A hy +
    (X - s.center) * col

/-- Equal powers put A on the radical axis XP. -/
lemma radical_axis (hx : X ∈ s) (hp : P ∈ s) (hx' : X ∈ t) (hp' : P ∈ t)
    (ne : s.center ≠ t.center) (eq : power s A = power t A) :
    (P - A) * conj (X - A) = (X - A) * conj (P - A) := by
  have axis {U : ℂ} (u : U ∈ s) (v : U ∈ t) :
      (U - A) * conj (s.center - t.center) + (s.center - t.center) * conj (U - A) = 0 := by
    have hu := circle_eq A u
    have hv := circle_eq A v
    simp only [map_sub] at hu hv ⊢
    linear_combination hv - hu + eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (P - A) * axis hx hx' - (X - A) * axis hp hp'

lemma inversion (d : Altitude A B C D H) (e : Altitude B C A E H)
    (f : Altitude C A B F H) (p : Crossing B C D E F H W X P) :
    (P - A) * conj (X - A) = (H - A) * conj (D - A) := by
  obtain ⟨s, t, ne, hx, hb, hf, hp, hx', hc, he, hp'⟩ := p.circles
  have ks := (secant hb hf p.bf (aligned f.foot)).symm.trans (projections d f)
  have kt := (secant hc he p.ce (aligned e.flip.foot)).symm.trans (projections d.flip e.flip)
  have col := radical_axis hx hp hx' hp' ne (ks.trans kt.symm)
  exact (secant hp hx p.second col).trans ks

/-- Squared distance in complex coordinates. -/
def sqLen (z : ℂ) := z * conj z

lemma sqLen_ne {z : ℂ} (h : z ≠ 0) : sqLen z ≠ 0 :=
  mul_ne_zero h ((map_ne_zero (starRingEnd ℂ)).mpr h)

lemma center (d : Altitude A B C D H) (ho : 2 * O = A + B + C - H) :
    sqLen (B - O) = sqLen (C - O) := by
  have e := d.normal
  have e' := congrArg (starRingEnd ℂ) ho
  unfold sqLen
  simp only [map_add, map_sub, map_mul, map_ofNat] at e e' ⊢
  linear_combination ((conj C - conj B) * ho + (C - B) * e' + e) / 2

/-- Inversion about A takes the circumcircle through A to a line.
For the inverse pair B,F write the circle equation as a linear equation in F. -/
def polar (A O : ℂ) (k x : ℂ) :=
  k + (x - A) * conj (A - O) + (A - O) * conj (x - A)

lemma invert_eq {k : ℂ} (i : (B - A) * conj (F - A) = k)
    (real : conj k = k) :
    (F - A) * (sqLen (B - O) - sqLen (A - O)) = (B - A) * polar A O k F := by
  have j := congrArg (starRingEnd ℂ) i
  rw [map_mul, starRingEnd_self_apply, real] at j
  unfold sqLen polar
  simp only [map_sub] at i j ⊢
  linear_combination (B - O) * j - (A - O) * i

lemma polar_line {k : ℂ} (he : polar A O k E = 0) (hf : polar A O k F = 0)
    (hx : X ∈ line[ℝ, E, F]) : polar A O k X = 0 := by
  obtain ⟨r, hr⟩ := along hx
  rw [show X = E + r * (F - E) by linear_combination hr]
  unfold polar at *
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal] at he hf ⊢
  linear_combination (1 - (r : ℂ)) * he + (r : ℂ) * hf

/-- F,E,X are collinear, so their inverses B,C,P are on the same circle through A. -/
lemma on_circumcircle (d : Altitude A B C D H) (e : Altitude B C A E H)
    (f : Altitude C A B F H) (p : Crossing B C D E F H W X P)
    (ho : 2 * O = A + B + C - H) (xa : X ≠ A) :
    sqLen (P - O) = sqLen (A - O) := by
  let k := (H - A) * conj (D - A)
  have real : conj k = k := by
    unfold k
    rw [map_mul, starRingEnd_self_apply, mul_comm, aligned d.axis]
  have eq (b y : ℂ) (ne : b ≠ A) (r : sqLen (b - O) = sqLen (A - O))
      (i : (b - A) * conj (y - A) = k) : polar A O k y = 0 := by
    have h := invert_eq (O := O) i real
    rw [r, sub_self, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr ne)
  have hf := eq B F f.base.symm (center f (by linear_combination ho)).symm (projections d f)
  have he := eq C E e.base (center e (by linear_combination ho)) (projections d.flip e.flip)
  have h := invert_eq (O := O) (inversion d e f p) real
  rw [polar_line he hf p.cut, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr xa))

/-- A direction is encoded by z / conj z, unchanged by real scaling. -/
noncomputable def dir (z : ℂ) := z / conj z

lemma dir_ne {z : ℂ} (h : z ≠ 0) : dir z ≠ 0 :=
  div_ne_zero h ((map_ne_zero (starRingEnd ℂ)).mpr h)

lemma dir_mul (x y : ℂ) : dir (x * y) = dir x * dir y := by
  simp only [dir, map_mul, div_mul_div_comm]

lemma dir_conj (x : ℂ) : dir (conj x) = (dir x)⁻¹ := by
  rw [dir, dir, starRingEnd_self_apply, inv_div]

lemma dir_neg (x : ℂ) : dir (-x) = dir x := by simp [dir]

lemma same_dir {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (e : x * conj y = y * conj x) :
    dir x = dir y :=
  (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr hx)
    ((map_ne_zero (starRingEnd ℂ)).mpr hy)).mpr e

/-- Reflection of the angles in the similar triangles APD and AHX. -/
lemma reflected (d : Altitude A B C D H) (p : Crossing B C D E F H W X P)
    (i : (P - A) * conj (X - A) = (H - A) * conj (D - A))
    (pa : P ≠ A) (xa : X ≠ A) (ha : H ≠ A) (w : W ≠ 0) :
    dir (P - D) * dir W = dir (H - A) * dir (P - A) := by
  have e := aligned d.axis
  have j : (P - D) * conj (X - A) = -((D - A) * conj (X - H)) := by
    simp only [map_sub] at i e ⊢
    linear_combination i - e
  have xh : X ≠ H := by
    intro eq
    rw [eq, sub_self, map_zero, mul_zero, neg_zero] at j
    exact mul_ne_zero (sub_ne_zero.mpr p.definesLine)
      ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr ha)) j
  have np := sub_ne_zero.mpr pa
  have nx := sub_ne_zero.mpr xa
  have hx : dir (X - H) = dir W := by
    have a := aligned p.through
    rw [add_sub_cancel_left] at a
    exact same_dir (sub_ne_zero.mpr xh) w a.symm
  have hp : dir (X - A) = dir (P - A) := by
    apply same_dir nx np
    have ip := congrArg (starRingEnd ℂ) i
    rw [map_mul, map_mul, starRingEnd_self_apply, starRingEnd_self_apply,
      mul_comm, mul_comm _ (D - A)] at ip
    exact ip.trans (e.trans i.symm)
  have hd := same_dir (sub_ne_zero.mpr d.proper) (sub_ne_zero.mpr ha) e
  have t := congrArg dir j
  rw [dir_mul, dir_conj, dir_neg, dir_mul, dir_conj, hx, hp, hd,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (dir_ne np) (dir_ne w)] at t
  exact t

/-- The direction of a chord depends only on the product of its endpoints. -/
lemma chord {u v r : ℂ} (hu : sqLen u = r) (hv : sqLen v = r) :
    (u - v) * r = -(u * v) * conj (u - v) := by
  rw [map_sub]
  unfold sqLen at hu hv
  linear_combination v * hu - u * hv

lemma chord_dir {u v r : ℂ} (hu : sqLen u = r) (hv : sqLen v = r)
    (hr : r ≠ 0) (h : u - v ≠ 0) : dir (u - v) = -(u * v) / r :=
  (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr h) hr).mpr (chord hu hv)

lemma altitude_dir {r : ℂ} (hb : sqLen (B - O) = r) (hc : sqLen (C - O) = r)
    (hr : r ≠ 0) (ha : H ≠ A) (ho : 2 * O = A + B + C - H) :
    dir (H - A) = (B - O) * (C - O) / r := by
  apply (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr ha)) hr).mpr
  rw [show H - A = (B - O) + (C - O) by linear_combination ho, map_add]
  unfold sqLen at hb hc
  linear_combination -(C - O) * hb - (B - O) * hc

/-- The point with centered coordinate abc / (r · dir W) lies on the circle,
where r is the squared circumradius. -/
lemma target_radius {a b c r : ℂ} (ha : sqLen a = r) (hb : sqLen b = r) (hc : sqLen c = r)
    (hr : r ≠ 0) (w : W ≠ 0) : sqLen (a * b * c / (r * dir W)) = r := by
  have real : conj r = r := by rw [← ha, sqLen, map_mul, starRingEnd_self_apply, mul_comm]
  have unit : dir W * conj (dir W) = 1 := by
    unfold dir
    rw [map_div₀, starRingEnd_self_apply, div_mul_div_comm, mul_comm W,
      div_self (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr w) w)]
  unfold sqLen at *
  rw [map_div₀, map_mul, map_mul, map_mul, real, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero hr (dir_ne w))
      (mul_ne_zero hr ((map_ne_zero (starRingEnd ℂ)).mpr (dir_ne w))))]
  calc
    _ = (a * conj a) * (b * conj b) * (c * conj c) := by ring
    _ = _ := by rw [ha, hb, hc]; linear_combination -(r ^ 3) * unit

/-- Apply the direction calculation to one of the three lines. -/
lemma through_target {r : ℂ} (d : Altitude A B C D H) (e : Altitude B C A E H)
    (f : Altitude C A B F H) (p : Crossing B C D E F H W X P) (af : A ≠ F)
    (w : W ≠ 0) (ho : 2 * O = A + B + C - H)
    (ra : sqLen (A - O) = r) (rb : sqLen (B - O) = r) (rc : sqLen (C - O) = r)
    (hr : r ≠ 0) :
    O + (A - O) * (B - O) * (C - O) / (r * dir W) ∈ line[ℝ, P, D] := by
  have i := inversion d e f p
  have ne : (H - A) * conj (D - A) ≠ 0 := by
    rw [← projections d f]
    exact mul_ne_zero (sub_ne_zero.mpr f.base.symm)
      ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr af.symm))
  have ha := sub_ne_zero.mp (left_ne_zero_of_mul ne)
  have np := i.symm ▸ ne
  have pa := sub_ne_zero.mp (left_ne_zero_of_mul np)
  have xa := sub_ne_zero.mp ((map_ne_zero (starRingEnd ℂ)).mp (right_ne_zero_of_mul np))
  have rp := (on_circumcircle d e f p ho xa).trans ra
  let z := (A - O) * (B - O) * (C - O) / (r * dir W)
  have rz : sqLen z = r := target_radius ra rb rc hr w
  have slope : dir (P - D) = -((P - O) * z) / r := by
    have eq := reflected d p i pa xa ha w
    rw [altitude_dir rb rc hr ha ho, ← sub_sub_sub_cancel_right P A O,
      chord_dir rp ra hr (by rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr pa)] at eq
    rw [← eq_div_iff (dir_ne w)] at eq
    rw [eq]
    unfold z
    ring
  -- The chord formula remains valid even when the target is P itself.
  have last := chord rp rz
  rw [AffineSubspace.affineSpan_pair_comm]
  apply on_line p.definesLine
  change (P - D) * conj (O + z - D) = (O + z - D) * conj (P - D)
  have h : (z - (P - O)) = dir (P - D) * conj (z - (P - O)) := by
    rw [slope, ← neg_sub (P - O) z, map_neg, mul_neg, neg_inj, div_mul_eq_mul_div,
      eq_div_iff hr, last]
  rw [show O + z - D = (z - (P - O)) + (P - D) by ring, map_add, mul_add, add_mul]
  congr 1
  conv => rhs; lhs; rw [h]
  rw [dir, mul_right_comm, div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr
    (sub_ne_zero.mpr p.definesLine))]

/-- W is any nonzero direction vector for the given line through H. -/
public theorem solution (d : Altitude A B C D H) (e : Altitude B C A E H)
    (f : Altitude C A B F H) (w : W ≠ 0)
    (x : Crossing B C D E F H W X P) (y : Crossing C A E F D H W Y Q)
    (z : Crossing A B F D E H W Z R) :
    ∃ U, U ∈ line[ℝ, P, D] ∧ U ∈ line[ℝ, Q, E] ∧ U ∈ line[ℝ, R, F] := by
  let o := (A + B + C - H) / 2
  have ho : 2 * o = A + B + C - H := by unfold o; ring
  have ho' : 2 * o = B + C + A - H := by linear_combination ho
  have ho'' : 2 * o = C + A + B - H := by linear_combination ho
  let r := sqLen (A - o)
  have ra : sqLen (A - o) = r := rfl
  have rb : sqLen (B - o) = r := (center f ho'').symm
  have rc : sqLen (C - o) = r := center e ho'
  have hr : r ≠ 0 := by
    by_cases ao : A = o
    · rw [← rb]
      exact sqLen_ne (sub_ne_zero.mpr (ao ▸ f.base.symm))
    · exact sqLen_ne (sub_ne_zero.mpr ao)
  refine ⟨_, through_target d e f x y.ce w ho ra rb rc hr, ?_, ?_⟩
  · rw [show (A - o) * (B - o) * (C - o) = (B - o) * (C - o) * (A - o) by ring]
    exact through_target e f d y z.ce w ho' rb rc ra hr
  · rw [show (A - o) * (B - o) * (C - o) = (C - o) * (A - o) * (B - o) by ring]
    exact through_target f d e z x.ce w ho'' rc ra rb hr

end Bariz.Turkey.MO2025.P5
