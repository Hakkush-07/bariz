module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2026, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3765176p37136500) ·
[Author's solution](https://hakan-karakus.com/problems#2026-turkiye-egmo-tst-p3)

## Restatement

In an acute scalene triangle $ABC$ with orthocenter $H$ and circumcenter $O$,
let $M$ be the midpoint of $BC$. The line $AH$ meets $(ABC)$ again at $P$.
The perpendicular to $HM$ through $A$ meets the parallel to $BC$ through $H$
at $Q$. The ray $HO$ meets $(APQ)$ at $R$. Prove that $AR=2HM$.

## Solution

Let $S$ and $D$ be the feet of the perpendiculars from $A$ to $HM$ and $BC$,
respectively. Let $K$ be the antipode of $A$ on the circumcircle of $ABC$, and let $Z$
be the second intersection of $QH$ with $(APQ)$. We use directed angles modulo
$180^\circ$.

![Triangle ABC and the rectangle HZKP](../../../../static/figures/gtst2026-p3.png)

**Claim 1.** The points $P,M,Z$ are collinear.

*Proof.* Since $P$ is the reflection of $H$ in $BC$, we have $HD=DP$. As $MD\perp HP$,
we have $MH=MP$. Therefore,
$$
\angle ZPH=\angle ZQA=\angle AHS=\angle PHM=\angle MPH,
$$
which proves the claim. $\square$

**Claim 2.** $R$ is the reflection of $H$ over $O$.

*Proof.* Let $R'$ be the reflection of $H$ across $O$. The quadrilateral $AHKR'$ is a
parallelogram because $AO=OK$ and $HO=OR'$. Also, $BHCK$ is a parallelogram since
$BK\parallel CH$ and $CK\parallel BH$. Hence $M$ bisects $HK$. Since $D$ is the
midpoint of $HP$ and $DM\parallel HZ$, Claim 1 implies that $M$ also bisects $PZ$. As
$MH=MP$, the quadrilateral $HZKP$ is a rectangle. In particular, $PZ$ and $HK$ have
the same length. Furthermore, $\overrightarrow{AR'}=\overrightarrow{HK}$ is the
reflection of $\overrightarrow{PZ}$ in a line parallel to $BC$. Thus reflection in the
perpendicular bisector of $AP$ takes $Z$ to $R'$, and $R'$ lies on $(APQ)$. Now $R'$
lies on the ray $HO$, and since $H$ lies between $A$ and $P$, this ray meets the
circle only once. Consequently $R'=R$. $\square$

Finally, $AR=PZ=HK=2HM$, as required. $\square$

## Formalization

Reflect $H$ across $O$ to get $R'$. We show that $R'$ lies on $(APQ)$.
Take $H$ as origin and denote position vectors by lowercase letters. The
altitudes give $a\cdot b=b\cdot c=c\cdot a<0$, with the sign following from
acuteness. Equidistance from $O$ gives $r'=2o=a+b+c=a+2m$.

Reflect $P$ across $M$ to get $Z$. The perpendicular bisector of $AP$
passes through $O$, so $z=2m-p$ is perpendicular to $a$. Thus $H,Q,Z$
are collinear. Since $AQ$ is perpendicular to $HM$,
$$q\cdot z=q\cdot 2m=a\cdot 2m=a\cdot p.$$
This is the power of $H$ with respect to $(APQ)$, so $Z$ lies on that
circle. Reflection in the perpendicular bisector of $AP$ takes $Z$ to
$z+a+p=r'$. The power is negative, so the ray meets the circle only once.
Thus $R=R'$ and $AR=2HM$. The proof needs no separate scalene hypothesis
once the indicated intersections are given.
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.Turkey.GTST2026.P3

public abbrev Point := EuclideanSpace ℝ (Fin 2)
variable {A B C H M O P Q R : Point}

/-- The three positive inner products express acuteness. -/
public structure Figure (A B C H O M P Q R : Point) : Prop where
  acuteA : 0 < ⟪B - A, C - A⟫
  acuteB : 0 < ⟪C - B, A - B⟫
  acuteC : 0 < ⟪A - C, B - C⟫
  altitudeA : ⟪A - H, B - C⟫ = 0
  altitudeB : ⟪B - H, C - A⟫ = 0
  circumcenter : dist A O = dist B O ∧ dist B O = dist C O
  mid : M = midpoint ℝ B C
  second : P ∈ line[ℝ, H, A] ∧ P ≠ A ∧ dist P O = dist A O
  perpendicular : ⟪Q - A, M - H⟫ = 0
  parallel : ∃ t : ℝ, Q - H = t • (B - C)
  ray : ∃ t : ℝ, 0 ≤ t ∧ R - H = t • (O - H)
  circle : ∃ Γ : Sphere Point, A ∈ Γ ∧ P ∈ Γ ∧ Q ∈ Γ ∧ R ∈ Γ

variable {a b c p q r u v w z o : Point} {k : ℝ}

/-- In the plane two vectors perpendicular to the same nonzero vector
are parallel. -/
lemma parallel_of_perp (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : ⟪u, w⟫ = 0) (h : ⟪u, v⟫ = 0) : ∃ t : ℝ, t • v = w :=
  Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hu hv hw h)

/-- With H as origin the pairwise inner products all equal k. The acute
angles say that each squared length exceeds k. -/
lemma acute (ha : 0 < ⟪b - a, c - a⟫)
    (ab : ⟪a, b⟫ = k) (ac : ⟪a, c⟫ = k) (bc : ⟪b, c⟫ = k) : k < ‖a‖ ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b,
    real_inner_self_eq_norm_sq, ab, ac, bc] at ha
  linarith

/-- The foot of the altitude on BC is a positive weighted average of B and C
and lies on the opposite ray to HA. In particular the common product is negative. -/
lemma negative (ha : k < ‖a‖ ^ 2) (hb : k < ‖b‖ ^ 2) (hc : k < ‖c‖ ^ 2)
    (ab : ⟪a, b⟫ = k) (ac : ⟪a, c⟫ = k) (bc : ⟪b, c⟫ = k) : k < 0 := by
  have na : a ≠ 0 := by rintro rfl; simp at ab ha; linarith
  have ne : b - c ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, real_inner_self_eq_norm_sq] at bc
    linarith
  let v := (‖c‖ ^ 2 - k) • b + (‖b‖ ^ 2 - k) • c
  have perp : ⟪b - c, v⟫ = 0 := by
    unfold v
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, real_inner_comm b c, bc, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  obtain ⟨t, ht⟩ := parallel_of_perp ne na perp
    (by rw [real_inner_comm, inner_sub_right, ab, ac, sub_self])
  have first : t * (k - ‖a‖ ^ 2) = (‖b‖ ^ 2 - k) * (‖c‖ ^ 2 - k) := by
    have e := congrArg (fun x => ⟪b - a, x⟫) ht
    dsimp only [v] at e
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, inner_sub_left, real_inner_comm a b,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ab, ac, bc] at e
    linear_combination e
  have neg : t < 0 := by
    by_contra! hn
    exact (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hc)).not_ge
      (first ▸ mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr ha.le))
  have second := congrArg (fun x => ⟪a, x⟫) ht
  dsimp only [v] at second
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, ab, ac] at second
  by_contra! hn
  have lt := mul_neg_of_neg_of_pos neg (hn.trans_lt ha)
  linarith [mul_nonneg (sub_nonneg.mpr hb.le) hn, mul_nonneg (sub_nonneg.mpr hc.le) hn]

lemma chord (e : ‖a - u‖ = ‖b - u‖) : ⟪a - b, a + b - (2 : ℝ) • u⟫ = 0 := by
  have sq := congrArg (· ^ 2) e
  simp only [norm_sub_sq_real] at sq
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_comm a b]
  linarith

/-- The Euler line identity, with H as origin. -/
lemma center (ha : k < ‖a‖ ^ 2) (hb : k < ‖b‖ ^ 2)
    (ab : ⟪a, b⟫ = k) (ac : ⟪a, c⟫ = k) (bc : ⟪b, c⟫ = k)
    (e : ‖a - o‖ = ‖b - o‖) (f : ‖b - o‖ = ‖c - o‖) :
    (2 : ℝ) • o = a + b + c := by
  let v := a + b + c - (2 : ℝ) • o
  have u : ⟪b - c, a⟫ = 0 := by rw [real_inner_comm, inner_sub_right, ab, ac, sub_self]
  have first : ⟪b - c, v⟫ = 0 := by
    rw [show v = a + (b + c - (2 : ℝ) • o) by unfold v; abel,
      inner_add_right, u, chord f, add_zero]
  have second : ⟪a - b, v⟫ = 0 := by
    rw [show v = (a + b - (2 : ℝ) • o) + c by unfold v; abel,
      inner_add_right, chord e, inner_sub_left, ac, bc, sub_self, add_zero]
  have na : a ≠ 0 := by rintro rfl; simp at ab ha; linarith
  have ne : b - c ≠ 0 := by
    intro eq
    rw [← sub_eq_zero.mp eq, real_inner_self_eq_norm_sq] at bc
    linarith
  obtain ⟨t, ht⟩ := parallel_of_perp ne na first u
  rw [← ht, real_inner_smul_right, inner_sub_left, real_inner_comm a b,
    real_inner_self_eq_norm_sq, ab] at second
  have zero := (mul_eq_zero.mp second).resolve_right (sub_pos.mpr ha).ne'
  rw [zero, zero_smul] at ht
  exact (sub_eq_zero.mp ht.symm).symm

/-- The chord AP is perpendicular to the vector from its midpoint to
either circle center. Since P lies on AH, we may use HA in place of AP. -/
lemma axis (e : ‖p - u‖ = ‖a - u‖) (t : ℝ) (ht : p = t • a) (pa : p ≠ a) :
    ⟪a, p + a - (2 : ℝ) • u⟫ = 0 := by
  have ne : t ≠ 1 := by rintro rfl; simp [ht] at pa
  have h := chord e
  rw [show p - a = (t - 1) • a by rw [sub_smul, one_smul, ht], real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

/-- Equation of the circle with center u and power d at the origin. -/
def OnCircle (u : Point) (d : ℝ) (v : Point) := ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + d = 0

lemma circle_eq (e : ‖p - u‖ = ‖a - u‖) (t : ℝ) (ht : p = t • a)
    (pa : p ≠ a) (f : ‖v - u‖ = ‖a - u‖) : OnCircle u ⟪a, p⟫ v := by
  have h := axis e t ht pa
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have g := congrArg (· ^ 2) f
  simp only [norm_sub_sq_real] at g
  unfold OnCircle
  linarith

/-- The signed product HQ · HZ equals the power of H, so Z lies on (APQ). -/
lemma other_intersection (h : OnCircle u k q) (perp : ⟪a, q⟫ = 0)
    (az : ⟪a, z⟫ = 0) (na : a ≠ 0) (prod : ⟪q, z⟫ = k) (neg : k < 0) :
    OnCircle u k z := by
  have nq : q ≠ 0 := by rintro rfl; simp at prod; linarith
  obtain ⟨s, rfl⟩ := parallel_of_perp na nq az perp
  unfold OnCircle at *
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at prod
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  linear_combination s * h + (s - 1) * prod

/-- Translating Z by the sum of the vectors HA and HP keeps it on the circle. -/
lemma reflect_on_circle (e : ‖p - u‖ = ‖a - u‖) (t : ℝ) (ht : p = t • a)
    (pa : p ≠ a) (az : ⟪a, z⟫ = 0) (hz : OnCircle u ⟪a, p⟫ z) :
    OnCircle u ⟪a, p⟫ (a + p + z) := by
  have ha := circle_eq e t ht pa (rfl : ‖a - u‖ = ‖a - u‖)
  have hp := circle_eq e t ht pa e
  have pz : ⟪p, z⟫ = 0 := by rw [ht, real_inner_smul_left, az, mul_zero]
  unfold OnCircle at *
  simp only [norm_add_sq_real, inner_add_left, az, pz]
  linarith

/-- Negative power puts H inside the circle, so the ray meets it only once. -/
lemma ray_unique (neg : k < 0) (first : OnCircle u k v) (second : OnCircle u k r)
    (s : ℝ) (hs : 0 ≤ s) (hr : r = s • v) : r = v := by
  subst r
  unfold OnCircle at *
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at second
  have eq : (s - 1) * (s * ‖v‖ ^ 2 - k) = 0 := by linear_combination second - s * first
  have h := sub_pos.mpr (neg.trans_le (mul_nonneg hs (sq_nonneg ‖v‖)))
  rw [sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right h.ne'), one_smul]

lemma reflection (na : a ≠ 0) (neg : ⟪a, b + c⟫ < 0)
    (ho : (2 : ℝ) • o = a + b + c) (po : ‖p - o‖ = ‖a - o‖)
    (t : ℝ) (ht : p = t • a) (pa : p ≠ a)
    (aq : ⟪a, q⟫ = 0) (perp : ⟪q - a, b + c⟫ = 0)
    (pu : ‖p - u‖ = ‖a - u‖) (qu : ‖q - u‖ = ‖a - u‖)
    (ru : ‖r - u‖ = ‖a - u‖) (s : ℝ) (hs : 0 ≤ s) (hr : r = s • o) :
    r = (2 : ℝ) • o := by
  let z := b + c - p
  have az : ⟪a, z⟫ = 0 := by
    have ax := axis po t ht pa
    rw [ho, show p + a - (a + b + c) = -z by unfold z; abel, inner_neg_right] at ax
    exact neg_eq_zero.mp ax
  have pow : ⟪a, b + c⟫ = ⟪a, p⟫ := sub_eq_zero.mp (by rw [← inner_sub_right]; exact az)
  rw [pow] at neg
  have qz : ⟪q, z⟫ = ⟪a, p⟫ := by
    have qp : ⟪q, p⟫ = 0 := by
      rw [ht, real_inner_smul_right, real_inner_comm, aq, mul_zero]
    rw [inner_sub_left, pow, sub_eq_zero] at perp
    unfold z
    rw [inner_sub_right, qp, sub_zero, perp]
  have hz := other_intersection (circle_eq pu t ht pa qu) aq az na qz neg
  have reflected := reflect_on_circle pu t ht pa az hz
  rw [show a + p + z = (2 : ℝ) • o by rw [ho]; unfold z; abel] at reflected
  exact ray_unique neg reflected (circle_eq pu t ht pa ru) (s / 2)
    (by positivity) (by rw [hr]; module)

public theorem solution (h : Figure A B C H O M P Q R) : dist A R = 2 * dist H M := by
  -- Use H as the origin.
  let a := A - H
  let b := B - H
  let c := C - H
  let k := ⟪a, b⟫
  have ab : ⟪a, b⟫ = k := rfl
  have ac : ⟪a, c⟫ = k := by
    rw [← ab, eq_comm, ← sub_eq_zero, ← inner_sub_right]
    unfold a b c
    rw [sub_sub_sub_cancel_right, h.altitudeA]
  have bc : ⟪b, c⟫ = k := by
    rw [← ab, real_inner_comm b a, ← sub_eq_zero, ← inner_sub_right]
    unfold a b c
    rw [sub_sub_sub_cancel_right, h.altitudeB]
  have ha := acute (by simpa only [a, b, c, sub_sub_sub_cancel_right] using h.acuteA) ab ac bc
  have ba := (real_inner_comm a b).trans ab
  have ca := (real_inner_comm a c).trans ac
  have cb := (real_inner_comm b c).trans bc
  have hb := acute (by simpa only [a, b, c, sub_sub_sub_cancel_right] using h.acuteB) bc ba ca
  have hc := acute (by simpa only [a, b, c, sub_sub_sub_cancel_right] using h.acuteC) ca cb ab
  have nk := negative ha hb hc ab ac bc
  have na : a ≠ 0 := by intro e; rw [e, inner_zero_left] at ab; linarith
  have ho : (2 : ℝ) • (O - H) = a + b + c := by
    apply center ha hb ab ac bc
    · simpa only [a, b, sub_sub_sub_cancel_right, dist_eq_norm] using h.circumcenter.1
    · simpa only [b, c, sub_sub_sub_cancel_right, dist_eq_norm] using h.circumcenter.2
  have mid : (2 : ℝ) • (M - H) = b + c := by
    rw [h.mid, midpoint_eq_smul_add, invOf_eq_inv]
    unfold b c
    module
  have perp : ⟪Q - H - a, b + c⟫ = 0 := by
    unfold a
    rw [← mid, sub_sub_sub_cancel_right, real_inner_smul_right, h.perpendicular, mul_zero]
  obtain ⟨d, hd⟩ := h.parallel
  have aq : ⟪a, Q - H⟫ = 0 := by
    unfold a
    rw [hd, real_inner_smul_right, h.altitudeA, mul_zero]
  obtain ⟨hp, pa, po⟩ := h.second
  rw [← vsub_vadd P H, vadd_left_mem_affineSpan_pair] at hp
  obtain ⟨t, ht⟩ := hp
  obtain ⟨s, hs, hr⟩ := h.ray
  obtain ⟨Γ, haΓ, hpΓ, hqΓ, hrΓ⟩ := h.circle
  have same (X : Point) (hx : X ∈ Γ) : ‖X - H - (Γ.center - H)‖ = ‖a - (Γ.center - H)‖ := by
    unfold a
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
      mem_sphere.mp hx, mem_sphere.mp haΓ]
  have neg : ⟪a, b + c⟫ < 0 := by rw [inner_add_right, ab, ac]; linarith
  have eq := reflection na neg ho (p := P - H)
    (by simpa only [a, sub_sub_sub_cancel_right, dist_eq_norm] using po)
    t ht.symm (by unfold a; exact mt sub_left_inj.mp pa) aq perp
    (same P hpΓ) (same Q hqΓ) (same R hrΓ) s hs hr
  have diff : A - R = (2 : ℝ) • (H - M) := by
    rw [← sub_sub_sub_cancel_right A R H, eq, ho, ← neg_sub M H, smul_neg, mid]
    unfold a
    abel
  rw [dist_eq_norm, diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), dist_eq_norm]

end Bariz.Turkey.GTST2026.P3
