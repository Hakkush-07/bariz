module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2026, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3765168p37136465)

## Restatement

In a triangle $ABC$ with $AB\ne AC$, choose $D$ on the extension of $CA$
beyond $A$ so that $AD=AB$. The perpendicular to $BD$ through $C$ meets
$AB$ at $E$ and $BD$ at $K$. Let $M,N$ be the midpoints of $CD,BE$,
respectively. Let $P,Q$ be the midpoints of the arcs $BC$ of $(ABC)$
containing and excluding $A$, respectively. If $PM$ meets $QN$ at $L$,
prove that $L$ lies on the line through $K$ perpendicular to $MN$.

## Solution

Take $A$ as origin and denote position vectors by lower-case letters. Write $c=-td$
with $t>0$. Then $b-d$ and $b+d$ are perpendicular since $AB=AD$.
Thus $e=tb$, and intersecting $BD$ with $CE$ gives $k=m+n$, where $m=(1-t)d/2$ and $n=(1+t)b/2$.

The arc midpoints are antipodes. The internal and external angle bisectors
at $A$ are parallel to $b-d$ and $b+d$, so $q$ is perpendicular to $b+d$
and $p$ to $b-d$. Indeed, $Q$ lies on the arc $BC$ not containing $A$, so $AQ$ bisects
$\angle BAC$ internally.

The circle with diameter $PQ$ gives
$$(p+q)\cdot b=|b|^2,\qquad (p+q)\cdot d=-t|b|^2.$$
Since $p\cdot b=p\cdot d$ and $q\cdot b=-q\cdot d$, we get
$p\cdot d=\tfrac{1-t}{2}|d|^2,\qquad q\cdot b=\tfrac{1+t}{2}|b|^2.$
Hence $M,N$ are the feet from $P,Q$ onto
$AC,AB$, respectively. Since $L$ lies on both perpendiculars,
$$l\cdot(m-n)=|m|^2-|n|^2=(m+n)\cdot(m-n)=k\cdot(m-n).$$
Thus $(l-k)\cdot(m-n)=0$, as desired. $\square$
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.Turkey.GTST2026.P5

public abbrev Point := EuclideanSpace ℝ (Fin 2)
variable {A B C D E K L M N P Q X : Point}

/-- The two arc midpoints have equal chords to B and C. Of these two, Q
is the one in the interior of angle BAC. -/
public structure Figure (A B C D E M N P Q K L : Point) : Prop where
  triangle : B ∉ line[ℝ, A, D]
  opposite : ∃ t : ℝ, 0 < t ∧ C - A = (-t) • (D - A)
  equal : dist D A = dist B A
  onAB : E ∈ line[ℝ, A, B]
  right : ⟪E - C, B - D⟫ = 0
  midM : M = midpoint ℝ C D
  midN : N = midpoint ℝ B E
  circle : ∃ Γ : Sphere Point, A ∈ Γ ∧ B ∈ Γ ∧ C ∈ Γ ∧ P ∈ Γ ∧ Q ∈ Γ
  arcP : dist B P = dist C P
  arcQ : dist B Q = dist C Q
  distinct : P ≠ Q
  interior : ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Q - A = r • (B - A) + s • (C - A)
  meetK : K ∈ line[ℝ, D, B] ∧ K ∈ line[ℝ, C, E]
  meetL : L ∈ line[ℝ, M, P] ∧ L ∈ line[ℝ, N, Q]

variable {b c d e k l m n o p q u v w : Point} {t : ℝ}

lemma along (h : X ∈ line[ℝ, A, B]) : ∃ r : ℝ, X - A = r • (B - A) := by
  rw [← vsub_vadd X A, vadd_left_mem_affineSpan_pair] at h
  exact h.imp fun _ eq => eq.symm

/-- A vector perpendicular to two orthogonal directions in the plane vanishes. -/
lemma zero_of_perp (hu : u ≠ 0) (hv : v ≠ 0) (uv : ⟪u, v⟫ = 0)
    (uw : ⟪u, w⟫ = 0) (vw : ⟪v, w⟫ = 0) : w = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hu hv uw uv)
  rw [real_inner_smul_right, mul_eq_zero, inner_self_eq_zero] at vw
  rw [vw.resolve_right hv, zero_smul]

/-- Both arc midpoints and the center lie on the perpendicular bisector
of BC. Thus the arc midpoints are antipodes. -/
lemma diameter (bc : b ≠ c) (pq : p ≠ q)
    (hp : ‖b - p‖ = ‖c - p‖) (hq : ‖b - q‖ = ‖c - q‖)
    (ho : ‖b - o‖ = ‖c - o‖) (same : ‖p - o‖ = ‖q - o‖) :
    p + q = (2 : ℝ) • o := by
  have bis (x : Point) (h : ‖b - x‖ = ‖c - x‖) :
      2 * ⟪b - c, x⟫ = ‖b‖ ^ 2 - ‖c‖ ^ 2 := by
    have sq := congrArg (· ^ 2) h
    rw [norm_sub_sq_real, norm_sub_sq_real] at sq
    rw [inner_sub_left]
    linarith
  apply sub_eq_zero.mp
  apply zero_of_perp (sub_ne_zero.mpr bc) (sub_ne_zero.mpr pq)
  · rw [inner_sub_right]
    linarith [bis p hp, bis q hq]
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right]
    linarith [bis p hp, bis q hq, bis o ho]
  · have sq := congrArg (· ^ 2) same
    rw [norm_sub_sq_real, norm_sub_sq_real] at sq
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm p q]
    linarith

/-- Express perpendicularity in the orthogonal basis u, v. -/
lemma projections (hu : u ≠ 0) (hv : v ≠ 0) (uv : ⟪u, v⟫ = 0) (pq : ⟪p, q⟫ = 0) :
    ⟪p, u⟫ * ⟪q, u⟫ * ‖v‖ ^ 2 + ⟪p, v⟫ * ⟪q, v⟫ * ‖u‖ ^ 2 = 0 := by
  have eq : (‖v‖ ^ 2 * ⟪p, u⟫) • u + (‖u‖ ^ 2 * ⟪p, v⟫) • v -
      (‖u‖ ^ 2 * ‖v‖ ^ 2) • p = 0 := by
    apply zero_of_perp hu hv uv <;>
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm p u, real_inner_comm p v,
        real_inner_comm u v, uv] <;> ring
  have h := congrArg (fun x => ⟪q, x⟫) eq
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_comm p q, pq, inner_zero_right] at h
  linear_combination h

/-- The equal chords at Q and the diameter identities force the internal
and external bisectors. The positive projection of Q selects the internal one. -/
lemma bisectors (ht : 0 < t) (hu : u ≠ 0) (hv : v ≠ 0) (uv : ⟪u, v⟫ = 0)
    (pq : ⟪p, q⟫ = 0) (inside : 0 < ⟪q, u⟫)
    (h₁ : (1 + t) * ⟪p, v⟫ = (1 - t) * ⟪q, u⟫)
    (h₂ : (1 + t) * ⟪q, v⟫ = (1 - t) * ⟪p, u⟫) :
    ⟪p, u⟫ = 0 ∧ ⟪q, v⟫ = 0 := by
  have eq : ⟪p, u⟫ * ⟪q, u⟫ * ((1 + t) ^ 2 * ‖v‖ ^ 2 + (1 - t) ^ 2 * ‖u‖ ^ 2) = 0 := by
    linear_combination (1 + t) ^ 2 * projections hu hv uv pq -
      (1 + t) * ⟪q, v⟫ * ‖u‖ ^ 2 * h₁ - (1 - t) * ⟪q, u⟫ * ‖u‖ ^ 2 * h₂
  have pos : 0 < (1 + t) ^ 2 * ‖v‖ ^ 2 + (1 - t) ^ 2 * ‖u‖ ^ 2 := by
    have := norm_pos_iff.mpr hv
    positivity
  have pu := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right pos.ne')).resolve_right inside.ne'
  rw [pu, mul_zero] at h₂
  exact ⟨pu, (mul_eq_zero.mp h₂).resolve_left (by positivity)⟩

/-- With A as origin and C = -tD, the feet from P and Q onto AC and AB
have signed coordinates (1-t)/2 and (1+t)/2. -/
lemma feet (ht : 0 < t) (hu : b - d ≠ 0) (hv : b + d ≠ 0) (same : ‖d‖ = ‖b‖)
    (inside : 0 < ⟪q, b - d⟫) (pq : ⟪p, q⟫ = 0)
    (hb : ⟪p + q, b⟫ = ‖b‖ ^ 2) (hd : ⟪p + q, d⟫ = -t * ‖b‖ ^ 2)
    (eq : ‖b - q‖ = ‖(-t) • d - q‖) :
    ⟪p, d⟫ = (1 - t) / 2 * ‖d‖ ^ 2 ∧ ⟪q, b⟫ = (1 + t) / 2 * ‖b‖ ^ 2 := by
  have orth : ⟪b - d, b + d⟫ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm b d,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, same]
    ring
  have mid := congrArg (· ^ 2) eq
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    neg_sq, real_inner_smul_left, real_inner_comm q b, real_inner_comm q d, same] at mid
  rw [inner_add_left] at hb hd
  have first : (1 + t) * ⟪p, b + d⟫ = (1 - t) * ⟪q, b - d⟫ := by
    rw [inner_add_right, inner_sub_right]
    linear_combination (1 + t) * hb + (1 + t) * hd + mid
  have second : (1 + t) * ⟪q, b + d⟫ = (1 - t) * ⟪p, b - d⟫ := by
    rw [inner_add_right, inner_sub_right]
    linear_combination -(1 - t) * hb + (1 - t) * hd - mid
  obtain ⟨pu, qv⟩ := bisectors ht hu hv orth pq inside first second
  rw [inner_sub_right] at pu
  rw [inner_add_right] at qv
  rw [same]
  constructor <;> linarith

/-- Equal lengths AB and AD give equal, opposite projections onto BD. -/
lemma projections_on_BD (hu : b - d ≠ 0) (same : ‖d‖ = ‖b‖) :
    0 < ⟪b, b - d⟫ ∧ ⟪d, b - d⟫ = -⟪b, b - d⟫ := by
  have h : ⟪d, b - d⟫ = -⟪b, b - d⟫ := by
    rw [inner_sub_right, inner_sub_right, real_inner_comm b d, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, same]
    ring
  have pos := real_inner_self_pos.mpr hu
  rw [inner_sub_left, h] at pos
  exact ⟨by linarith, h⟩

lemma point_E (hu : b - d ≠ 0) (same : ‖d‖ = ‖b‖) (hc : c = (-t) • d)
    (lineAB : ∃ s : ℝ, e = s • b) (right : ⟪e - c, b - d⟫ = 0) : e = t • b := by
  obtain ⟨s, rfl⟩ := lineAB
  obtain ⟨pos, proj⟩ := projections_on_BD hu same
  rw [hc, inner_sub_left, real_inner_smul_left, real_inner_smul_left, proj,
    neg_mul_neg, ← sub_mul] at right
  rw [sub_eq_zero.mp ((mul_eq_zero.mp right).resolve_right pos.ne')]

/-- The intersection K is the fourth vertex of the parallelogram AMKN. -/
lemma parallelogram (same : ‖d‖ = ‖b‖) (hc : c = (-t) • d) (he : e = t • b)
    (hm : m = ((1 - t) / 2) • d) (hn : n = ((1 + t) / 2) • b)
    (bd : ∃ r : ℝ, k - d = r • (b - d)) (ce : ∃ s : ℝ, k - c = s • (e - c)) :
    k = m + n := by
  obtain ⟨r, hr⟩ := bd
  obtain ⟨s, hs⟩ := ce
  have first : k - (m + n) = (r - (1 + t) / 2) • (b - d) := by
    rw [hm, hn, show k = r • (b - d) + d from sub_eq_iff_eq_add.mp hr]
    module
  have second : k - (m + n) = (s * t - (1 + t) / 2) • (b + d) := by
    rw [hm, hn, show k = s • (e - c) + c from sub_eq_iff_eq_add.mp hs, he, hc]
    module
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nth_rw 1 [first]
  rw [second, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
    inner_add_right, real_inner_comm b d, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, same]
  ring

lemma through_foot (h : X ∈ line[ℝ, M, P]) (hm : M - A = t • d)
    (hp : ⟪P - A, d⟫ = t * ‖d‖ ^ 2) :
    ⟪X - A, M - A⟫ = ‖M - A‖ ^ 2 := by
  obtain ⟨r, hr⟩ := along h
  have eq : X - A = r • (P - A - (M - A)) + (M - A) := by
    rw [sub_sub_sub_cancel_right, ← hr, sub_add_sub_cancel]
  rw [← real_inner_self_eq_norm_sq, eq, inner_add_left, real_inner_smul_left, hm,
    real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hp, sub_self, mul_zero, mul_zero, zero_add]

lemma arc_projections (h : Figure A B C D E M N P Q K L)
    (ht : 0 < t) (hc : C - A = (-t) • (D - A))
    (hu : B - A - (D - A) ≠ 0) (hv : B - A + (D - A) ≠ 0) :
    ⟪P - A, D - A⟫ = (1 - t) / 2 * ‖D - A‖ ^ 2 ∧
    ⟪Q - A, B - A⟫ = (1 + t) / 2 * ‖B - A‖ ^ 2 := by
  obtain ⟨Γ, aΓ, bΓ, cΓ, pΓ, qΓ⟩ := h.circle
  let o := Γ.center - A
  have radius (X : Point) (hx : X ∈ Γ) : ‖X - A - o‖ = ‖o‖ := by
    unfold o
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, dist_comm Γ.center,
      mem_sphere.mp hx, mem_sphere.mp aΓ]
  have bc : B - A ≠ C - A := by
    rw [hc]
    intro eq
    apply h.triangle
    rw [← vsub_vadd B A, vadd_left_mem_affineSpan_pair]
    exact ⟨-t, eq.symm⟩
  have diam : P - A + (Q - A) = (2 : ℝ) • o := by
    apply diameter bc (mt sub_left_inj.mp h.distinct)
    · simpa only [sub_sub_sub_cancel_right, dist_eq_norm] using h.arcP
    · simpa only [sub_sub_sub_cancel_right, dist_eq_norm] using h.arcQ
    · rw [radius B bΓ, radius C cΓ]
    · rw [radius P pΓ, radius Q qΓ]
  have chord (X : Point) (hx : X ∈ Γ) :
      ⟪P - A + (Q - A), X - A⟫ = ‖X - A‖ ^ 2 := by
    have eq := congrArg (· ^ 2) (radius X hx)
    rw [norm_sub_sq_real] at eq
    rw [diam, real_inner_smul_left, real_inner_comm]
    linarith
  have same : ‖D - A‖ = ‖B - A‖ := by simpa only [dist_eq_norm] using h.equal
  apply feet ht hu hv same
  · obtain ⟨r, s, hr, hs, hq⟩ := h.interior
    obtain ⟨pos, proj⟩ := projections_on_BD hu same
    rw [hq, hc, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, proj, neg_mul_neg]
    positivity
  · have eq := chord Q qΓ
    rw [inner_add_left, real_inner_self_eq_norm_sq] at eq
    exact add_right_cancel (eq.trans (zero_add _).symm)
  · exact chord B bΓ
  · have eq := chord C cΓ
    rw [hc, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, same] at eq
    apply mul_left_cancel₀ (neg_ne_zero.mpr ht.ne')
    rw [eq]
    ring
  · rw [← hc, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact h.arcQ

public theorem solution (h : Figure A B C D E M N P Q K L) : ⟪K - L, M - N⟫ = 0 := by
  obtain ⟨t, ht, hc⟩ := h.opposite
  have off : ∀ r : ℝ, B - A ≠ r • (D - A) := by
    intro r eq
    apply h.triangle
    rw [← vsub_vadd B A, vadd_left_mem_affineSpan_pair]
    exact ⟨r, eq.symm⟩
  have hu : B - A - (D - A) ≠ 0 := sub_ne_zero.mpr (by simpa using off 1)
  have hv : B - A + (D - A) ≠ 0 := by
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.mpr (by simpa using off (-1))
  have same : ‖D - A‖ = ‖B - A‖ := by simpa only [dist_eq_norm] using h.equal
  have he : E - A = t • (B - A) := point_E hu same hc (along h.onAB)
    (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, h.right])
  have hm : M - A = ((1 - t) / 2) • (D - A) := by
    rw [h.midM, midpoint_eq_smul_add, invOf_eq_inv, sub_eq_iff_eq_add.mp hc]
    module
  have hn : N - A = ((1 + t) / 2) • (B - A) := by
    rw [h.midN, midpoint_eq_smul_add, invOf_eq_inv, sub_eq_iff_eq_add.mp he]
    module
  have hk : K - A = M - A + (N - A) := by
    apply parallelogram same hc he hm hn
    · simp only [sub_sub_sub_cancel_right]
      exact along h.meetK.1
    · simp only [sub_sub_sub_cancel_right]
      exact along h.meetK.2
  obtain ⟨hp, hq⟩ := arc_projections h ht hc hu hv
  have lm := through_foot h.meetL.1 hm hp
  have ln := through_foot h.meetL.2 hn hq
  rw [← sub_sub_sub_cancel_right K L A, ← sub_sub_sub_cancel_right M N A, hk]
  rw [inner_sub_left, inner_add_left, inner_sub_right, inner_sub_right (N - A),
    inner_sub_right (L - A), real_inner_comm (M - A) (N - A), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, lm, ln]
  ring

end Bariz.Turkey.GTST2026.P5
