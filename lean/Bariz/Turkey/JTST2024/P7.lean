module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Euclidean.Projection

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Turkey JBMO Team Selection Test 2024, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3319007p30687835)

## Restatement

Let $ABCD$ be a cyclic quadrilateral and $K,L,M,N$ the midpoints of
$AB,BC,CD,DA$, respectively. Reflect $M$ across $AD$ and $BC$ to obtain
$P$ and $Q$, respectively. Let $R$ be the circumcenter of $KPQ$.
Prove that $RN=RL$.

## Solution

**Note.** We use the correction in the AoPS discussion. The quadrilateral
is inscribed in a circle. The assertion can fail for a quadrilateral
circumscribed about a circle.

Take complex coordinates with the circumcenter of $ABCD$ as origin.
Write $u=p-k$, $v=q-k$, $r'=r-k$. We first show
$$
cu=dv=c(n-k)+d(l-k).
$$
Indeed, reflecting in the line through $a,d$ gives
$(p-d)\overline{(a-d)}=(a-d)\overline{(m-d)}$.
Since $|a|=|c|=|d|$, we have
$c\overline{(c-d)}=(d-c)\bar d$ and $a\overline{(a-d)}=(d-a)\bar d$.
Substitution of $2m=c+d$ yields $2c(p-d)=(c-d)a$.
This gives $c(p-n)=d(l-k)$. Similarly $d(q-l)=c(n-k)$, proving the claim.

In particular $|u|=|v|$. Put $t=|u|^2=|v|^2$.
As $|r'|=|r'-u|=|r'-v|$, expansion gives
$$
r'\bar u+u\overline{r'}=t,\qquad r'\bar v+v\overline{r'}=t.
$$
Multiplying by $u,v$ respectively and subtracting, we obtain
$(u-v)((u+v)\overline{r'}-t)=0$. Since $u\ne v$,
$(u+v)\overline{r'}=t$. Substituting back gives $r'(u+v)=uv$.

Now $cu=dv$ implies $(c+d)r'=cu=c(n-k)+d(l-k)$, or
$c(r-n)=-d(r-l)$. Taking absolute values proves $RN=RL$. $\square$
-/

open EuclideanGeometry
open scoped ComplexConjugate RealInnerProductSpace Affine

namespace Bariz.Turkey.JTST2024.P7

variable {A B C D K L M N O P Q R : ℂ}

lemma same_norm {x y : ℂ} (h : ‖x‖ = ‖y‖) : x * conj x = y * conj y := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, h]

/-- Reflection in the line AD, with D taken as origin. -/
lemma reflected (hp : P = reflection (line[ℝ, D, A]) M) :
    (P - D) * conj (A - D) = (A - D) * conj (M - D) := by
  let s := line[ℝ, D, A]
  let H : ℂ := orthogonalProjection s M
  have parallel : (H - D) * conj (A - D) = (A - D) * conj (H - D) := by
    obtain ⟨t, eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (show H ∈ line[ℝ, D, A] from orthogonalProjection_mem _)
    rw [← eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  have perp : ⟪A - D, M - H⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ D A)
        (left_mem_affineSpan_pair ℝ D A))
      (vsub_orthogonalProjection_mem_direction_orthogonal s M)
  change ((M - H) * conj (A - D)).re = 0 at perp
  have normal := Complex.add_conj ((M - H) * conj (A - D))
  rw [map_mul, starRingEnd_self_apply, perp, mul_zero, Complex.ofReal_zero] at normal
  rw [hp, reflection_apply', vsub_eq_sub, vadd_eq_add]
  change (H - M + H - D) * conj (A - D) = _
  simp only [map_sub] at normal parallel ⊢
  linear_combination parallel - normal

lemma chord (h : dist A O = dist D O) :
    (A - O) * conj (A - D) = (D - A) * conj (D - O) := by
  rw [dist_eq_norm, dist_eq_norm] at h
  have eq := same_norm h
  simp only [map_sub] at eq ⊢
  linear_combination eq

lemma twice_mid {U V W : ℂ} (h : W = midpoint ℝ U V) : 2 * W = U + V := by
  rw [h, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
  norm_num
  ring

/-- This identity is invariant under translation of the origin. -/
lemma side (ha : dist A O = dist D O) (hc : dist C O = dist D O) (ad : A ≠ D)
    (hk : K = midpoint ℝ A B) (hl : L = midpoint ℝ B C)
    (hm : M = midpoint ℝ C D) (hn : N = midpoint ℝ D A)
    (hp : P = reflection (line[ℝ, D, A]) M) :
    (C - O) * (P - N) = (D - O) * (L - K) := by
  have double : 2 * (M - D) = C - D := by linear_combination twice_mid hm
  have reflected_twice : 2 * (P - D) * conj (A - D) = (A - D) * conj (C - D) := by
    have e := congrArg (starRingEnd ℂ) double
    rw [map_mul, map_ofNat] at e
    linear_combination 2 * reflected hp + (A - D) * e
  have key : (C - O) * (2 * (P - D)) = (C - D) * (A - O) := by
    have nz : conj (A - D) ≠ 0 := by
      intro e
      have e' := congrArg (starRingEnd ℂ) e
      rw [starRingEnd_self_apply, map_zero] at e'
      exact ad (sub_eq_zero.mp e')
    apply mul_right_cancel₀ nz
    rw [mul_assoc, reflected_twice, mul_left_comm, chord hc, mul_assoc (C - D), chord ha]
    ring
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  linear_combination key - (C - O) * twice_mid hn -
    (D - O) * twice_mid hl + (D - O) * twice_mid hk

/-- For an isosceles triangle with apex at zero the circumcenter r
satisfies r(u+v)=uv. This form needs no division. -/
lemma isosceles {r u v : ℂ} (hu : u ≠ 0) (ne : u ≠ v) (iso : ‖u‖ = ‖v‖)
    (hu' : ‖r - u‖ = ‖r‖) (hv' : ‖r - v‖ = ‖r‖) : r * (u + v) = u * v := by
  have eu := same_norm hu'
  have ev := same_norm hv'
  rw [map_sub] at eu ev
  have middle : (u + v) * conj r = u * conj u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination -u * eu + v * ev + (v - r) * same_norm iso
  apply mul_right_cancel₀ (mul_ne_zero hu (show conj u ≠ 0 by simp [hu]))
  linear_combination -u * (u + v) * eu - u ^ 2 * middle

/-- With c and d the vectors to C and D from the circumcenter of ABCD,
the reflection identities reduce the last step to one complex equation. -/
lemma finish {c d u v r l n : ℂ} (hc : c ≠ 0) (eq : ‖c‖ = ‖d‖)
    (hu : u ≠ 0) (ne : u ≠ v) (hu' : ‖r - u‖ = ‖r‖) (hv' : ‖r - v‖ = ‖r‖)
    (p : c * (u - n) = d * l) (q : d * (v - l) = c * n) : ‖r - n‖ = ‖r - l‖ := by
  have rel : c * u = d * v := by linear_combination p - q
  have iso := congrArg norm rel
  rw [norm_mul, norm_mul, ← eq] at iso
  have center := isosceles hu ne (mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) iso) hu' hv'
  have key : c * (r - n) = -(d * (r - l)) := by
    apply mul_right_cancel₀ hu
    linear_combination d * center + (r - u) * rel + u * p
  have lengths := congrArg norm key
  rw [norm_mul, norm_neg, norm_mul, ← eq] at lengths
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) lengths

public theorem solution (ha : dist A O = dist D O) (hb : dist B O = dist C O)
    (hc : dist C O = dist D O) (ad : A ≠ D) (bc : B ≠ C)
    (hk : K = midpoint ℝ A B) (hl : L = midpoint ℝ B C)
    (hm : M = midpoint ℝ C D) (hn : N = midpoint ℝ D A)
    (hp : P = reflection (line[ℝ, D, A]) M) (hq : Q = reflection (line[ℝ, C, B]) M)
    (pk : P ≠ K) (pq : P ≠ Q) (rp : dist R P = dist R K) (rq : dist R Q = dist R K) :
    dist R N = dist R L := by
  have p := side ha hc ad hk hl hm hn hp
  have q := side hb hc.symm bc (show K = midpoint ℝ B A by rw [midpoint_comm, hk])
    (show N = midpoint ℝ A D by rw [midpoint_comm, hn])
    (show M = midpoint ℝ D C by rw [midpoint_comm, hm])
    (show L = midpoint ℝ C B by rw [midpoint_comm, hl]) hq
  have co : C ≠ O := by
    rintro rfl
    rw [dist_self] at hb
    exact bc (dist_eq_zero.mp hb)
  rw [dist_eq_norm, dist_eq_norm] at hc rp rq ⊢
  have e := finish (r := R - K) (u := P - K) (v := Q - K) (n := N - K) (l := L - K)
    (sub_ne_zero.mpr co) hc (sub_ne_zero.mpr pk) (by simpa using pq)
    (by simpa using rp) (by simpa using rq) (by simpa using p) (by simpa using q)
  simpa using e

end Bariz.Turkey.JTST2024.P7
