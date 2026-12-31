module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2018, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615869p10101512)

## Restatement

A line $d$ focuses a triangle $T$ if there is a point whose perpendicular
feet on the three sidelines of $T$ all lie on $d$. Two triangles are
equivalent if the same lines focus them. Prove that every triangle is
equivalent to exactly one equilateral triangle.

## Solution

Work in the complex plane. Let the circumcenter and radius of $T$ be
$o$ and $r$. Write its vertices as $o+ra,o+rb,o+rc$, where
$|a|=|b|=|c|=1$, and put
$$
s=a+b+c,\qquad k=abc.
$$
Any line has an equation $2(z+u\bar z)=m$ with $|u|=1$. Fix $u$.

In coordinates on the unit circle, reflection across $bc$ takes $p$
to $b+c-bc\bar p$. Thus the foot from $o+rp$ to the corresponding side
is $z_a=o+\frac r2(p+b+c-bc\bar p)$. Put
$$
X=1+u\bar k p,\qquad Y=u+k\bar p.
$$
Since $bc=k\bar a$, we have
$$
2(z_a+u\bar z_a)=2(o+u\bar o)+r(p+s+u(\bar p+\bar s))-r(aX+\bar aY).
$$
The analogous expressions for $z_b,z_c$ differ only in the last term.
For all three feet to be on the same line of the prescribed direction,
we must have $aX+\bar aY=bX+\bar bY=cX+\bar cY$. Subtracting in pairs
gives $abX=Y=acX$, so $X=Y=0$. Equivalently, $p=-k\bar u$.

Therefore for each $u$ exactly one line of that direction focuses $T$.
Its equation is
$$
2(z+u\bar z)=C+u\bar C-\bar uW-u^2\bar W,\qquad C=2o+rs,\quad W=rk.
$$
Two triangles have the same focusing lines precisely when their $C,W$
agree. Indeed, adding the right sides for $u=1,-1,i,-i$ gives $4C$.
With $C$ known, subtracting the values for $u=1,-1$ determines $W$.

For an equilateral triangle $s=0$, since its centroid is its circumcenter.
Thus its circumcenter must be $C/2$ and its radius $|W|=r$. Further,
$ab+bc+ca=k\bar s=0$, so the normalized vertices are the three roots of
$z^3=k$. These roots are distinct, on the unit circle and equally spaced.
Conversely, using these three roots, radius $r$ and center $C/2$ gives an
equilateral triangle with precisely the required $C,W$. $\square$
-/

namespace Bariz.Turkey.TST2018.P9

open scoped ComplexConjugate

@[expose] public def OnUnit (a : ℂ) : Prop := a * conj a = 1

private lemma OnUnit.ne {a : ℂ} (h : OnUnit a) : a ≠ 0 :=
  left_ne_zero_of_mul (show a * conj a ≠ 0 from h.symm ▸ one_ne_zero)

private lemma OnUnit.mul {a b : ℂ} (ha : OnUnit a) (hb : OnUnit b) : OnUnit (a * b) := by
  unfold OnUnit at *
  rw [map_mul, mul_mul_mul_comm, ha, hb, one_mul]

/-- Vertices o+ra, o+rb, o+rc on a circle of radius r with center o. -/
public structure Triangle where
  o : ℂ
  r : ℝ
  a : ℂ
  b : ℂ
  c : ℂ
  hr : 0 < r
  ha : OnUnit a
  hb : OnUnit b
  hc : OnUnit c
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c

/-- The triangle as an unordered set of points in the original plane. -/
@[expose] public def Triangle.vertices (t : Triangle) : Set ℂ :=
  {z | ∃ x, (x = t.a ∨ x = t.b ∨ x = t.c) ∧ z = t.o + t.r * x}

/-- Squared length in circumradius units. -/
@[expose] public noncomputable def side (x y : ℂ) : ℂ := (x - y) * (conj x - conj y)

@[expose] public def Equilateral (t : Triangle) : Prop :=
  side t.a t.b = side t.b t.c ∧ side t.b t.c = side t.c t.a

/-- In normalized coordinates, f lies on bc and p−f is perpendicular to bc.
The cross product and the dot product are both expressed using conjugation. -/
@[expose] public def IsFoot (p b c f : ℂ) : Prop :=
  (f - b) * conj (c - b) = (c - b) * conj (f - b) ∧
  (p - f) * conj (c - b) + (c - b) * conj (p - f) = 0

@[expose] public noncomputable def proj (u z : ℂ) : ℂ := 2 * (z + u * conj z)

/-- A line is the level set proj u z = m for a unit u.
An empty level set cannot focus a triangle. -/
@[expose] public def Focus (t : Triangle) (u m : ℂ) : Prop :=
  ∃ p x y z, IsFoot p t.b t.c x ∧ IsFoot p t.c t.a y ∧ IsFoot p t.a t.b z ∧
    proj u (t.o + t.r * x) = m ∧ proj u (t.o + t.r * y) = m ∧ proj u (t.o + t.r * z) = m

@[expose] public def Equivalent (t s : Triangle) : Prop :=
  ∀ u, OnUnit u → ∀ m, Focus t u m ↔ Focus s u m

private noncomputable def foot (t : Triangle) (p b c : ℂ) : ℂ :=
  t.o + t.r * ((p + b + c - b * c * conj p) / 2)

private lemma foot_iff {b c : ℂ} (hb : OnUnit b) (hc : OnUnit c) (hbc : b ≠ c)
    (p f : ℂ) : IsFoot p b c f ↔ f = (p + b + c - b * c * conj p) / 2 := by
  unfold OnUnit at hb hc
  have h : b * c * (conj c - conj b) = b - c := by
    linear_combination b * hc - c * hb
  have h' : conj b * conj c * (c - b) = conj b - conj c := by
    simpa using congrArg (fun z : ℂ => conj z) h
  unfold IsFoot
  simp only [map_sub]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination b * c * (h₁ - h₂) - (2 * f - b - p) * h - (c - b) * c * hb
  · rintro rfl
    simp only [map_div₀, map_ofNat, map_sub, map_mul, map_add, starRingEnd_self_apply]
    constructor
    · linear_combination (p * h' - conj p * h) / 2
    · linear_combination (p * h' + conj p * h) / 2 + hb - hc

private lemma focus_feet (t : Triangle) (u m : ℂ) :
    Focus t u m ↔ ∃ p, proj u (foot t p t.b t.c) = m ∧
      proj u (foot t p t.c t.a) = m ∧ proj u (foot t p t.a t.b) = m := by
  simp [Focus, foot, foot_iff t.hb t.hc t.bc, foot_iff t.hc t.ha t.ac.symm,
    foot_iff t.ha t.hb t.ab]

private noncomputable def Triangle.sum (t : Triangle) : ℂ := t.a + t.b + t.c
private noncomputable def Triangle.prod (t : Triangle) : ℂ := t.a * t.b * t.c
private noncomputable def Triangle.C (t : Triangle) : ℂ := 2 * t.o + t.r * t.sum
private noncomputable def Triangle.W (t : Triangle) : ℂ := t.r * t.prod

private lemma unit_prod (t : Triangle) : OnUnit t.prod := (t.ha.mul t.hb).mul t.hc

private lemma radius_ne (t : Triangle) : (t.r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.hr.ne'

private noncomputable def common (t : Triangle) (u p : ℂ) : ℂ :=
  proj u t.o + t.r * (p + t.sum + u * (conj p + conj t.sum))

private noncomputable def err (t : Triangle) (u p a : ℂ) : ℂ :=
  a * (1 + u * conj t.prod * p) + conj a * (u + t.prod * conj p)

private lemma projected {t : Triangle} {a b c : ℂ} (u p : ℂ) (ha : OnUnit a)
    (hs : t.sum = a + b + c) (hk : t.prod = a * b * c) :
    proj u (foot t p b c) = common t u p - t.r * err t u p a := by
  have h : t.prod * conj a = b * c := by
    rw [hk]
    unfold OnUnit at ha
    linear_combination b * c * ha
  have h' : conj t.prod * a = conj b * conj c := by
    simpa using congrArg (fun z : ℂ => conj z) h
  unfold common err proj foot
  rw [hs]
  simp only [map_div₀, map_ofNat, map_sub, map_mul, map_add, starRingEnd_self_apply,
    Complex.conj_ofReal]
  linear_combination (t.r : ℂ) * conj p * h + (t.r : ℂ) * u * p * h'

private lemma chord {a b x y : ℂ} (ha : OnUnit a) (hb : OnUnit b) (hab : a ≠ b)
    (h : a * x + conj a * y = b * x + conj b * y) : a * b * x = y := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  unfold OnUnit at ha hb
  linear_combination a * b * h - b * y * ha + a * y * hb

private lemma point {t : Triangle} {u p : ℂ} (hu : OnUnit u)
    (hab : err t u p t.a = err t u p t.b) (hac : err t u p t.a = err t u p t.c) :
    p = -t.prod * conj u := by
  have h := chord t.ha t.hb t.ab hab
  have k := chord t.ha t.hc t.ac hac
  have hx : 1 + u * conj t.prod * p = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero t.ha.ne (sub_ne_zero.mpr t.bc))
    linear_combination h - k
  have ht := unit_prod t
  unfold OnUnit at hu ht
  linear_combination t.prod * conj u * hx - p * hu - p * u * conj u * ht

private noncomputable def level (t : Triangle) (u : ℂ) : ℂ :=
  t.C + u * conj t.C - conj u * t.W - u ^ 2 * conj t.W

private lemma special (t : Triangle) {u : ℂ} (hu : OnUnit u) (a : ℂ) :
    common t u (-t.prod * conj u) - t.r * err t u (-t.prod * conj u) a = level t u := by
  have ht := unit_prod t
  unfold OnUnit at hu ht
  have hx : 1 + u * conj t.prod * (-t.prod * conj u) = 0 := by
    linear_combination -hu - u * conj u * ht
  have hy : u + t.prod * conj (-t.prod * conj u) = 0 := by
    simp only [map_mul, map_neg, starRingEnd_self_apply]
    linear_combination -u * ht
  unfold err common level proj Triangle.C Triangle.W
  rw [hx, hy]
  simp only [map_mul, map_neg, map_add, map_ofNat, starRingEnd_self_apply,
    Complex.conj_ofReal]
  ring

private lemma focus_iff (t : Triangle) {u m : ℂ} (hu : OnUnit u) :
    Focus t u m ↔ level t u = m := by
  rw [focus_feet]
  have a := fun p => projected (t := t) u p t.ha (b := t.b) (c := t.c) rfl rfl
  have b := fun p => projected (t := t) u p t.hb (b := t.c) (c := t.a)
    (by unfold Triangle.sum; ring) (by unfold Triangle.prod; ring)
  have c := fun p => projected (t := t) u p t.hc (b := t.a) (c := t.b)
    (by unfold Triangle.sum; ring) (by unfold Triangle.prod; ring)
  constructor
  · rintro ⟨p, h, k, l⟩
    rw [a] at h
    rw [b] at k
    rw [c] at l
    have hab : err t u p t.a = err t u p t.b := by
      apply mul_left_cancel₀ (radius_ne t)
      linear_combination k - h
    have hac : err t u p t.a = err t u p t.c := by
      apply mul_left_cancel₀ (radius_ne t)
      linear_combination l - h
    rw [point hu hab hac, special t hu] at h
    exact h
  · intro h
    refine ⟨-t.prod * conj u, ?_, ?_, ?_⟩
    · rw [a, special t hu, h]
    · rw [b, special t hu, h]
    · rw [c, special t hu, h]

private lemma invariants {t s : Triangle} (e : Equivalent t s) : t.C = s.C ∧ t.W = s.W := by
  have h (u : ℂ) (hu : OnUnit u) : level t u = level s u :=
    (focus_iff t hu).mp ((e u hu _).mpr ((focus_iff s hu).mpr rfl))
  have h₁ := h 1 (by simp [OnUnit])
  have h₂ := h (-1) (by simp [OnUnit])
  have h₃ := h Complex.I (by simp [OnUnit])
  have h₄ := h (-Complex.I) (by simp [OnUnit])
  simp only [level, map_one, map_neg, Complex.conj_I, neg_sq, Complex.I_sq] at h₁ h₂ h₃ h₄
  have hc : t.C = s.C := by linear_combination (h₁ + h₂ + h₃ + h₄) / 4
  have hc' : conj t.C = conj s.C := congrArg _ hc
  exact ⟨hc, by linear_combination hc' + (h₂ - h₁) / 2⟩

private lemma equivalent {t s : Triangle} (hc : t.C = s.C) (hw : t.W = s.W) :
    Equivalent t s := by
  intro u hu m
  rw [focus_iff t hu, focus_iff s hu]
  unfold level
  rw [hc, hw]

/-- Equal adjacent chords on a unit circle have the same central angle. -/
private lemma equal_chords {a b c : ℂ} (ha : OnUnit a) (hb : OnUnit b)
    (hc : OnUnit c) (hac : a ≠ c) (h : side a b = side b c) : b ^ 2 = a * c := by
  unfold side at h
  have he : a * conj b + conj a * b = c * conj b + conj c * b := by
    unfold OnUnit at ha hc
    linear_combination ha - hc - h
  have eq := chord ha hc hac he
  unfold OnUnit at hb
  linear_combination -b * eq + a * c * hb

private lemma sum_zero {t : Triangle} (e : Equilateral t) : t.sum = 0 := by
  have hb := equal_chords t.ha t.hb t.hc t.ac e.1
  have hc := equal_chords t.hb t.hc t.ha t.ab.symm e.2
  apply mul_left_cancel₀ (sub_ne_zero.mpr t.bc)
  unfold Triangle.sum
  linear_combination hb - hc

private lemma side_three {a b c : ℂ} (ha : OnUnit a) (hb : OnUnit b) (hc : OnUnit c)
    (hs : a + b + c = 0) : side a b = 3 := by
  have h : (a + b) * (conj a + conj b) = 1 := by
    rw [← map_add, eq_neg_of_add_eq_zero_left hs, map_neg, neg_mul_neg]
    exact hc
  unfold side
  unfold OnUnit at ha hb
  linear_combination 2 * ha + 2 * hb - h

private lemma equilateral {t : Triangle} (hs : t.sum = 0) : Equilateral t := by
  unfold Triangle.sum at hs
  have a := side_three t.ha t.hb t.hc hs
  have b := side_three t.hb t.hc t.ha (by linear_combination hs)
  have c := side_three t.hc t.ha t.hb (by linear_combination hs)
  exact ⟨a.trans b.symm, b.trans c.symm⟩

private lemma roots {t : Triangle} (h : Equilateral t) (x : ℂ) :
    (x = t.a ∨ x = t.b ∨ x = t.c) ↔ x ^ 3 = t.prod := by
  have hs := sum_zero h
  have hs' : conj t.a + conj t.b + conj t.c = 0 := by
    simpa [Triangle.sum] using congrArg (fun z : ℂ => conj z) hs
  have ha := t.ha
  have hb := t.hb
  have hc := t.hc
  unfold OnUnit at ha hb hc
  have hp : t.a * t.b + t.b * t.c + t.c * t.a = 0 := by
    linear_combination t.a * t.b * t.c * hs' - t.b * t.c * ha -
      t.a * t.c * hb - t.a * t.b * hc
  have hx : x ^ 3 - t.prod = (x - t.a) * (x - t.b) * (x - t.c) := by
    unfold Triangle.prod
    unfold Triangle.sum at hs
    linear_combination x ^ 2 * hs - x * hp
  rw [← sub_eq_zero (a := x ^ 3), hx, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

private lemma square_radius (t : Triangle) : t.W * conj t.W = ((t.r : ℂ) ^ 2) := by
  unfold Triangle.W
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, unit_prod t, mul_one, sq]

private lemma same_vertices {t s : Triangle} (ht : Equilateral t) (hs : Equilateral s)
    (e : Equivalent t s) : t.vertices = s.vertices := by
  obtain ⟨hc, hw⟩ := invariants e
  have ho : t.o = s.o := by
    unfold Triangle.C at hc
    rw [sum_zero ht, sum_zero hs, mul_zero, mul_zero, add_zero, add_zero] at hc
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hc
  have hr : t.r = s.r := by
    have he : ((t.r : ℂ) ^ 2) = (s.r : ℂ) ^ 2 := by
      rw [← square_radius t, ← square_radius s, hw]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at he
    have hr' := Complex.ofReal_injective he
    apply mul_left_cancel₀ (add_pos t.hr s.hr).ne'
    linear_combination hr'
  have hk : t.prod = s.prod := by
    unfold Triangle.W at hw
    rw [hr] at hw
    exact mul_left_cancel₀ (radius_ne s) hw
  ext z
  simp only [Triangle.vertices, Set.mem_ofPred_eq, roots ht, roots hs, hk, ho, hr]

private lemma unit_of_cube {x y : ℂ} (h : x ^ 3 = y) (hy : OnUnit y) : OnUnit x := by
  have h₃ : Complex.normSq x ^ 3 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← Complex.mul_conj, mul_pow, ← map_pow, h, Complex.ofReal_one]
    exact hy
  have hp : 0 < Complex.normSq x ^ 2 + Complex.normSq x + 1 := by
    nlinarith [Complex.normSq_nonneg x]
  have h₁ : Complex.normSq x = 1 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination h₃
  unfold OnUnit
  rw [Complex.mul_conj, h₁, Complex.ofReal_one]

private lemma third_turn : ∃ w : ℂ, w ^ 2 + w + 1 = 0 ∧ w ^ 3 = 1 ∧ w ≠ 1 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
  let w := (d - 1) / 2
  have hw : w ^ 2 + w + 1 = 0 := by
    unfold w
    linear_combination hd / 4
  refine ⟨w, hw, ?_, ?_⟩
  · linear_combination (w - 1) * hw
  · intro h
    rw [h] at hw
    norm_num at hw

private lemma construct (t : Triangle) : ∃ s : Triangle, Equilateral s ∧ Equivalent t s := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq t.prod (n := 3) (by norm_num)
  obtain ⟨w, hw, hw₃, hw₁⟩ := third_turn
  have ua := unit_of_cube ha (unit_prod t)
  have uw := unit_of_cube hw₃ (by simp [OnUnit])
  have hw₂ : w ^ 2 ≠ 1 := by
    intro h
    apply hw₁
    linear_combination hw₃ - w * h
  have hab : a ≠ a * w := by
    intro h
    apply hw₁
    apply mul_left_cancel₀ ua.ne
    rw [mul_one, h.symm]
  have hbc : a * w ≠ a * w ^ 2 := by
    intro h
    apply hw₁
    apply mul_left_cancel₀ (mul_ne_zero ua.ne uw.ne)
    linear_combination -h
  have hac : a ≠ a * w ^ 2 := by
    intro h
    apply hw₂
    apply mul_left_cancel₀ ua.ne
    rw [mul_one, h.symm]
  have uw₂ : OnUnit (w ^ 2) := by rw [sq]; exact uw.mul uw
  let s : Triangle := ⟨t.C / 2, t.r, a, a * w, a * w ^ 2, t.hr, ua, ua.mul uw,
    ua.mul uw₂, hab, hbc, hac⟩
  have hs : s.sum = 0 := by
    change a + a * w + a * w ^ 2 = 0
    linear_combination a * hw
  have hk : s.prod = t.prod := by
    change a * (a * w) * (a * w ^ 2) = t.prod
    linear_combination a ^ 3 * hw₃ + ha
  refine ⟨s, equilateral hs, equivalent ?_ ?_⟩
  · change t.C = 2 * (t.C / 2) + t.r * s.sum
    rw [hs]
    ring
  · unfold Triangle.W
    rw [hk]

/-- Exactly one unordered set of vertices gives an equivalent equilateral triangle. -/
public theorem solution (t : Triangle) :
    ∃! S : Set ℂ, ∃ s : Triangle, Equilateral s ∧ Equivalent t s ∧ s.vertices = S := by
  obtain ⟨s, hs, es⟩ := construct t
  refine ⟨s.vertices, ⟨s, hs, es, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, ev, rfl⟩
  apply same_vertices hv hs
  intro u hu m
  exact (ev u hu m).symm.trans (es u hu m)

end Bariz.Turkey.TST2018.P9
