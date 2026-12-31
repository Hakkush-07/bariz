module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2012, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h508906p2859965)

## Restatement

Let $B,D$ be interior points of the sides $AE,AF$ of a triangle $AEF$.
Triangles $ABF$ and $ADE$ have the same excircle opposite $A$, with center $I$.
Let $C=BF\cap DE$. Denote the circumcenters of $IAB,IBC,ICD,IDA$ by
$P_1,P_2,P_3,P_4$ and those of $IAE,IEC,ICF,IFA$ by $Q_1,Q_2,Q_3,Q_4$,
respectively.

(a) Prove that the four $P_i$ lie on a circle and the four $Q_i$ lie on a circle.

(b) If the centers of these circles are $O_1,O_2$, prove that $I,O_1,O_2$
are collinear.

## Solution

Take the common excircle to be the unit circle centered at the origin in the
complex plane. Write $a,b,c,d$ for the points of contact of $AE,BF,DE,AF$,
respectively. Put $z=a+b+c+d$.

The tangents at $a,b$ meet at $B=2ab/(a+b)$. If $p=P_1$, the circle with
center $p$ through the origin passes through $B$. Hence
$p\overline B+\bar pB=B\overline B$, or $p+ab\bar p=B$. Similarly
$p+ad\bar p=A$. Subtracting these two equations gives
$$
\bar p=\frac{2a}{(a+b)(a+d)}.
$$
Thus
$$
\frac2{\bar p}-z=\frac{bd-ac}{a}.
$$
Cyclically permuting $a,b,c,d$ changes at most the sign of the numerator.
So the four points $2/\overline{P_i}$ lie on the circle with center $z$
and radius $r=|bd-ac|$.

This radius is positive. Indeed, orient the real axis from $I$ to $A$ and
choose $a$ below it. Then $a,d$ are conjugates with positive real part.
Since $BF,DE$ separate $A$ from $I$, both $b,c$ have larger real part than
$a$. Thus $bd$ has positive imaginary part and $ac$ negative imaginary part.

Put $k=|z|^2-r^2$. Using $\bar a=1/a$ and similarly for the other points,
we find
$$
abcd\,k=(a+b)(b+c)(c+d)(d+a)\ne0,
$$
since the corresponding tangents meet. Expanding $|2-z\bar p|^2=r^2|p|^2$
now gives $|kp-2z|^2=4r^2$. Thus the $P_i$ lie on a circle with center
$2z/k$.

Interchanging $b,c$ gives the other four circumcenters, in the same order.
The sum $z$ stays unchanged, so both centers are real multiples of $z$.
This proves both claims. $\square$
-/

namespace Bariz.Turkey.MO2012.P6

open Complex ComplexConjugate

/-- Tangents at distinct unit points a and b intersect at X. -/
@[expose] public def Meet (a b X : ℂ) : Prop :=
  a ≠ b ∧ X * conj a + conj X * a = 2 ∧ X * conj b + conj X * b = 2

/-- p is the circumcenter of the triangle with vertices 0, X, Y. -/
@[expose] public def Center (p X Y : ℂ) : Prop :=
  normSq (p - X) = normSq p ∧ normSq (p - Y) = normSq p

variable {a b c d p X Y : ℂ}

private lemma unit (ha : normSq a = 1) : a * conj a = 1 := by
  rw [mul_conj, ha, ofReal_one]

private lemma Meet.flip (h : Meet a b X) : Meet b a X :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma intersection (ha : normSq a = 1) (hb : normSq b = 1) (h : Meet a b X) :
    conj X * (a + b) = 2 ∧ conj X * a * b = X ∧ X * (a + b) = 2 * a * b := by
  have first : conj X * (a + b) = 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.1)
    linear_combination a * h.2.1 - b * h.2.2 - X * unit ha + X * unit hb
  have second : conj X * a * b = X := by
    linear_combination a * first - a * h.2.1 + X * unit ha
  refine ⟨first, second, ?_⟩
  linear_combination a * b * first - (a + b) * second

private lemma sum_ne (ha : normSq a = 1) (hb : normSq b = 1) (h : Meet a b X) :
    a + b ≠ 0 := by
  intro e
  have eq := (intersection ha hb h).1
  rw [e, mul_zero] at eq
  norm_num at eq

private lemma equation (ha : normSq a = 1) (hb : normSq b = 1) (h : Meet a b X)
    (circle : normSq (p - X) = normSq p) : (a + b) * (p + conj p * a * b) = 2 * a * b := by
  obtain ⟨first, second, third⟩ := intersection ha hb h
  have pow := congrArg Complex.ofReal circle
  rw [← mul_conj, ← mul_conj, map_sub] at pow
  have e : p + conj p * a * b = X := by
    apply mul_left_cancel₀ (show conj X ≠ 0 by
      intro hz
      rw [hz, zero_mul] at first
      norm_num at first)
    linear_combination -pow + conj p * second
  rw [e, mul_comm, third]

private lemma inverted (ha : normSq a = 1) (hb : normSq b = 1) (hd : normSq d = 1)
    (ne : b ≠ d) (h₁ : Meet a b X) (h₂ : Meet a d Y) (hp : Center p X Y) (c : ℂ) :
    normSq (2 - (a + b + c + d) * conj p) = normSq p * normSq (b * d - a * c) := by
  have hn : a ≠ 0 := normSq_pos.mp (ha.symm ▸ one_pos)
  have f : conj p * (a + b) * (a + d) = 2 * a := by
    apply mul_left_cancel₀ (mul_ne_zero hn (sub_ne_zero.mpr ne))
    linear_combination (a + d) * equation ha hb h₁ hp.1 - (a + b) * equation ha hd h₂ hp.2
  have e : a * (2 - (a + b + c + d) * conj p) = conj p * (b * d - a * c) := by
    linear_combination -f
  simpa only [normSq_mul, normSq_conj, ha, one_mul] using congrArg normSq e

private lemma product (ha : normSq a = 1) (hb : normSq b = 1)
    (hc : normSq c = 1) (hd : normSq d = 1) :
    a * b * c * d * ↑(normSq (a + b + c + d) - normSq (b * d - a * c)) =
      (a + b) * (b + c) * (c + d) * (d + a) := by
  have sum : a * b * c * d * conj (a + b + c + d) =
      b * c * d + a * c * d + a * b * d + a * b * c := by
    simp only [map_add]
    linear_combination b * c * d * unit ha + a * c * d * unit hb +
      a * b * d * unit hc + a * b * c * unit hd
  have dif : a * b * c * d * conj (b * d - a * c) = a * c - b * d := by
    simp only [map_sub, map_mul]
    linear_combination a * c * d * conj d * unit hb + a * c * unit hd -
      b * c * d * conj c * unit ha - b * d * unit hc
  rw [ofReal_sub, ← mul_conj, ← mul_conj]
  linear_combination (a + b + c + d) * sum - (b * d - a * c) * dif

private lemma restore {z R : ℂ} {k : ℝ} (hk : k = normSq z - normSq R) (ne : k ≠ 0)
    (h : normSq (2 - z * conj p) = normSq p * normSq R) :
    normSq (p - ↑(2 / k) * z) = 4 * normSq R / (k * k) := by
  have kdef : (↑k : ℂ) = z * conj z - R * conj R := by
    rw [hk, ofReal_sub, mul_conj, mul_conj]
  have eq := congrArg Complex.ofReal h
  rw [ofReal_mul, ← mul_conj, ← mul_conj, ← mul_conj, map_sub, map_mul, conj_conj] at eq
  have quad : 4 - 2 * (p * conj z + z * conj p) + ↑k * p * conj p = (0 : ℂ) := by
    simp only [map_ofNat] at eq
    linear_combination eq + p * conj p * kdef
  have e : normSq (↑k * p - 2 * z) = 4 * normSq R := by
    apply ofReal_inj.mp
    rw [ofReal_mul, ofReal_ofNat, ← mul_conj, ← mul_conj, map_sub, map_mul, map_mul,
      conj_ofReal, map_ofNat]
    linear_combination ↑k * quad - 4 * kdef
  apply (eq_div_iff (mul_ne_zero ne ne)).mpr
  rw [mul_comm, ← normSq_ofReal, ← normSq_mul, mul_sub, ← mul_assoc, ← ofReal_mul,
    mul_div_cancel₀ _ ne, ofReal_ofNat]
  exact e

/-- The squared radius is required to be strictly positive. -/
@[expose] public def Through (O p₁ p₂ p₃ p₄ : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ normSq (p₁ - O) = r ∧ normSq (p₂ - O) = r ∧
    normSq (p₃ - O) = r ∧ normSq (p₄ - O) = r

private lemma four {A B C D p₁ p₂ p₃ p₄ : ℂ}
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (hd : normSq d = 1)
    (ac : a ≠ c) (bd : b ≠ d) (ne : b * d ≠ a * c)
    (ad : Meet a d A) (ab : Meet a b B) (bc : Meet b c C) (cd : Meet c d D)
    (h₁ : Center p₁ A B) (h₂ : Center p₂ B C) (h₃ : Center p₃ C D) (h₄ : Center p₄ D A) :
    ∃ t : ℝ, Through (↑t * (a + b + c + d)) p₁ p₂ p₃ p₄ := by
  let z := a + b + c + d
  let R := b * d - a * c
  let k := normSq z - normSq R
  have hk : k ≠ 0 := by
    have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero (sum_ne ha hb ab) (sum_ne hb hc bc))
      (sum_ne hc hd cd)) (sum_ne hd ha ad.flip)
    rw [← product ha hb hc hd] at nz
    exact ofReal_ne_zero.mp (right_ne_zero_of_mul nz)
  have pos : 0 < normSq R := normSq_pos.mpr (sub_ne_zero.mpr ne)
  refine ⟨2 / k, 4 * normSq R / (k * k), div_pos (by positivity) (mul_self_pos.mpr hk),
    restore rfl hk ?_, restore rfl hk ?_, restore rfl hk ?_, restore rfl hk ?_⟩
  · have eq := inverted ha hd hb bd.symm ad ab h₁ c
    rw [show a + d + c + b = z by unfold z; ring, mul_comm d b] at eq
    exact eq
  · have eq := inverted hb ha hc ac ab.flip bc h₂ d
    rw [show b + a + d + c = z by unfold z; ring,
      show a * c - b * d = -R by unfold R; ring, normSq_neg] at eq
    exact eq
  · have eq := inverted hc hb hd bd bc.flip cd h₃ a
    rw [show c + b + a + d = z by unfold z; ring, mul_comm c a] at eq
    exact eq
  · have eq := inverted hd hc ha ac.symm cd.flip ad.flip h₄ b
    rw [show d + c + b + a = z by unfold z; ring,
      show c * a - d * b = -R by unfold R; ring, normSq_neg] at eq
    exact eq

/-- The signed distance from A to each internal tangent exceeds zero.
The corresponding contact is strictly between a and d on the short arc. -/
private lemma inner {u v : ℂ} (hu : normSq u = 1) (hv : normSq v = 1)
    (pos : 0 < u.re) (large : u.re < v.re) :
    (0 < u.im → 0 < (v * u).im) ∧ (u.im < 0 → (u * v).im < 0) := by
  rw [normSq_apply] at hu hv
  have h : v.im * v.im < u.im * u.im := by
    nlinarith [mul_pos (sub_pos.mpr large) (show 0 < v.re + u.re by linarith)]
  rw [mul_im, mul_im]
  constructor
  · intro hh
    have : -u.im < v.im := by nlinarith
    nlinarith
  · intro hh
    have : v.im < -u.im := by nlinarith
    nlinarith

/-- The positive real axis runs from I through A. The points of tangency
of AE, BF, DE and AF are a, b, c and d. -/
public theorem solution {A B C D E F p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℂ}
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (hd : normSq d = 1)
    (ad : Meet a d A) (ab : Meet a b B) (bc : Meet b c C) (cd : Meet c d D)
    (ac : Meet a c E) (bd : Meet b d F)
    (axis : A.im = 0) (pos : 0 < A.re) (below : a.im < 0) (above : 0 < d.im)
    (bf : 1 < A.re * b.re) (de : 1 < A.re * c.re)
    (h₁ : Center p₁ A B) (h₂ : Center p₂ B C) (h₃ : Center p₃ C D) (h₄ : Center p₄ D A)
    (g₁ : Center q₁ A E) (g₂ : Center q₂ E C) (g₃ : Center q₃ C F) (g₄ : Center q₄ F A) :
    ∃ O₁ O₂, Through O₁ p₁ p₂ p₃ p₄ ∧ Through O₂ q₁ q₂ q₃ q₄ ∧
      O₁.re * O₂.im = O₁.im * O₂.re := by
  have left := congrArg Complex.re ad.2.1
  have right := congrArg Complex.re ad.2.2
  simp only [add_re, mul_re, conj_re, conj_im, axis, neg_zero, zero_mul, sub_zero,
    show (2 : ℂ).re = 2 by simp]
    at left right
  have ax : A.re * a.re = 1 := by linarith
  have dx : A.re * d.re = 1 := by linarith
  have pa : 0 < a.re := pos_of_mul_pos_right (ax.symm ▸ one_pos) pos.le
  have pd : 0 < d.re := pos_of_mul_pos_right (dx.symm ▸ one_pos) pos.le
  have bpos := (inner hd hb pd (lt_of_mul_lt_mul_left (dx.trans_lt bf) pos.le)).1 above
  have cpos := (inner hd hc pd (lt_of_mul_lt_mul_left (dx.trans_lt de) pos.le)).1 above
  have bneg := (inner ha hb pa (lt_of_mul_lt_mul_left (ax.trans_lt bf) pos.le)).2 below
  have cneg := (inner ha hc pa (lt_of_mul_lt_mul_left (ax.trans_lt de) pos.le)).2 below
  have ne : b * d ≠ a * c := fun h => (cneg.trans bpos).ne (congrArg im h.symm)
  have ne' : c * d ≠ a * b := fun h => (bneg.trans cpos).ne (congrArg im h.symm)
  obtain ⟨s, hs⟩ := four ha hb hc hd ac.1 bd.1 ne ad ab bc cd h₁ h₂ h₃ h₄
  obtain ⟨t, ht⟩ := four ha hc hb hd ab.1 cd.1 ne' ad ac bc.flip bd g₁ g₂ g₃ g₄
  rw [add_right_comm a c b] at ht
  exact ⟨_, _, hs, ht, by simp [mul_re, mul_im]; ring⟩

end Bariz.Turkey.MO2012.P6
