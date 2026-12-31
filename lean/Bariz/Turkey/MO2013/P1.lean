module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2013, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564739p3301746)

## Restatement

The circle $\omega_1$ with diameter $AB$ and a circle $\omega_2$ with
center $A$ meet at $C,D$. A point $E$ on $\omega_2$ lies outside
$\omega_1$ and on the same side of $AB$ as $C$. Line $BE$ meets
$\omega_2$ again at $F$. A point $K$ on $\omega_1$ lies on the same
side of the diameter through $C$ as $A$ and satisfies
$$
2CK\cdot AC=CE\cdot AB.
$$
Line $KF$ meets $\omega_1$ again at $L$. Prove that the reflection
of $D$ in $BE$ lies on the circumcircle of $LFC$.

## Solution

Take the midpoint of $EF$ as origin, with $E=(-1,0)$, $F=(1,0)$,
$A=(0,a)$, $B=(b,0)$. Here $a>0$ and $b>1$, since $B$ is outside
$\omega_2$ and $E$ is outside $\omega_1$. Our circles are
$$
x^2+y^2=bx+ay,\qquad x^2+y^2=1+2ay.
$$
At either common point $bx=1+ay$, so
$$
(b^2-1)x^2=(1+a^2)y^2,\qquad x(ax+by-ab)=(1+a^2)y.
$$
Also $2bx=x^2+y^2+1>0$. Thus the condition on the side of $AB$
gives $C=(u,-mu)$ and $D=(d,md)$ for some $m>0$.
In particular $u(1+m^2)=b-am$.

Let $O$ be the midpoint of $AB$. Consider the direct similarity
$T(x,y)=(x+my,y-mx)$. It sends $\overrightarrow{AC}$ to
$2\overrightarrow{OC}$, as we see by substitution. Its ratio is
therefore $AB/AC$. By the given length equality, the vectors
$T(\overrightarrow{AE})$ and $2\overrightarrow{OK}$ have the same
length and the same distance from $2\overrightarrow{OC}$. They also
lie on the same side of $OC$ when drawn from $O$. Indeed, $T$ preserves
orientation and $\det(\overrightarrow{AC},\overrightarrow{AE})=-au-mu-a<0$.
Also $\det(2\overrightarrow{OC},2\overrightarrow{OA})=2(au-bmu-ab)<0$,
and $K,A$ lie on the same side of $OC$. Thus
$$
2\overrightarrow{OK}=T(-1,-a)=(-1-ma,m-a),
$$
so the ordinate of $K$ is $m/2$.

Consider the circle
$$
m\big((x-1)^2+y^2\big)+2(b-1)y=0.
$$
It passes through $F$, $C$ and the reflection $(d,-md)$ of $D$,
since $(x-1)^2+y^2=2(b-1)x$ at both common points of the original
circles. Write $L=F+t(K-F)$. Power at $F$ for $\omega_1$ gives
$t\,FK^2=1-b$. The left side of our circle equation at $L$ is
therefore $mt^2FK^2+2(b-1)tm/2=0$. This finishes the proof. $\square$
-/

namespace Bariz.Turkey.MO2013.P1

/-- A chord length and a choice of side determine a point on a circle. -/
private lemma unique {p q x y r s : ℝ}
    (norm : x ^ 2 + y ^ 2 = r ^ 2 + s ^ 2)
    (dist : (x - p) ^ 2 + (y - q) ^ 2 = (r - p) ^ 2 + (s - q) ^ 2)
    (side : p * y - q * x < 0) (side' : p * s - q * r < 0) : y = s := by
  have dot : p * x + q * y = p * r + q * s := by
    linear_combination (norm - dist) / 2
  have det : p * y - q * x = p * s - q * r := by
    apply mul_left_cancel₀ (add_neg side side').ne
    linear_combination (p ^ 2 + q ^ 2) * norm - (p * x + q * y + p * r + q * s) * dot
  have ne : p ^ 2 + q ^ 2 ≠ 0 := by
    intro eq
    have h₁ : p = 0 := by nlinarith [sq_nonneg q]
    have h₂ : q = 0 := by nlinarith [sq_nonneg p]
    rw [h₁, h₂] at side
    linarith
  apply mul_left_cancel₀ ne
  linear_combination p * det + q * dot

/-- Both common points satisfy the same quadratic equation for their slopes. -/
private lemma slope {a b x y : ℝ}
    (h₁ : x ^ 2 + y ^ 2 = b * x + a * y) (h₂ : x ^ 2 + y ^ 2 = 1 + 2 * a * y) :
    (b ^ 2 - 1) * x ^ 2 = (1 + a ^ 2) * y ^ 2 := by
  linear_combination (b * x + 1 + a * y) * (h₂ - h₁) - h₂

variable {a b u v d e m x y t : ℝ}

private lemma parameters (ha : 0 < a) (hb : 1 < b)
    (c₁ : u ^ 2 + v ^ 2 = b * u + a * v) (c₂ : u ^ 2 + v ^ 2 = 1 + 2 * a * v)
    (d₁ : d ^ 2 + e ^ 2 = b * d + a * e) (d₂ : d ^ 2 + e ^ 2 = 1 + 2 * a * e)
    (side : a * u + b * v < a * b) (diff : u ≠ d ∨ v ≠ e) :
    0 < u ∧ ∃ m : ℝ, 0 < m ∧ v = -m * u ∧ e = m * d ∧
      b ^ 2 - 1 = (1 + a ^ 2) * m ^ 2 := by
  have hu : 0 < u := by
    have h : 0 < b * u := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact pos_of_mul_pos_right h (by linarith)
  have hv : v < 0 := by
    have eq : u * (a * u + b * v - a * b) = (1 + a ^ 2) * v := by
      linear_combination a * c₁ + v * (c₂ - c₁)
    exact neg_of_mul_neg_right (eq ▸ mul_neg_of_pos_of_neg hu (sub_neg.mpr side)) (by positivity)
  let m := -v / u
  have hm : 0 < m := div_pos (neg_pos.mpr hv) hu
  have vc : v = -m * u := by unfold m; field_simp
  have rel : b ^ 2 - 1 = (1 + a ^ 2) * m ^ 2 := by
    have h := slope c₁ c₂
    rw [vc] at h
    apply mul_right_cancel₀ (pow_ne_zero 2 hu.ne')
    linear_combination h
  refine ⟨hu, m, hm, vc, ?_, rel⟩
  have factor : (e - m * d) * (e + m * d) = 0 := by
    apply mul_left_cancel₀ (show 1 + a ^ 2 ≠ 0 by positivity)
    linear_combination d ^ 2 * rel - slope d₁ d₂
  rcases mul_eq_zero.mp factor with r | r
  · exact sub_eq_zero.mp r
  · have h : u = d := by
      have : 0 < b := by linarith
      apply mul_left_cancel₀ (show b + a * m ≠ 0 by positivity)
      linear_combination (c₂ - c₁) - (d₂ - d₁) + a * (vc - r)
    exact False.elim (diff.elim (· h) (fun ne => ne (by rw [vc, h]; linarith)))

private lemma ordinate (ha : 0 < a) (hu : 0 < u) (hm : 0 < m)
    (rel : b ^ 2 - 1 = (1 + a ^ 2) * m ^ 2)
    (c₁ : u ^ 2 + (-m * u) ^ 2 = b * u + a * (-m * u))
    (hK : x ^ 2 + y ^ 2 = b * x + a * y)
    (chord : 4 * (1 + a ^ 2) * ((x - u) ^ 2 + (y - -m * u) ^ 2) =
      (a ^ 2 + b ^ 2) * ((u + 1) ^ 2 + (-m * u) ^ 2))
    (side : (2 * u - b) * (2 * y - a) - (2 * (-m * u) - a) * (2 * x - b) < 0) :
    2 * y = m := by
  have eq : 2 * u - b = u + m * (-m * u - a) := by
    apply mul_left_cancel₀ hu.ne'
    linear_combination c₁
  have short : 4 * ((x - u) ^ 2 + (y - -m * u) ^ 2) =
      (1 + m ^ 2) * ((u + 1) ^ 2 + (-m * u) ^ 2) := by
    apply mul_left_cancel₀ (show 1 + a ^ 2 ≠ 0 by positivity)
    linear_combination chord + ((u + 1) ^ 2 + (-m * u) ^ 2) * rel
  have norm : (2 * x - b) ^ 2 + (2 * y - a) ^ 2 = (-1 - m * a) ^ 2 + (m - a) ^ 2 := by
    linear_combination 4 * hK + rel
  have dist : (2 * x - b - (2 * u - b)) ^ 2 + (2 * y - a - (2 * (-m * u) - a)) ^ 2 =
      (-1 - m * a - (2 * u - b)) ^ 2 + (m - a - (2 * (-m * u) - a)) ^ 2 := by
    linear_combination short + (2 * (-1 - m * a) - (2 * u - b) -
      (u + m * (-m * u - a))) * eq
  have neg : (2 * u - b) * (m - a) - (2 * (-m * u) - a) * (-1 - m * a) < 0 := by
    rw [eq]
    have h : 0 < (1 + m ^ 2) * (a * u + m * u + a) := by positivity
    linarith
  linarith only [unique norm dist side neg]

@[expose] public def OnCircle (m b x y : ℝ) : Prop :=
  m * ((x - 1) ^ 2 + y ^ 2) + 2 * (b - 1) * y = 0

/-- C=(u,v), D=(d,e), K=(x,y) and L=F+t(K−F). The circle through L,F,C
and the reflection of D is given explicitly, with nonzero quadratic term. -/
public theorem solution (ha : 0 < a) (hb : 1 < b)
    (c₁ : u ^ 2 + v ^ 2 = b * u + a * v) (c₂ : u ^ 2 + v ^ 2 = 1 + 2 * a * v)
    (d₁ : d ^ 2 + e ^ 2 = b * d + a * e) (d₂ : d ^ 2 + e ^ 2 = 1 + 2 * a * e)
    (sideE : a * u + b * v < a * b) (diff : u ≠ d ∨ v ≠ e)
    (hK : x ^ 2 + y ^ 2 = b * x + a * y)
    (sideK : (2 * u - b) * (2 * y - a) - (2 * v - a) * (2 * x - b) < 0)
    (chord : 4 * (1 + a ^ 2) * ((x - u) ^ 2 + (y - v) ^ 2) =
      (a ^ 2 + b ^ 2) * ((u + 1) ^ 2 + v ^ 2)) (ht : t ≠ 1)
    (hL : (1 + t * (x - 1)) ^ 2 + (t * y) ^ 2 = b * (1 + t * (x - 1)) + a * (t * y)) :
    ∃ m : ℝ, 0 < m ∧ OnCircle m b (1 + t * (x - 1)) (t * y) ∧
      OnCircle m b 1 0 ∧ OnCircle m b u v ∧ OnCircle m b d (-e) := by
  obtain ⟨hu, m, hm, rfl, rfl, rel⟩ := parameters ha hb c₁ c₂ d₁ d₂ sideE diff
  have hy := ordinate ha hu hm rel c₁ hK chord sideK
  have power : t * ((x - 1) ^ 2 + y ^ 2) = 1 - b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    linear_combination hL - t * hK
  refine ⟨m, hm, ?_, ?_, ?_, ?_⟩ <;> unfold OnCircle
  · linear_combination m * t * power + (b - 1) * t * hy
  · ring
  · linear_combination m * (2 * c₁ - c₂)
  · linear_combination m * (2 * d₁ - d₂)

end Bariz.Turkey.MO2013.P1
