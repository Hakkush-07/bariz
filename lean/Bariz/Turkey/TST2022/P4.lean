module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2022, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800674p24671042)

## Restatement

Three circles $\omega_1,\omega_2,\Gamma$ lie on the same side of a
line $\ell$. The circles $\omega_1,\omega_2$ are disjoint and have
different radii. They touch $\ell$ at $K,L$ and $\Gamma$ at $M,N$,
respectively. A circle through $K,L$ meets $\Gamma$ at $A,B$. Let
$R,S$ be the reflections of $M,N$ in $\ell$.
Prove that $A,B,R,S$ are concyclic or collinear.

## Solution

The archived statement misses the collinear case. For example, let
$\ell$ be the horizontal axis and take $\Gamma$ with center $(0,2)$
and radius $1$. Put $K=(0,0)$ and $L=(9,0)$ and take the two radii
to be $1/2$ and $14$, respectively. Then $R=(0,-1)$ and $S=(3/5,-14/5)$.
The circle $x^2+y^2-9x-7y=0$ meets $\Gamma$ at $A=(-1,2)$ and
$B=(-4/5,7/5)$. All four points lie on $3x+y+1=0$.

In general take $\ell$ as the horizontal axis, with $K=(k,0)$ and
$L=(l,0)$. Write $(0,h)$ for the center of $\Gamma$ and $g$ for its
radius. Thus $h\ge g$. Put $t=h+g$ and $d=h^2-g^2$.

We claim that $M,N$ both satisfy
$$
t(k+l)x+t(d-kl)=(t^2-kl)y.
$$
Indeed, let $r$ be the radius of $\omega_1$. For external tangency,
$$
k^2+d=2rt,\qquad M=\left(\frac{gk}{r+g},\frac{rt}{r+g}\right).
$$
Substitution proves the claim for $M$. If the tangency is internal,
$\omega_1$ cannot contain $\Gamma$, since $N$ lies outside $\omega_1$.
Thus $\Gamma$ contains $\omega_1$ and touches $\ell$ at $K$, so
$h=g$, $k=0$ and $M=K$. The claim still holds. Similarly it holds for $N$.

Put $G=x^2+y^2-2hy+d$. The given circle through $K,L$ has equation
$x^2+y^2-(k+l)x-wy+kl=0$ for some $w$. Subtracting and multiplying
by $t$, we see that $A,B$ both satisfy
$$
F=t(k+l)x+t(w-2h)y+t(d-kl)=0.
$$
At $R,S$ our claim gives $F=\mu y$ where $\mu=t(w-2h)-(t^2-kl)$,
and reflection gives $G=-4hy$. Therefore if $\mu\ne0$, the circle
$G+(4h/\mu)F=0$ contains all four points. If $\mu=0$ the four points
lie on $F=0$, which is a line since $k+l$ and $t^2-kl$ cannot both
vanish. $\square$
-/

namespace Bariz.Turkey.TST2022.P4

@[expose] public def Concyclic (A B R S : ℝ × ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ P : ℝ × ℝ, P = A ∨ P = B ∨ P = R ∨ P = S →
    P.1 ^ 2 + P.2 ^ 2 + a * P.1 + b * P.2 + c = 0

@[expose] public def Collinear (A B R S : ℝ × ℝ) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ P : ℝ × ℝ, P = A ∨ P = B ∨ P = R ∨ P = S →
    a * P.1 + b * P.2 + c = 0

/-- The two tangency types are encoded by a signed radius e=±g.
The contact point divides the line of centers in the corresponding ratio. -/
public structure Contact (h g k r x y : ℝ) : Prop where
  radius : 0 < r
  small : (x - k) ^ 2 + (y - r) ^ 2 = r ^ 2
  gamma : x ^ 2 + (y - h) ^ 2 = g ^ 2
  tangent : ∃ e : ℝ, (e = g ∨ e = -g) ∧ r + e ≠ 0 ∧
    k ^ 2 + (h - r) ^ 2 = (r + e) ^ 2 ∧
    (r + e) * x = k * e ∧ (r + e) * y = r * (h + e)

@[expose] public def Intersection (h g k l w : ℝ) (P : ℝ × ℝ) : Prop :=
  P.1 ^ 2 + (P.2 - h) ^ 2 = g ^ 2 ∧
  P.1 ^ 2 + P.2 ^ 2 - (k + l) * P.1 - w * P.2 + k * l = 0

/-- In the example above all four points are on 3x + y + 1 = 0,
and even A, B, R alone cannot lie on a circle. -/
public theorem counterexample :
    ∃ h g k l r s x y u v w : ℝ, ∃ A B : ℝ × ℝ,
      0 < g ∧ g ≤ h ∧ r ≠ s ∧ 4 * r * s < (k - l) ^ 2 ∧
      Contact h g k r x y ∧ Contact h g l s u v ∧ A ≠ B ∧
      Intersection h g k l w A ∧ Intersection h g k l w B ∧
      Collinear A B (x, -y) (u, -v) ∧ ¬ Concyclic A B (x, -y) (u, -v) := by
  refine ⟨2, 1, 0, 9, 1 / 2, 14, 0, 1, 3 / 5, 14 / 5, 7, (-1, 2), (-4 / 5, 7 / 5),
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · norm_num
  · norm_num [Intersection]
  · norm_num [Intersection]
  · refine ⟨3, 1, 1, by norm_num, ?_⟩
    rintro P (rfl | rfl | rfl | rfl) <;> norm_num
  · rintro ⟨a, b, c, all⟩
    have ha := all _ (Or.inl rfl)
    have hb := all _ (Or.inr (Or.inl rfl))
    have hr := all _ (Or.inr (Or.inr (Or.inl rfl)))
    norm_num at ha hb hr
    linarith

variable {h g k l r s x y u v w : ℝ}

/-- A point on either disjoint circle lies outside the other. -/
private lemma outside (hr : 0 < r) (hs : 0 < s) (sep : 4 * r * s < (k - l) ^ 2)
    (on : (u - l) ^ 2 + (v - s) ^ 2 = s ^ 2) :
    r ^ 2 < (u - k) ^ 2 + (v - r) ^ 2 := by
  have id : (r + s) * s * ((u - k) ^ 2 + (v - r) ^ 2 - r ^ 2) =
      ((r + s) * u - s * k - r * l) ^ 2 + ((r + s) * v - 2 * r * s) ^ 2 +
      r * s * ((k - l) ^ 2 - 4 * r * s) := by
    linear_combination -(r + s) * r * on
  have pos := sub_pos.mpr sep
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ (r + s) * s by positivity)
  rw [id]
  positivity

private lemma contact_line (hg : 0 < g) (hh : g ≤ h) (sep : 4 * r * s < (k - l) ^ 2)
    (a : Contact h g k r x y) (b : Contact h g l s u v) :
    (h + g) * (k + l) * x + (h + g) * (h ^ 2 - g ^ 2 - k * l) =
      ((h + g) ^ 2 - k * l) * y := by
  obtain ⟨e, he, ne, dist, mx, my⟩ := a.tangent
  rcases he with he | he <;> subst e
  · apply mul_left_cancel₀ ne
    linear_combination (h + g) * (k + l) * mx - ((h + g) ^ 2 - k * l) * my +
      (h + g) * g * dist
  · have lt : r < g := by
      by_contra! le
      have pr : 0 < r - g := sub_pos.mpr (le.lt_of_ne fun eq => ne (by rw [eq]; ring))
      have out := outside a.radius b.radius sep b.small
      have id : (r - g) * g * ((u - k) ^ 2 + (v - r) ^ 2 - r ^ 2) +
          ((r - g) * u + g * k) ^ 2 + ((r - g) * (v - h) - g * (h - r)) ^ 2 = 0 := by
        linear_combination r * (r - g) * b.gamma + r * g * dist
      have := sub_pos.mpr out
      exact (show 0 < (r - g) * g * ((u - k) ^ 2 + (v - r) ^ 2 - r ^ 2) +
          ((r - g) * u + g * k) ^ 2 + ((r - g) * (v - h) - g * (h - r)) ^ 2 by
        positivity).ne id.symm
    have zero : k ^ 2 + (h - g) * (h + g - 2 * r) = 0 := by linear_combination dist
    have pos : 0 < h + g - 2 * r := by linarith
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hh) pos.le),
      sq_eq_zero_iff, mul_eq_zero_iff_right pos.ne', sub_eq_zero] at zero
    obtain ⟨rfl, rfl⟩ := zero
    have xx : x = 0 := (mul_eq_zero_iff_left ne).mp (by simpa using mx)
    have yy : y = 0 := (mul_eq_zero_iff_left ne).mp (by simpa using my)
    rw [xx, yy]
    ring

/-- R and S are (x,−y) and (u,−v), respectively. The result also
covers the case of circles of equal radii. -/
public theorem solution {A B : ℝ × ℝ}
    (hg : 0 < g) (hh : g ≤ h) (sep : 4 * r * s < (k - l) ^ 2)
    (a : Contact h g k r x y) (b : Contact h g l s u v)
    (ha : Intersection h g k l w A) (hb : Intersection h g k l w B) :
    Concyclic A B (x, -y) (u, -v) ∨ Collinear A B (x, -y) (u, -v) := by
  let t := h + g
  let d := h ^ 2 - g ^ 2
  let i := t * (k + l)
  let j := t * (w - 2 * h)
  let c := t * (d - k * l)
  let μ := j - (t ^ 2 - k * l)
  let G (P : ℝ × ℝ) := P.1 ^ 2 + P.2 ^ 2 - 2 * h * P.2 + d
  let F (P : ℝ × ℝ) := i * P.1 + j * P.2 + c
  have main (P : ℝ × ℝ) (p : Intersection h g k l w P) : G P = 0 ∧ F P = 0 := by
    unfold G F i j c t d
    exact ⟨by linear_combination p.1, by linear_combination (h + g) * (p.1 - p.2)⟩
  have refl (P : ℝ × ℝ) (p : P = (x, -y) ∨ P = (u, -v)) :
      G P = -4 * h * P.2 ∧ F P = μ * P.2 := by
    have sep' : 4 * s * r < (l - k) ^ 2 := by nlinarith [sep]
    rcases p with rfl | rfl <;> dsimp [G, F, μ, i, j, c, t, d]
    · exact ⟨by linear_combination a.gamma, by linear_combination contact_line hg hh sep a b⟩
    · exact ⟨by linear_combination b.gamma, by linear_combination contact_line hg hh sep' b a⟩
  by_cases bad : μ = 0
  · right
    refine ⟨i, j, c, ?_, ?_⟩
    · by_cases nz : i = 0
      · have pos : 0 < t := by unfold t; linarith
        have kl := (mul_eq_zero_iff_left pos.ne').mp nz
        have eq : l = -k := by linarith
        unfold μ at bad
        rw [eq] at bad
        exact Or.inr (by nlinarith [sq_pos_of_pos pos, sq_nonneg k])
      · exact Or.inl nz
    · rintro P (rfl | rfl | p)
      · exact (main P ha).2
      · exact (main P hb).2
      · change F P = 0
        rw [(refl P p).2, bad, zero_mul]
  · left
    let z := 4 * h / μ
    have zm : z * μ = 4 * h := div_mul_cancel₀ _ bad
    refine ⟨z * i, z * j - 2 * h, d + z * c, ?_⟩
    intro P p
    have eq : G P + z * F P = 0 := by
      rcases p with rfl | rfl | p
      · rw [(main P ha).1, (main P ha).2, mul_zero, add_zero]
      · rw [(main P hb).1, (main P hb).2, mul_zero, add_zero]
      · rw [(refl P p).1, (refl P p).2, ← mul_assoc z, zm]
        ring
    unfold G F at eq
    linear_combination eq

end Bariz.Turkey.TST2022.P4
