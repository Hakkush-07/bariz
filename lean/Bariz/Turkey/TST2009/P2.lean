module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2009, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h269247p1459063)

## Restatement

A convex quadrilateral $ABCD$ has an incircle with center $O$ and
radius $r$. Let $P=AB\cap CD$, $Q=AD\cap BC$ and $K=AC\cap BD$.
If $k$ is the distance from $O$ to line $PQ$, prove that $OK\cdot k=r^2$.

## Solution

Take the incircle as the unit circle in the complex plane. Denote by
$a,b,c,d$ the points of contact on $AB,BC,CD,DA$, respectively.
The tangent at $a$ has equation $z+a^2\bar z=2a$, so its intersection
with the tangent at $d$ is $A=2ad/(a+d)$. Similarly $C=2bc/(b+c)$.

The equation of $AC$ is
$$
(b+c-a-d)z-\big(ad(b+c)-bc(a+d)\big)\bar z=2(bc-ad),
$$
as is seen by substituting $A,C$. Interchanging $b,d$ gives the
equation of $BD$. Subtracting at $K$ and dividing by $2(b-d)$ gives
$K+ac\bar K=a+c$. Similarly $K+bd\bar K=b+d$.

Now $P=2ac/(a+c)$, so $K\bar P+\bar K P=2$. Likewise
$K\bar Q+\bar K Q=2$. Thus the equation of $PQ$ is $K\cdot X=1$
in vector notation. Its distance from $O$ is $1/OK$. Restoring the
original scale gives $OK\cdot k=r^2$. $\square$
-/

namespace Bariz.Turkey.TST2009.P2

open ComplexConjugate

public structure Vertex (a b X : ℂ) : Prop where
  ne : a ≠ b
  first : X + a ^ 2 * conj X = 2 * a
  second : X + b ^ 2 * conj X = 2 * b

namespace Vertex

variable {a b X : ℂ}

private lemma flip (h : Vertex a b X) : Vertex b a X := ⟨h.ne.symm, h.second, h.first⟩

private lemma formulas (h : Vertex a b X) :
    (a + b) * conj X = 2 ∧ X = a * b * conj X := by
  have eq : (a + b) * conj X = 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
    linear_combination h.first - h.second
  exact ⟨eq, by linear_combination h.first - a * eq⟩

end Vertex

@[expose] public def Line (A C K : ℂ) := ∃ t : ℝ, K = t * A + (1 - (t : ℂ)) * C

private lemma diagonal {a b c d A C K : ℂ} (ha : Vertex a d A) (hc : Vertex b c C)
    (line : Line A C K) :
    (b + c - a - d) * K - (a * d * (b + c) - b * c * (a + d)) * conj K =
      2 * (b * c - a * d) := by
  obtain ⟨t, rfl⟩ := line
  rw [map_add, map_mul, map_mul, map_sub, map_one, Complex.conj_ofReal]
  obtain ⟨p, q⟩ := ha.formulas
  obtain ⟨r, s⟩ := hc.formulas
  linear_combination (b + c - a - d) * (t * q + (1 - (t : ℂ)) * s) +
    (b * c - a * d) * (t * p + (1 - (t : ℂ)) * r)

private lemma polar {a b c d A B C D K P : ℂ}
    (p : Vertex a c P) (ne : b ≠ d)
    (ha : Vertex a d A) (hb : Vertex a b B) (hc : Vertex b c C) (hd : Vertex c d D)
    (ac : Line A C K) (bd : Line B D K) : K.re * P.re + K.im * P.im = 1 := by
  have eq : K + a * c * conj K = a + c := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (sub_ne_zero.mpr ne))
    linear_combination diagonal ha hc ac - diagonal hb hd.flip bd
  obtain ⟨m, n⟩ := p.formulas
  have dot : K * conj P + conj K * P = 2 := by
    linear_combination conj P * eq + m + conj K * n
  have h := congrArg Complex.re dot
  norm_num [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  linarith

public theorem solution {a b c d A B C D K P Q : ℂ} {k r : ℝ}
    (ha : Vertex a d A) (hb : Vertex a b B) (hc : Vertex b c C) (hd : Vertex c d D)
    (p : Vertex a c P) (q : Vertex b d Q) (ac : Line A C K) (bd : Line B D K)
    (hr : 0 < r) (hk : 0 ≤ k) (ne : P ≠ Q)
    (dist : k ^ 2 * ((P.re - Q.re) ^ 2 + (P.im - Q.im) ^ 2) =
      r ^ 2 * (P.re * Q.im - P.im * Q.re) ^ 2) :
    (r * ‖K‖) * k = r ^ 2 := by
  have px := polar p q.ne ha hb hc hd ac bd
  have ca : Line C A K := by
    obtain ⟨t, rfl⟩ := ac
    refine ⟨1 - t, ?_⟩
    push_cast
    ring
  have qx := polar q p.ne.symm hb.flip hc hd ha.flip bd ca
  let T := P.re * Q.im - P.im * Q.re
  have u : K.re * T = Q.im - P.im := by
    unfold T
    linear_combination Q.im * px - P.im * qx
  have v : K.im * T = P.re - Q.re := by
    unfold T
    linear_combination P.re * qx - Q.re * px
  have len : (P.re - Q.re) ^ 2 + (P.im - Q.im) ^ 2 ≠ 0 := by
    intro eq
    exact ne (Complex.ext (by nlinarith [sq_nonneg (P.im - Q.im)])
      (by nlinarith [sq_nonneg (P.re - Q.re)]))
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  apply mul_right_cancel₀ len
  rw [mul_pow, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  linear_combination r ^ 2 * (K.re * K.re + K.im * K.im) * dist +
    r ^ 4 * ((K.re * T + (Q.im - P.im)) * u + (K.im * T + (P.re - Q.re)) * v)

end Bariz.Turkey.TST2009.P2
