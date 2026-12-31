module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2014, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614339p3655530)

## Restatement

In triangle $ABC$, points $D,E,F$ lie in the interiors of $BC,CA,AB$,
respectively, and $AD,BE,CF$ concur at $P$. A line through $A$ meets
rays $DE$ and $DF$ at $Q$ and $R$, respectively. Points $M,N$ lie on
rays $DB,DC$, respectively, both distinct from $D$. Suppose
$$
\frac{QN^2}{DN}+\frac{RM^2}{DM}
=\frac{(DQ+DR)^2-2RQ^2+2DM\cdot DN}{MN}.
$$
Prove that $AD\perp BC$.

## Solution

Take $D=(0,0)$, $M=(-m,0)$, $N=(n,0)$, $Q=(x,y)$ and $R=(u,v)$.
Put $q=DQ$ and $r=DR$. Then $QN^2=q^2-2nx+n^2$ and
$RM^2=r^2+2mu+m^2$. Substituting and multiplying by $2mn(m+n)$, we get
$$
2(mq-nr)^2+mn\big((m-n)^2+(2(x-u)-m-n)^2+4(y-v)^2\big)=0.
$$
It follows that $m=n$, $q=r$, $x-u=m$ and $y=v$. Therefore $x=-u$
and $QR\parallel BC$.

Write $B=(-b,0)$ and $C=(c,0)$. Since $AQ\parallel DC$ and
$AR\parallel DB$, similar triangles give
$$
AQ=c\frac{AE}{CE},\qquad AR=b\frac{AF}{FB}.
$$
These are equal by Ceva's theorem. Hence $A$ is the midpoint of $QR$,
so its abscissa is zero, as desired. $\square$

## Formalization

Write $A=(a,h)$ with $h>0$ and let $P=tA$, $E=eA+(1-e)C$ and
$F=fA+(1-f)B$. We derive the Ceva identity from the collinearities
$B,P,E$ and $C,P,F$.
-/

namespace Bariz.Turkey.MO2014.P3

@[expose] public def Equality (x y u v q r m n : ℝ) : Prop :=
  ((x - n) ^ 2 + y ^ 2) / n + ((u + m) ^ 2 + v ^ 2) / m =
    ((q + r) ^ 2 - 2 * ((x - u) ^ 2 + (y - v) ^ 2) + 2 * m * n) / (m + n)

variable {a b c e f t h x y u v q r m n : ℝ}

private lemma symmetry (hm : 0 < m) (hn : 0 < n)
    (dq : q ^ 2 = x ^ 2 + y ^ 2) (dr : r ^ 2 = u ^ 2 + v ^ 2)
    (eq : Equality x y u v q r m n) : y = v ∧ x ≠ u ∧ x + u = 0 := by
  have mn := mul_pos hm hn
  have sum : 2 * (m * q - n * r) ^ 2 +
      m * n * ((m - n) ^ 2 + (2 * (x - u) - m - n) ^ 2 + 4 * (y - v) ^ 2) = 0 := by
    unfold Equality at eq
    field_simp at eq
    linear_combination 2 * eq + 2 * m * (m + n) * dq + 2 * n * (m + n) * dr
  have both := (add_eq_zero_iff_of_nonneg
    (by positivity) (by positivity)).mp sum
  have s := (mul_eq_zero.mp both.2).resolve_left mn.ne'
  have meq : m = n := by nlinarith [sq_nonneg (2 * (x - u) - m - n), sq_nonneg (y - v)]
  have yv : y = v := by nlinarith [sq_nonneg (2 * (x - u) - m - n)]
  have dif : 2 * (x - u) = m + n := by nlinarith [sq_nonneg (m - n), sq_nonneg (y - v)]
  have mq : m * q = n * r := by nlinarith [both.1]
  subst n v
  have qr := mul_left_cancel₀ hm.ne' mq
  refine ⟨rfl, by linarith, mul_left_cancel₀ (show x - u ≠ 0 by linarith) ?_⟩
  rw [qr] at dq
  nlinarith

public structure Configuration (a b c e f t h x y u v : ℝ) : Prop where
  he : 0 < e
  hf : 0 < f
  height : 0 < h
  line : (x - u) * (h - v) = (y - v) * (a - u)
  ht : t ≠ 1
  be : b * (e - t) = t * (1 - e) * c
  cf : c * (f - t) = t * (1 - f) * b
  de : y * (e * a + (1 - e) * c) = x * e * h
  df : v * (f * a - (1 - f) * b) = u * f * h

/-- The abscissa of A vanishes. -/
public theorem solution (hm : 0 < m) (hn : 0 < n)
    (dq : q ^ 2 = x ^ 2 + y ^ 2) (dr : r ^ 2 = u ^ 2 + v ^ 2)
    (eq : Equality x y u v q r m n) (p : Configuration a b c e f t h x y u v) :
    a = 0 := by
  obtain ⟨rfl, ne, xu⟩ := symmetry hm hn dq dr eq
  have hy : h = y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination p.line
  have pos : 0 < y := hy ▸ p.height
  have ceva : b * e * (1 - f) = c * f * (1 - e) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm p.ht))
    linear_combination (1 - f) * p.be - (1 - e) * p.cf
  apply mul_left_cancel₀ (show 2 * e * f * y ≠ 0 from
    (mul_pos (mul_pos (mul_pos two_pos p.he) p.hf) pos).ne')
  linear_combination f * p.de + e * p.df + y * ceva + (e * f * h) * xu

end Bariz.Turkey.MO2014.P3
