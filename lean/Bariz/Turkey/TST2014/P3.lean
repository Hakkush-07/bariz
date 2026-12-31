module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2014, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580325p3426181)

## Restatement

In a triangle $ABC$ with $AC>AB$, let $I,O,J_A$ be the incenter,
circumcenter and $A$-excenter, with corresponding radii $r,R,r_a$.
The incircle touches $BC$ at $D$. A point $E$ on the open segment
$BD$ satisfies $[IEJ_A]=2[IEO]$, where brackets denote area. Prove that
$$
ED=AC-AB\quad\Longleftrightarrow\quad R=2r+r_a.
$$

## Solution

Put $u=BD$, $v=DC$, $h=v-u=AC-AB$ and $e=ED$. Take $D$ as the origin
and $C$ on the positive horizontal axis. The point of contact of the
$A$-excircle with $BC$ is the reflection of $D$ in the midpoint of $BC$.
Thus $E=(-e,0)$, $I=(0,r)$, $J_A=(h,-r_a)$ and $O=(h/2,m)$.

We first show that $2m=2R+r-r_a$. Write $a=BC$, $b=CA$, $c=AB$,
$s=(a+b+c)/2$ and $\Delta=[ABC]$. Since $m=R\cos A$, the cosine law
and $4R\Delta=abc$ give
$$
2\Delta(R-m)=\frac a4\big(a^2-(b-c)^2\big)=auv.
$$
Also $BI\perp BJ_A$ gives $uv=rr_a$, and
$\Delta=rs=r_a(s-a)$. Hence $auv=\Delta(r_a-r)$, as claimed.

Computing twice the areas by determinants, the given relation reads
$$
e(r+r_a)+rh=|e(2R-r-r_a)-rh|.
$$
The expression in absolute value is $2eR$ minus the left side, so
it cannot be the negative of the left side. Consequently
$$
e(R-r-r_a)=rh.
$$
As $e,h>0$, this gives $e=h$ if and only if $R=2r+r_a$. $\square$
-/

namespace Bariz.Turkey.TST2014.P3

/-- The signed height m of the circumcenter above BC. -/
private lemma height {u v s r t R m Δ : ℝ} (hΔ : 0 < Δ)
    (inner : Δ = r * s) (outer : Δ = t * (s - (u + v))) (right : u * v = r * t)
    (circum : 4 * Δ * R = (u + v) * (s - u) * (s - v))
    (cosine : 8 * Δ * m = (u + v) * ((s - u) ^ 2 + (s - v) ^ 2 - (u + v) ^ 2)) :
    2 * m = 2 * R + r - t := by
  apply mul_left_cancel₀ hΔ.ne'
  linear_combination cosine / 4 - circum / 2 - (u + v) * right + t * inner - r * outer

/-- Here t is the exradius, Δ the area and e the length ED.
The area hypothesis uses the absolute values of both determinants. -/
public theorem solution {u v e s r t R m Δ : ℝ}
    (hv : u < v) (he : 0 < e) (hr : 0 < r) (ht : 0 < t) (hR : 0 < R) (hΔ : 0 < Δ)
    (inner : Δ = r * s) (outer : Δ = t * (s - (u + v))) (right : u * v = r * t)
    (circum : 4 * Δ * R = (u + v) * (s - u) * (s - v))
    (cosine : 8 * Δ * m = (u + v) * ((s - u) ^ 2 + (s - v) ^ 2 - (u + v) ^ 2))
    (areas : |e * (-t) - r * (v - u + e)| = 2 * |e * m - r * ((v - u) / 2 + e)|) :
    e = v - u ↔ R = 2 * r + t := by
  have hm := height hΔ inner outer right circum cosine
  have h : 0 < v - u := sub_pos.mpr hv
  rw [abs_of_neg (by have := mul_pos hr (add_pos h he); nlinarith),
    show ∀ z : ℝ, 2 * |z| = |2 * z| by
      intro z
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]] at areas
  have eq : e * (R - r - t) = r * (v - u) := by
    rcases le_or_gt 0 (2 * (e * m - r * ((v - u) / 2 + e))) with ha | ha
    · rw [abs_of_nonneg ha] at areas
      linear_combination (-e * hm - areas) / 2
    · rw [abs_of_neg ha] at areas
      nlinarith [mul_pos he hR]
  constructor
  · intro left
    rw [left] at eq
    apply mul_left_cancel₀ h.ne'
    linear_combination eq
  · intro right
    apply mul_left_cancel₀ hr.ne'
    linear_combination eq - e * right

end Bariz.Turkey.TST2014.P3
