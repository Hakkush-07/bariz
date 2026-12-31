module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2018, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2043702p14471808)

## Restatement

Let $a,b,c$ be distinct real numbers and let $x$ be real. If three of the six numbers
$$
\begin{gathered}
ax^2+bx+c,\quad ax^2+cx+b,\quad bx^2+cx+a,\\
bx^2+ax+c,\quad cx^2+ax+b,\quad cx^2+bx+a
\end{gathered}
$$
are equal, prove that $x=1$.

## Solution

Suppose $x\ne1$. Write each expression as
$$
ux^2+vx+w=(a+b+c)x+(x-1)(ux-w).
$$
Hence three of the numbers $ux-w$ are equal. Their leading coefficients
$u$ must be distinct. Also $x\ne0$, since each constant term occurs only
twice. Thus the three constant terms $w$ are distinct too.

Since $u\ne w$, the correspondence $u\mapsto w$ is a cycle of length three.
Relabeling if necessary, we obtain
$$
ax-b=bx-c=cx-a.
$$
Thus $(a-b)x=b-c$ and $(b-c)x=c-a$, giving
$(a-b)(x^2+x+1)=0$. This is impossible.
$\square$
-/

namespace Bariz.Turkey.JTST2018.P1

private lemma group {u v w x t s : ℝ} (hvw : v ≠ w) (hx : x ≠ 1) (hs : s = u + v + w) :
    [u * x ^ 2 + v * x + w, u * x ^ 2 + w * x + v].count t ≤ 1 ∧
    (0 < [u * x ^ 2 + v * x + w, u * x ^ 2 + w * x + v].count t →
      u * x - w = (t - s * x) / (x - 1) ∨ u * x - v = (t - s * x) / (x - 1)) := by
  subst s
  have hne : u * x ^ 2 + v * x + w ≠ u * x ^ 2 + w * x + v := by
    intro eq
    apply mul_ne_zero (sub_ne_zero.mpr hvw) (sub_ne_zero.mpr hx)
    linarith
  constructor
  · by_cases h : u * x ^ 2 + v * x + w = t
    · subst t
      simp [hne.symm]
    · by_cases h' : u * x ^ 2 + w * x + v = t <;> simp [h, h']
  · intro h
    have hm := List.count_pos_iff.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h' | h'
    · left
      apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
      linarith
    · right
      apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
      linarith

private lemma cycle {a b c x t : ℝ} (hab : a ≠ b)
    (ha : a * x - b = t) (hb : b * x - c = t) (hc : c * x - a = t) : False := by
  have hpos : 0 < x ^ 2 + x + 1 := by linarith [sq_nonneg (x + 1 / 2)]
  apply mul_ne_zero (sub_ne_zero.mpr hab) hpos.ne'
  linear_combination (x + 1) * (ha - hb) + hb - hc

public theorem solution {a b c x t : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : 3 ≤ [a * x ^ 2 + b * x + c, a * x ^ 2 + c * x + b,
      b * x ^ 2 + c * x + a, b * x ^ 2 + a * x + c,
      c * x ^ 2 + a * x + b, c * x ^ 2 + b * x + a].count t) : x = 1 := by
  by_contra hx
  let s := a + b + c
  obtain ⟨na, ha⟩ := group (u := a) (t := t) (s := s) hbc hx rfl
  obtain ⟨nb, hb⟩ := group (u := b) (t := t) (s := s) hac.symm hx (by unfold s; ring)
  obtain ⟨nc, hc⟩ := group (u := c) (t := t) (s := s) hab hx (by unfold s; ring)
  change 3 ≤ ([_, _] ++ [_, _] ++ [_, _]).count t at h
  rw [List.count_append, List.count_append] at h
  specialize ha (by omega)
  specialize hb (by omega)
  specialize hc (by omega)
  have hx₀ : x ≠ 0 := by
    intro hzero
    simp only [hzero, mul_zero, zero_sub] at ha hb hc
    grind
  have unique {u v w : ℝ} (he : u * x - w = v * x - w) : u = v :=
    mul_right_cancel₀ hx₀ (sub_left_inj.mp he)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact cycle hac ha hc hb
  · exact hbc (unique (hb.trans hc.symm))
  · exact hab (unique (ha.trans hb.symm))
  · exact hab (unique (ha.trans hb.symm))
  · exact hac (unique (ha.trans hc.symm))
  · exact hbc (unique (hb.trans hc.symm))
  · exact hac (unique (ha.trans hc.symm))
  · exact cycle hab ha hb hc

end Bariz.Turkey.JTST2018.P1
