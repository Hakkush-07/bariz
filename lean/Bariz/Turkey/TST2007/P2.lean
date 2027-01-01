module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2007, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h143103p810849)

## Restatement

Let $A,B$ be distinct points of a circle $\omega$. A point $P$ varies
on $\omega$ away from $A,B$. On the ray opposite to the internal
bisector of $\angle APB$, choose $M$ such that $PM=PA+PB$.
Find the locus of $M$.

## Solution

For each of the two open arcs $AB$, let $N$ be the midpoint of the
other arc. Take the image of the chosen arc under the homothety
centered at $N$ with ratio $1+AB/AN$. The union of the two images
is the required locus.

Indeed the internal bisector ray goes through $N$. By Ptolemy's theorem,
$$
PN\cdot AB=PA\cdot BN+PB\cdot AN=(PA+PB)AN.
$$
Thus $PM/PN=AB/AN$. Since $P$ lies between $N$ and $M$, we have
$\overrightarrow{NM}=(1+AB/AN)\overrightarrow{NP}$. Conversely every
point of this image satisfies the required conditions. $\square$

## Formalization

We prove the result for either source arc by taking $A=(-1,0)$,
$B=(1,0)$ and $N=(0,h)$ with $h>0$ after orienting the axes.
Thus $P=(x,-ht)$ with $t>0$, and $r=AN$. The positive parameter
$d$ measures distance along the opposite ray in units of $PN$.
-/

namespace Bariz.Turkey.TST2007.P2

public abbrev Point := ℝ × ℝ

@[expose] public def Arc (h x t : ℝ) : Prop :=
  0 < t ∧ x ^ 2 + (h * t) ^ 2 = 1 + (1 - h ^ 2) * t

@[expose] public def Image (h x t d : ℝ) : Point :=
  ((1 + d) * x, h + (1 + d) * (-h * t - h))

@[expose] public def Outside (h : ℝ) (M : Point) : Prop :=
  0 < h * (M.1 ^ 2 + M.2 ^ 2 - 1) - (h ^ 2 - 1) * M.2

@[expose] public def Locus (h : ℝ) : Set Point :=
  {M | ∃ x t d a b : ℝ, Arc h x t ∧ 0 < d ∧ 0 < a ∧ 0 < b ∧
    a ^ 2 = (x + 1) ^ 2 + (h * t) ^ 2 ∧ b ^ 2 = (x - 1) ^ 2 + (h * t) ^ 2 ∧
    d ^ 2 * (x ^ 2 + (h + h * t) ^ 2) = (a + b) ^ 2 ∧
    M = Image h x t d ∧ Outside h M}

private lemma lengths {h x t a b : ℝ} (p : Arc h x t) (ha : 0 < a) (hb : 0 < b)
    (ap : a ^ 2 = (x + 1) ^ 2 + (h * t) ^ 2)
    (bp : b ^ 2 = (x - 1) ^ 2 + (h * t) ^ 2) :
    (a + b) ^ 2 = 4 * (1 + t) := by
  obtain ⟨ht, eq⟩ := p
  have prod : a * b = (1 + h ^ 2) * t := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    have left : a ^ 2 = 2 + (1 - h ^ 2) * t + 2 * x := by linarith
    have right : b ^ 2 = 2 + (1 - h ^ 2) * t - 2 * x := by linarith
    rw [mul_pow, left, right]
    linear_combination -4 * eq
  linarith

private lemma exterior {h x t d : ℝ} (hh : 0 < h) (p : Arc h x t) (hd : 0 < d) :
    Outside h (Image h x t d) := by
  obtain ⟨ht, eq⟩ := p
  have id : h * ((1 + d) * x * ((1 + d) * x) +
      (h + (1 + d) * (-h * t - h)) ^ 2 - 1) -
      (h ^ 2 - 1) * (h + (1 + d) * (-h * t - h)) =
      h * d * (1 + h ^ 2) * (1 + t) * (d + 1) := by
    linear_combination h * (1 + d) ^ 2 * eq
  simp only [Outside, Image, sq ((1 + d) * x), id]
  positivity

public theorem solution {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (radius : r ^ 2 = 1 + h ^ 2) :
    Locus h = {M | ∃ x t, Arc h x t ∧ M = Image h x t (2 / r)} := by
  have dist {x t} (p : Arc h x t) : x ^ 2 + (h + h * t) ^ 2 = r ^ 2 * (1 + t) := by
    rw [radius]
    linear_combination p.2
  ext M
  constructor
  · rintro ⟨x, t, d, a, b, p, hd, ha, hb, ap, bp, len, rfl, _⟩
    rw [dist p, lengths p ha hb ap bp, ← mul_assoc] at len
    have ht := p.1
    have ratio : d = 2 / r := by
      apply (eq_div_iff hr.ne').mpr
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact mul_right_cancel₀ (by positivity : 1 + t ≠ 0) len
    subst d
    exact ⟨x, t, p, rfl⟩
  · rintro ⟨x, t, p, rfl⟩
    have ht := p.1
    have pos : 0 < (x + 1) ^ 2 + (h * t) ^ 2 := by positivity
    have pos' : 0 < (x - 1) ^ 2 + (h * t) ^ 2 := by positivity
    have hd : 0 < 2 / r := by positivity
    have a := Real.sqrt_pos.mpr pos
    have b := Real.sqrt_pos.mpr pos'
    have ap := Real.sq_sqrt pos.le
    have bp := Real.sq_sqrt pos'.le
    refine ⟨x, t, 2 / r, _, _, p, hd, a, b, ap, bp, ?_, rfl, ?_⟩
    · rw [dist p, lengths p a b ap bp]
      field_simp
      ring
    · exact exterior hh p hd

end Bariz.Turkey.TST2007.P2
