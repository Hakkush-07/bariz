module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2006, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h87122p508184)

## Restatement

Find the greatest possible area of a heptagon inscribed in a unit
circle if two of its diagonals intersect at right angles.

## Solution

Write $x_1,\ldots,x_7$ for the angles at the center corresponding
to consecutive sides. The endpoints of the two perpendicular
diagonals divide the circle into four arcs. By the intersecting chords
theorem, opposite arcs have total measure $\pi$. Thus the seven gaps
fall into two groups, each of sum $\pi$. Let the smaller group have
$m\le3$ terms. The area is $\tfrac12\sum\sin x_i$.

Put $a=\pi/3$, $b=\pi/4$ and $f(t)=\sin t-t\cos t$.
The tangent bound $\sin x\le f(t)+x\cos t$ follows from concavity
on $[0,\pi]$. Apply it with $t=a$ in the smaller group and $t=b$
in the other group. Since $f$ is increasing, we get
$$
\begin{aligned}
\sum\sin x_i&\le mf(a)+(7-m)f(b)+\pi(\cos a+\cos b)\\
&\le 3\sin a+4\sin b.
\end{aligned}
$$
Take the gaps in order $a,b,b,a,a,b,b$. The diagonals from the
first vertex to the fourth and from the second to the sixth are
perpendicular. Thus the maximum area is $3\sqrt3/4+\sqrt2$.
$\square$
-/

namespace Bariz.Turkey.TST2006.P1

open Real Finset

private lemma tangent {a x : ℝ} (ha : a ∈ Set.Icc 0 π) (hx : x ∈ Set.Icc 0 π) :
    sin x ≤ sin a + cos a * (x - a) := by
  rcases lt_trichotomy a x with h | h | h
  · obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun t _ => hasDerivAt_sin t)
    have le := cos_le_cos_of_nonneg_of_le_pi ha.1 (hu.2.le.trans hx.2) hu.1.le
    rw [e, div_le_iff₀ (sub_pos.mpr h)] at le
    linarith
  · rw [h]
    simp
  · obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun t _ => hasDerivAt_sin t)
    have le := cos_le_cos_of_nonneg_of_le_pi (hx.1.trans hu.1.le) ha.2 hu.2.le
    rw [e, le_div_iff₀ (sub_pos.mpr h)] at le
    linarith

public abbrev Gaps := Fin 7 → ℝ

/-- Alternating arcs cut out by the chords 0q and pr. -/
@[expose] public def sectors (p q r : ℕ) :=
  univ.filter fun i : Fin 7 => i.val < p ∨ (q ≤ i.val ∧ i.val < r)

@[expose] public def Heptagon (x : Gaps) :=
  (∀ i, 0 < x i) ∧ ∑ i, x i = 2 * π ∧
    ∃ p q r, 0 < p ∧ p < q ∧ q < r ∧ r < 7 ∧ ∑ i ∈ sectors p q r, x i = π

@[expose] public noncomputable def area (x : Gaps) := (∑ i, sin (x i)) / 2

private lemma bound {x : Gaps} (pos : ∀ i, 0 < x i) (S : Finset (Fin 7))
    (sum : ∑ i ∈ S, x i = π) {a : ℝ} (ha : a ∈ Set.Icc 0 π) :
    ∑ i ∈ S, sin (x i) ≤ #S * (sin a - a * cos a) + π * cos a := by
  calc
    _ ≤ ∑ i ∈ S, ((sin a - a * cos a) + x i * cos a) := by
      apply sum_le_sum
      intro i hi
      have hx := single_le_sum (f := x) (fun j _ => (pos j).le) hi
      have t := tangent ha (x := x i) ⟨(pos i).le, hx.trans_eq sum⟩
      linarith
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum]

private lemma best {x : Gaps} (pos : ∀ i, 0 < x i) (S T : Finset (Fin 7))
    (hs : ∑ i ∈ S, x i = π) (ht : ∑ i ∈ T, x i = π)
    (small : #S ≤ 3) (total : #S + #T = 7) :
    ∑ i ∈ S, sin (x i) + ∑ i ∈ T, sin (x i) ≤ 3 * sin (π / 3) + 4 * sin (π / 4) := by
  have a : π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [pi_pos]⟩
  have b : π / 4 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [pi_pos]⟩
  have inc : sin (π / 4) - π / 4 * cos (π / 4) ≤ sin (π / 3) - π / 3 * cos (π / 3) := by
    have c := cos_le_cos_of_nonneg_of_le_pi b.1 a.2 (by linarith [pi_pos])
    linarith only [tangent a b, mul_le_mul_of_nonneg_left c b.1]
  have sm : (#S : ℝ) ≤ 3 := by exact_mod_cast small
  have add : (#S : ℝ) + #T = 7 := by exact_mod_cast total
  have le := mul_le_mul_of_nonneg_left inc (sub_nonneg.mpr sm)
  linear_combination bound pos S hs a + bound pos T ht b + le +
    (sin (π / 4) - π / 4 * cos (π / 4)) * add

private lemma upper {x : Gaps} (valid : Heptagon x) :
    area x ≤ 3 * √3 / 4 + √2 := by
  obtain ⟨pos, sum, p, q, r, _, _, _, _, hs⟩ := valid
  let S := sectors p q r
  have ht : ∑ i ∈ Sᶜ, x i = π := by
    have e := sum_add_sum_compl S x
    change ∑ i ∈ S, x i = π at hs
    linarith
  have total : #S + #Sᶜ = 7 := by
    rw [card_add_card_compl, Fintype.card_fin]
  unfold area
  rw [← sum_add_sum_compl S, ← show sin (π / 3) * 2 = √3 by rw [sin_pi_div_three]; ring,
    ← show sin (π / 4) * 2 = √2 by rw [sin_pi_div_four]; ring]
  rcases le_or_gt #S 3 with h | h
  · linarith only [best pos S Sᶜ hs ht h total]
  · linarith only [best pos Sᶜ S ht hs (by omega) (by omega)]

public theorem solution :
    IsGreatest {h | ∃ x : Gaps, Heptagon x ∧ h = area x} (3 * √3 / 4 + √2) := by
  constructor
  · let S := sectors 1 3 5
    let x := fun i => if i ∈ S then π / 3 else π / 4
    have cs : S.card = 3 := by decide
    have ct : Sᶜ.card = 4 := by rw [card_compl, cs, Fintype.card_fin]
    have left (f : ℝ → ℝ) : ∑ i ∈ S, f (x i) = 3 * f (π / 3) := by
      have e := sum_congr (s₁ := S) rfl (fun i hi => congrArg f (show x i = π / 3 from
        ite_eq_left hi))
      simpa [sum_const, cs] using e
    have right (f : ℝ → ℝ) : ∑ i ∈ Sᶜ, f (x i) = 4 * f (π / 4) := by
      have e := sum_congr (s₁ := Sᶜ) rfl (fun i hi => congrArg f (show x i = π / 4 from
        ite_eq_right (mem_compl.mp hi)))
      simpa [sum_const, ct] using e
    have l : ∑ i ∈ S, x i = π := (left id).trans (by dsimp; ring)
    have r : ∑ i ∈ Sᶜ, x i = π := (right id).trans (by dsimp; ring)
    refine ⟨x, ⟨?_, ?_, 1, 3, 5, by decide, by decide, by decide, by decide, l⟩, ?_⟩
    · intro i
      unfold x
      split <;> positivity
    · rw [← sum_add_sum_compl S x, l, r, two_mul]
    · unfold area
      rw [← sum_add_sum_compl S, left, right, sin_pi_div_three, sin_pi_div_four]
      ring
  · rintro _ ⟨x, hx, rfl⟩
    exact upper hx


end Bariz.Turkey.TST2006.P1
