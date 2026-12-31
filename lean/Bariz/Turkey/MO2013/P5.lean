module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 2013, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564744p3301778)

## Restatement

Find the largest real number $M$ such that
$$
a^3+b^3+c^3-3abc\ge M(ab^2+bc^2+ca^2-3abc)
$$
for all positive real numbers $a,b,c$.

## Solution

**Answer.** $\dfrac32\sqrt[3]2$.

Put $t=\sqrt[3]2$. By cyclic symmetry we may assume that $a$ is the smallest
of the three numbers. Write $b=a+x$, $c=a+y$ and $D=x^2-xy+y^2$. Our
inequality becomes
$$
3aD+x^3+y^3\ge M(aD+xy^2).
$$
Since $D\ge0$ and $t<2$, it suffices to observe that
$$
x^3+y^3-\frac32txy^2=(y-tx)^2\left(y+\frac{tx}2\right)\ge0.
$$

Conversely, taking $x=1$, $y=t$ and letting $a$ tend to $0$ from above gives
$3\ge Mt^2$. Hence $M\le 3t/2$. $\square$
-/

namespace Bariz.Turkey.MO2013.P5

@[expose] public def Works (M : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    M * (a * b ^ 2 + b * c ^ 2 + c * a ^ 2 - 3 * a * b * c) ≤
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c

variable {t : ℝ}

private lemma smallest (ht : 0 < t) (cube : t ^ 3 = 2) {a b c : ℝ}
    (ha : 0 < a) (ab : a ≤ b) (ac : a ≤ c) :
    (3 * t / 2) * (a * b ^ 2 + b * c ^ 2 + c * a ^ 2 - 3 * a * b * c) ≤
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
  obtain ⟨x, rfl⟩ := exists_add_of_le ab
  obtain ⟨y, rfl⟩ := exists_add_of_le ac
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have small : t ≤ 2 := by
    by_contra! big
    linarith [pow_lt_pow_left₀ big (by norm_num) (by decide : 3 ≠ 0)]
  have d : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
    linarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  have first := mul_nonneg (sub_nonneg.mpr small) (mul_nonneg ha.le d)
  have last : 0 ≤ (y - t * x) ^ 2 * (y + t * x / 2) := by positivity
  linarith only [first, last, congrArg (· * x ^ 3) cube]

private lemma sharp (ht : 0 < t) (cube : t ^ 3 = 2) {M : ℝ} (h : Works M) :
    M ≤ 3 * t / 2 := by
  by_contra! big
  have pos : 0 < M := by linarith
  have gap : 0 < M * t ^ 2 - 3 := by
    linarith [mul_lt_mul_of_pos_right big (sq_pos_of_pos ht)]
  let D := 1 - t + t ^ 2
  have d : 0 < D := by unfold D; nlinarith [sq_nonneg (t - 1)]
  let a := (M * t ^ 2 - 3) / (6 * D)
  have ha : 0 < a := by unfold a; positivity
  have e : a * (6 * D) = M * t ^ 2 - 3 := div_mul_cancel₀ _ (by positivity)
  have test := h a (a + 1) (a + t) ha (by positivity) (by positivity)
  have p := mul_pos pos (mul_pos ha d)
  unfold D at p e
  linarith only [test, cube, gap, p, e]

public theorem solution :
    let M := 3 * (2 : ℝ) ^ (1 / 3 : ℝ) / 2
    Works M ∧ ∀ k : ℝ, Works k → k ≤ M := by
  let t := (2 : ℝ) ^ (1 / 3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have cube : t ^ 3 = 2 := by
    unfold t
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  refine ⟨?_, fun _ h => sharp ht cube h⟩
  intro a b c ha hb hc
  rcases le_total a b with ab | ba
  · rcases le_total a c with ac | ca
    · exact smallest ht cube ha ab ac
    · linarith only [smallest ht cube hc ca (ca.trans ab)]
  · rcases le_total b c with bc | cb
    · linarith only [smallest ht cube hb bc ba]
    · linarith only [smallest ht cube hc (cb.trans ba) cb]

end Bariz.Turkey.MO2013.P5
