module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2006, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h127267p722406)

## Restatement

Points $P,Q$ in the interior of side $AB$ of a convex quadrilateral
$ABCD$ satisfy $AP=BQ$. The circumcircles of $APD$ and $BQD$ meet
again at $K$, and those of $APC$ and $BQC$ meet again at $L$.
Prove that $D,C,K,L$ lie on a circle.

## Solution

Let $M$ be the midpoint of $AB$. Since $P,Q$ are symmetric about $M$,
the four circles give $M$ the same power, namely the directed product
$\overline{MA}\cdot\overline{MP}=\overline{MB}\cdot\overline{MQ}$.
Thus $M$ is on both radical axes $DK$ and $CL$. Moreover,
$$
\overline{MD}\cdot\overline{MK}
=\overline{MC}\cdot\overline{ML},
$$
so $D,C,K,L$ are concyclic. $\square$

## Formalization

Set $A=(-1,0)$, $B=(1,0)$, $P=(p,0)$ and $Q=(-p,0)$.
Each of the four circles has constant term $-p$. We find the circle
with this term through $C,D$ and verify that it also contains $K,L$.
-/

namespace Bariz.Turkey.MO2006.P1

@[expose] public def On (p u v : ℝ) (X : ℝ × ℝ) : Prop :=
  X.1 ^ 2 + X.2 ^ 2 + u * X.1 + v * X.2 - p = 0

@[expose] public def Pair (p : ℝ) (D K : ℝ × ℝ) : Prop :=
  ∃ a b, On p (1 - p) a D ∧ On p (1 - p) a K ∧
    On p (p - 1) b D ∧ On p (p - 1) b K

private lemma through {p u v : ℝ} {D K : ℝ × ℝ} (hp : p < 1) (hd : D.2 ≠ 0)
    (pair : Pair p D K) (h : On p u v D) : On p u v K := by
  obtain ⟨a, b, ad, ak, bd, bk⟩ := pair
  unfold On at *
  have col : K.1 * D.2 = D.1 * K.2 := by
    apply mul_left_cancel₀ (show 2 * (1 - p) ≠ 0 by linarith)
    linear_combination D.2 * (ak - bk) - K.2 * (ad - bd)
  apply mul_left_cancel₀ hd
  linear_combination D.2 * ak + K.2 * (h - ad) + (u - (1 - p)) * col

public theorem solution {p : ℝ} {C D K L : ℝ × ℝ} (hp : p < 1)
    (hc : C.2 ≠ 0) (hd : D.2 ≠ 0) (convex : C.1 * D.2 - D.1 * C.2 ≠ 0)
    (dk : Pair p D K) (cl : Pair p C L) :
    ∃ u v, On p u v C ∧ On p u v D ∧ On p u v K ∧ On p u v L := by
  let f := fun X : ℝ × ℝ => p - X.1 ^ 2 - X.2 ^ 2
  let t := C.1 * D.2 - D.1 * C.2
  let u := (f C * D.2 - f D * C.2) / t
  let v := (f D * C.1 - f C * D.1) / t
  have ht : t ≠ 0 := convex
  have hu : u * t = _ := div_mul_cancel₀ (f C * D.2 - f D * C.2) ht
  have hv : v * t = _ := div_mul_cancel₀ (f D * C.1 - f C * D.1) ht
  have c : On p u v C := by
    unfold On
    apply mul_right_cancel₀ ht
    unfold f at hu hv
    unfold t at hu hv ⊢
    linear_combination C.1 * hu + C.2 * hv
  have d : On p u v D := by
    unfold On
    apply mul_right_cancel₀ ht
    unfold f at hu hv
    unfold t at hu hv ⊢
    linear_combination D.1 * hu + D.2 * hv
  exact ⟨u, v, c, d, through hp hd dk d, through hp hc cl c⟩

end Bariz.Turkey.MO2006.P1
