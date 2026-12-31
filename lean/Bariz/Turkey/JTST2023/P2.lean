module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2023, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063101p27627646)

## Restatement

Let $ABC$ be an acute triangle. Points $K,L$ lie in the interiors of
$AC,BC$, respectively, and $\angle AKB=\angle ALB$. Let $P=AL\cap BK$
and let $Q$ be the midpoint of $KL$. The lines $AL,BK$ meet $(ABC)$
again at $T,S$, respectively. Prove that $TK,SL,PQ$ are concurrent.

## Solution

Since $A,B,L,K$ are concyclic, the power of $P$ gives
$$
PA\cdot PL=PB\cdot PK.
$$
On the other hand, $PA\cdot PT=PB\cdot PS$ by the power of $P$ with
respect to $(ABC)$. Hence
$$
\frac{PS}{PK}=\frac{PT}{PL}=r
$$
and $KL\parallel ST$.

Take $P$ as origin and $\overrightarrow{PK},\overrightarrow{PL}$ as basis.
Then $K=(1,0)$, $L=(0,1)$, $S=(r,0)$, $T=(0,r)$ and $Q=(1/2,1/2)$.
The three lines have equations
$$
rx+y=r,\qquad x+ry=r,\qquad x=y.
$$
They all pass through $(r/(1+r),r/(1+r))$. $\square$
-/

namespace Bariz.Turkey.JTST2023.P2

/-- The squared norm in the basis PK, PL is ux²+2wxy+vy².
Only the restrictions of (ABC) to the axes are needed. -/
@[expose] public def onAxis (u p c x : ℝ) : Prop := u * x ^ 2 = p * x + c

/-- P is the origin. Write A=(0,−a), B=(−b,0), S=(s,0), T=(0,t).
The angle condition uses cotangents (dot products divided by absolute
determinants), with d the area of the parallelogram on PK and PL. -/
public structure Figure (a b s t u v w d p q c : ℝ) : Prop where
  order : 0 < a ∧ 0 < b ∧ 0 < s ∧ 0 < t
  metric : 0 < u ∧ 0 < d
  angle : ((1 + b) * (u + a * w)) / ((1 + b) * a * d) =
    ((1 + a) * (v + b * w)) / ((1 + a) * b * d)
  first : onAxis u p c (-b) ∧ onAxis u p c s
  second : onAxis v q c (-a) ∧ onAxis v q c t

private lemma power {a s u p c : ℝ} (ha : 0 < a) (hs : 0 < s)
    (h : onAxis u p c (-a) ∧ onAxis u p c s) : a * s * u = c := by
  obtain ⟨e, f⟩ := h
  unfold onAxis at e f
  apply mul_left_cancel₀ (add_pos ha hs).ne'
  linear_combination s * e + a * f

/-- The equations of TK, SL and PQ have a common solution. -/
public theorem solution {a b s t u v w d p q c : ℝ} (f : Figure a b s t u v w d p q c) :
    ∃ x y : ℝ, t * x + y = t ∧ x + s * y = s ∧ x = y := by
  obtain ⟨ha, hb, hs, ht⟩ := f.order
  obtain ⟨hu, hd⟩ := f.metric
  have cot := (div_eq_div_iff (by positivity) (by positivity)).mp f.angle
  have cyclic : b * u = a * v := by
    apply mul_left_cancel₀ (show (1 + a) * (1 + b) * d ≠ 0 by positivity)
    linear_combination cot
  have parallel : s = t := by
    apply mul_left_cancel₀ (mul_pos hb hu).ne'
    linear_combination power hb hs f.first - power ha ht f.second - t * cyclic
  let x := s / (1 + s)
  have hx : (1 + s) * x = s := mul_div_cancel₀ _ (by positivity)
  rw [← parallel]
  exact ⟨x, x, by linear_combination hx, by linear_combination hx, rfl⟩

end Bariz.Turkey.JTST2023.P2
