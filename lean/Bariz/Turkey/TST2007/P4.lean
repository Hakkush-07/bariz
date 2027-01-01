module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2007, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h143090p810795)

## Restatement

Let $ABC$ be an acute triangle. Extend $CB$ beyond $B$ to $A_1$,
$AC$ beyond $C$ to $B_1$, and $BA$ beyond $A$ to $C_1$.
Suppose $\triangle A_1B_1C_1\sim\triangle ABC$
in the stated order. Prove that the orthocenter of $A_1B_1C_1$
coincides with the circumcenter of $ABC$.

## Solution

Take the circumcircle of $ABC$ as the unit circle in the complex plane.
The points $B,C,A$ lie on the segments $CA_1,AB_1,BC_1$, respectively.
Thus $A_1,B_1,C_1$ occur in the same orientation as $A,B,C$.
Indeed, replacing $B$ by $A_1$ in $BCA$ preserves orientation.
Replacing $C$ by $B_1$ in $A_1CA$ does too. Finally $B$ lies on
$A_1C$, on the same side of $A_1B_1$ as $A$, so extending $BA$
beyond $A$ to $C_1$ keeps this orientation.

The similarity is therefore direct, say $z\mapsto uz+v$. The orthocenter of $ABC$ is
$a+b+c$, since $(b+c)\perp(b-c)$ and similarly for the other altitudes.

The equation of $BC$ is $z+bc\bar z=b+c$. Substituting the three
images into their respective side equations gives
$$
ua+v+bc(\bar u\bar a+\bar v)=b+c
$$
and its cyclic analogues. Subtract the second equation from the first
and divide by $a-b$, using $a\bar a=b\bar b=1$. This gives
$$
u+1=c\big(\bar u(\bar a+\bar b)+\bar v\big).
$$
Interchanging $b$ and $c$ gives another expression for $u+1$.
Subtracting the two and dividing by $c-b$, we get
$\bar u(\bar a+\bar b+\bar c)+\bar v=0$. Hence $u(a+b+c)+v=0$,
as desired. $\square$
-/

namespace Bariz.Turkey.TST2007.P4

open ComplexConjugate

/-- Incidence of the image of a with chord bc. -/
@[expose] public def Side (u v a b c : ℂ) :=
  u * a + v + b * c * conj (u * a + v) = b + c

private lemma subtract {a b c u v : ℂ} (ha : a * conj a = 1)
    (hb : b * conj b = 1) (ab : a ≠ b) (p : Side u v a b c) (q : Side u v b a c) :
    u + 1 = c * (conj u * (conj a + conj b) + conj v) := by
  unfold Side at p q
  rw [map_add, map_mul] at p q
  apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
  linear_combination p - q + c * conj u * (hb - ha)

private lemma swap {a b c u v : ℂ} (p : Side u v a b c) : Side u v a c b := by
  unfold Side at *
  rwa [mul_comm c b, add_comm c b]

public theorem solution {a b c u v : ℂ}
    (ha : a * conj a = 1) (hb : b * conj b = 1) (hc : c * conj c = 1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : Side u v a b c) (q : Side u v b c a) (r : Side u v c a b) :
    u * (a + b + c) + v = 0 := by
  have h := subtract ha hb ab p (swap q)
  have k := subtract ha hc ac (swap p) r
  suffices eq : conj (u * (a + b + c) + v) = 0 by
    simpa using congrArg (conj : ℂ →+* ℂ) eq
  rw [map_add, map_mul, map_add, map_add]
  apply mul_left_cancel₀ (sub_ne_zero.mpr bc)
  linear_combination h - k + conj u * (hb - hc)

end Bariz.Turkey.TST2007.P4
