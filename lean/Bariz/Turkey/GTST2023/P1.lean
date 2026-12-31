module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2023, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3038028p27345836)

## Restatement

Let $O_1O_2O_3$ be an acute triangle. Three circles $\omega_i$ centered
at $O_i$ are pairwise tangent. Each $\omega_i$ meets the circumcircle
of $O_1O_2O_3$ at two points $A_i,B_i$. Prove that the triangle bounded
by the three lines $A_iB_i$ has the same incenter as $O_1O_2O_3$.

## Solution

First, the tangencies must be external. Indeed, take the circumradius to
be $1$. If one circle contains another, it must contain the third as well,
or be contained in the third. Otherwise the triangle inequality for the
centers would fail. Thus one circle would contain both others, and the
perimeter of the triangle of centers would be at most twice its radius,
hence less than $4$. But in an acute triangle of circumradius $1$,
$$
a+b+c=2(\sin A+\sin B+\sin C)>4,
$$
since $\sin x>2x/\pi$ for $0<x<\pi/2$.

Let $I$ be the incenter of $O_1O_2O_3$. The points where the circles touch
are exactly the contact points of its incircle, by equality of the tangent
lengths from each vertex. Thus $I$ has the same power with respect to all
three circles, namely the square of the inradius.

Take the circumcenter as origin. The radical axis $A_iB_i$ has equation
$$
2-2O_i\cdot X-r_i^2=0,
$$
where $r_i$ is the radius of $\omega_i$. The left side is the difference
of the powers of $X$ with respect to $\omega_i$ and the circumcircle.
At $I$ it therefore takes the same positive value for all three lines.
As $|O_i|=1$, this proves that $I$ is equidistant from the lines.

Finally, the circumcenter is inside the acute triangle, so a positive
linear combination of $O_1,O_2,O_3$ vanishes. The same linear combination
of the three left sides is consequently a positive constant. At the
intersection of any two lines, the remaining left side is positive.
Hence $I$ lies inside the triangle of the three lines, as desired. $\square$
-/

namespace Bariz.Turkey.GTST2023.P1

/-- The centers have opposite side lengths a,b,c and circumradius one.
The radius relation is Heron's formula with 4[ABC]=abc. -/
public structure Acute (a b c : ℝ) : Prop where
  positive : 0 < a ∧ 0 < b ∧ 0 < c
  triangle : a < b + c ∧ b < c + a ∧ c < a + b
  angles : 0 < b ^ 2 + c ^ 2 - a ^ 2 ∧ 0 < c ^ 2 + a ^ 2 - b ^ 2 ∧
    0 < a ^ 2 + b ^ 2 - c ^ 2
  unit : a ^ 2 * b ^ 2 * c ^ 2 =
    4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2

@[expose] public def tangent (a r s : ℝ) : Prop := a = r + s ∨ a = r - s ∨ a = s - r

/-- Each radius is shorter than the diameter, as its circle cuts
the unit circle through its center in two distinct points. -/
public structure Circles (a b c r s t : ℝ) : Prop where
  cuts : (0 < r ∧ r < 2) ∧ (0 < s ∧ s < 2) ∧ (0 < t ∧ t < 2)
  touches : tangent a s t ∧ tangent b t r ∧ tangent c r s

/-- In normalized barycentric coordinates (x,y,z), twice the signed
distance to the first chord is c²y+b²z−r², and similarly in cyclic order. -/
@[expose] public noncomputable def chord (c b r y z : ℝ) : ℝ :=
  c ^ 2 * y + b ^ 2 * z - r ^ 2

/-- The first two chords intersect on the positive side of the third. -/
@[expose] public def Corner (a b c r s t : ℝ) : Prop :=
  ∃ x y z : ℝ, x + y + z = 1 ∧ chord c b r y z = 0 ∧ chord a c s z x = 0 ∧
    0 < chord b a t x y

/-- Equal positive signed distances, with the sides oriented toward
the opposite vertices. This distinguishes the incenter from the excenters. -/
@[expose] public def Incenter (a b c r s t x y z : ℝ) : Prop :=
  x + y + z = 1 ∧ Corner a b c r s t ∧ Corner b c a s t r ∧ Corner c a b t r s ∧
    ∃ d : ℝ, 0 < d ∧ chord c b r y z = d ∧ chord a c s z x = d ∧ chord b a t x y = d

variable {a b c r s t : ℝ}

private lemma side {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (e : x ^ 2 * y ^ 2 * z ^ 2 =
      4 * y ^ 2 * z ^ 2 - (y ^ 2 + z ^ 2 - x ^ 2) ^ 2) : x ^ 2 ≤ 2 * x := by
  have bound : x ^ 2 ≤ 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < y ^ 2 * z ^ 2 by positivity)
    rw [← mul_assoc, e]
    nlinarith [sq_nonneg (y ^ 2 + z ^ 2 - x ^ 2)]
  nlinarith

/-- Algebraic form of the perimeter bound, using the three acute angles. -/
private lemma perimeter (f : Acute a b c) : 4 < a + b + c := by
  obtain ⟨ha, hb, hc⟩ := f.positive
  obtain ⟨ka, kb, kc⟩ := f.angles
  have eq : (a ^ 2 + b ^ 2 + c ^ 2 - 8) * (a ^ 2 * b ^ 2 * c ^ 2) =
      (b ^ 2 + c ^ 2 - a ^ 2) * (c ^ 2 + a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2) := by
    linear_combination (a ^ 2 + b ^ 2 + c ^ 2) * f.unit
  have pos : 0 < a ^ 2 + b ^ 2 + c ^ 2 - 8 := by
    apply pos_of_mul_pos_left _ (show 0 ≤ a ^ 2 * b ^ 2 * c ^ 2 by positivity)
    rw [eq]
    exact mul_pos (mul_pos ka kb) kc
  have ea := side ha hb hc f.unit
  have eb := side hb hc ha (by linear_combination f.unit)
  have ec := side hc ha hb (by linear_combination f.unit)
  linarith

private lemma external (f : Acute a b c) (g : Circles a b c r s t) :
    a = s + t ∧ b = t + r ∧ c = r + s := by
  obtain ⟨ab, bc, ca⟩ := f.triangle
  obtain ⟨⟨_, hr⟩, ⟨_, hs⟩, ⟨_, ht⟩⟩ := g.cuts
  have bound := perimeter f
  rcases g.touches with ⟨ea | ea | ea, eb | eb | eb, ec | ec | ec⟩
  · exact ⟨ea, eb, ec⟩
  all_goals exfalso; linarith

private lemma corner {x y z k : ℝ} (hc : 0 < c)
    (ha : 0 < b ^ 2 + c ^ 2 - a ^ 2) (hb : 0 < c ^ 2 + a ^ 2 - b ^ 2)
    (hd : 0 < a ^ 2 + b ^ 2 - c ^ 2) (hk : 0 < k) (sum : x + y + z = 1)
    (ea : chord c b r y z = k) (eb : chord a c s z x = k) (ec : chord b a t x y = k) :
    Corner a b c r s t := by
  let u := k * (c ^ 2 + a ^ 2 - b ^ 2) / (c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2))
  let v := k * (b ^ 2 + c ^ 2 - a ^ 2) / (c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2))
  let w := 2 * k / (a ^ 2 + b ^ 2 - c ^ 2)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hsum : u + v = w := by
    unfold u v w
    field_simp
    ring
  have first : c ^ 2 * v - b ^ 2 * w = -k := by
    unfold v w
    field_simp
    ring
  have second : c ^ 2 * u - a ^ 2 * w = -k := by
    unfold u w
    field_simp
    ring
  refine ⟨x + u, y + v, z - w, by linarith, ?_, ?_, ?_⟩
  · unfold chord at ea ⊢
    linear_combination ea + first
  · unfold chord at eb ⊢
    linear_combination eb + second
  · have he : chord b a t (x + u) (y + v) = k + b ^ 2 * u + a ^ 2 * v := by
      unfold chord at ec ⊢
      linear_combination ec
    rw [he]
    positivity

/-- The incenter of the original triangle has normalized barycentric
coordinates proportional to its side lengths. -/
public theorem solution (f : Acute a b c) (g : Circles a b c r s t) :
    Incenter a b c r s t (a / (a + b + c)) (b / (a + b + c)) (c / (a + b + c)) := by
  obtain ⟨ea, eb, ec⟩ := external f g
  subst a b c
  obtain ⟨⟨hr, _⟩, ⟨hs, _⟩, ⟨ht, _⟩⟩ := g.cuts
  obtain ⟨ha, hb, hc⟩ := f.angles
  let p := s + t + (t + r) + (r + s)
  have hp : 0 < p := by unfold p; positivity
  let x := (s + t) / p
  let y := (t + r) / p
  let z := (r + s) / p
  have sum : x + y + z = 1 := by
    unfold x y z
    rw [← add_div, ← add_div]
    exact div_self hp.ne'
  let k := ((r + s) * (s + t) * (t + r) + 2 * r * s * t) / p
  have hk : 0 < k := by unfold k; positivity
  have e : chord (r + s) (t + r) r y z = k := by
    unfold chord y z k
    field_simp
    unfold p
    ring
  have j : chord (s + t) (r + s) s z x = k := by
    unfold chord z x k
    field_simp
    unfold p
    ring
  have l : chord (t + r) (s + t) t x y = k := by
    unfold chord x y k
    field_simp
    unfold p
    ring
  exact ⟨sum, corner (by positivity) ha hb hc hk sum e j l,
    corner (by positivity) hb hc ha hk (by linarith) j l e,
    corner (by positivity) hc ha hb hk (by linarith) l e j, k, hk, e, j, l⟩

end Bariz.Turkey.GTST2023.P1
