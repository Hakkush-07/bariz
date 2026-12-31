module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2020, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2029920p14303674)

## Restatement

Two tangential quadrilaterals have perimeters $p_1,p_2$, and their
respective sums of diagonal lengths are $k_1,k_2$. Prove that if
$$
p_1^2+p_2^2=(k_1+k_2)^2,
$$
the quadrilaterals are congruent squares.

## Solution

Let $O$ be the intersection of the diagonals of a tangential
quadrilateral $ABCD$. Write $p$ for its perimeter and $k$ for the
sum of its diagonal lengths. Without loss of generality,
$\angle AOB=\angle COD\ge90^\circ$. Thus
$$
2AB^2\ge2(AO^2+BO^2)\ge(AO+BO)^2
$$
and similarly $\sqrt2\cdot CD\ge CO+DO$.

Now $AB+CD=p/2$ by equality of the tangents from each vertex.
Adding gives $p\ge\sqrt2\,k$. Equality implies that the diagonals are
perpendicular and $AO=BO$, $CO=DO$. But then we can apply the same
argument to $BC,DA$, so all four distances to $O$ are equal. Thus
equality holds only for a square.

Finally,
$$
p_1^2+p_2^2\ge2(k_1^2+k_2^2)\ge(k_1+k_2)^2.
$$
Equality forces both quadrilaterals to be squares with $k_1=k_2$,
so they are congruent. $\square$
-/

namespace Bariz.Turkey.TST2020.P2

/-- Use a,b,c,d for the distances from the diagonal intersection,
z for the cosine of angle AOB and s,t,u,v for consecutive sides.
Pitot's identity is the only fact about the inscribed circle we need. -/
public structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  z : ℝ
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  rays : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d
  sides : 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v
  ab : s ^ 2 = a ^ 2 + b ^ 2 - 2 * z * a * b
  bc : t ^ 2 = b ^ 2 + c ^ 2 + 2 * z * b * c
  cd : u ^ 2 = c ^ 2 + d ^ 2 - 2 * z * c * d
  da : v ^ 2 = d ^ 2 + a ^ 2 + 2 * z * d * a
  pitot : s + u = t + v

@[expose] public noncomputable def Quad.perimeter (q : Quad) := q.s + q.t + q.u + q.v

@[expose] public noncomputable def Quad.diagonals (q : Quad) := q.a + q.b + q.c + q.d

/-- The four vertices are equally spaced on a circle of radius r. -/
@[expose] public def Quad.Square (q : Quad) (r : ℝ) : Prop :=
  q.z = 0 ∧ q.a = r ∧ q.b = r ∧ q.c = r ∧ q.d = r

private lemma side {a b s z : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (e : s ^ 2 = a ^ 2 + b ^ 2 - 2 * z * a * b) (hz : z ≤ 0) :
    a + b ≤ √2 * s ∧ (a + b = √2 * s → z = 0 ∧ a = b) := by
  have sq : (√2 * s) ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 + (-z) * (4 * a * b) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), e]
    ring
  have hp : 0 < 4 * a * b := by positivity
  have pos := mul_nonneg (neg_nonneg.mpr hz) hp.le
  constructor
  · nlinarith [sq_nonneg (a - b), show 0 < √2 * s by positivity]
  · intro eq
    rw [← eq] at sq
    have zero : -z * (4 * a * b) = 0 := by nlinarith [sq_nonneg (a - b)]
    exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right hp.ne'), by nlinarith⟩

private lemma bounds (q : Quad) :
    0 ≤ q.perimeter ^ 2 - 2 * q.diagonals ^ 2 ∧
      (q.perimeter ^ 2 - 2 * q.diagonals ^ 2 = 0 → q.Square (q.diagonals / 4)) := by
  obtain ⟨ha, hb, hc, hd⟩ := q.rays
  obtain ⟨hs, ht, hu, hv⟩ := q.sides
  have ab := side ha hb hs q.ab
  have cd := side hc hd hu q.cd
  have bc := side (z := -q.z) hb hc ht (by linear_combination q.bc)
  have da := side (z := -q.z) hd ha hv (by linear_combination q.da)
  have same := congrArg (fun x : ℝ => √2 * x) q.pitot
  change √2 * (q.s + q.u) = √2 * (q.t + q.v) at same
  have bound : q.diagonals ≤ √2 * (q.s + q.u) := by
    unfold Quad.diagonals
    rcases le_total q.z 0 with le | le
    · linarith [(ab le).1, (cd le).1]
    · linarith [(bc (neg_nonpos.mpr le)).1, (da (neg_nonpos.mpr le)).1]
  have sq : (√2 * (q.s + q.u)) ^ 2 = q.perimeter ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    unfold Quad.perimeter
    linear_combination ((3 * (q.s + q.u) + q.t + q.v) / 2) * q.pitot
  have pos : 0 < q.diagonals := by unfold Quad.diagonals; positivity
  constructor
  · nlinarith [pow_le_pow_left₀ pos.le bound 2]
  · intro tight
    have eq : q.diagonals = √2 * (q.s + q.u) := by nlinarith
    unfold Quad.diagonals at eq
    have z : q.z = 0 := by
      rcases le_total q.z 0 with le | le
      · exact ((ab le).2 (by linarith [(ab le).1, (cd le).1])).1
      · have a := bc (neg_nonpos.mpr le)
        exact neg_eq_zero.mp (a.2 (by linarith [a.1, (da (neg_nonpos.mpr le)).1])).1
    have zn := neg_nonpos.mpr z.ge
    have e₁ := ((ab z.le).2 (by linarith [(ab z.le).1, (cd z.le).1])).2
    have e₂ := ((cd z.le).2 (by linarith [(ab z.le).1, (cd z.le).1])).2
    have e₃ := ((bc zn).2 (by linarith [(bc zn).1, (da zn).1])).2
    unfold Quad.Square Quad.diagonals
    exact ⟨z, by linarith, by linarith, by linarith, by linarith⟩

public theorem solution (p q : Quad)
    (eq : p.perimeter ^ 2 + q.perimeter ^ 2 = (p.diagonals + q.diagonals) ^ 2) :
    ∃ r : ℝ, 0 < r ∧ p.Square r ∧ q.Square r := by
  obtain ⟨hp, ep⟩ := bounds p
  obtain ⟨hq, eq'⟩ := bounds q
  have same : p.diagonals = q.diagonals := by nlinarith
  have sp := ep (by rw [same] at eq hp ⊢; nlinarith)
  have sq := eq' (by rw [same] at eq hp; nlinarith)
  refine ⟨p.diagonals / 4, sp.2.1 ▸ p.rays.1, sp, ?_⟩
  rw [same]
  exact sq

end Bariz.Turkey.TST2020.P2
