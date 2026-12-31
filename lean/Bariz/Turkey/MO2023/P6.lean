module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2023, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3221910p29483178)

## Restatement

In a triangle $ABC$ with $AB\ne AC$, points $D,E,F$ lie on sides
$BC,CA,AB$, respectively, with
$DE\parallel AB$, $DF\parallel AC$ and $BD/DC=AB^2/AC^2$. The circumcircle
of $AEF$ meets $AD$ again at $R$ and the tangent to $(ABC)$ at $A$ again
at $S$. The line $EF$ meets $BC$ at $L$ and $SR$ at $T$. Prove that $SR$
bisects $AB$ if and only if $BS$ bisects $TL$.

## Solution

Take $A$ as origin and use $\overrightarrow{AF},\overrightarrow{AE}$ as
basis vectors. Thus $F=(1,0)$, $E=(0,1)$ and $D=(1,1)$. Write $B=(b,0)$
and $C=(0,c)$. Since $D$ lies on $BC$, we have $b+c=bc$ and $BD/DC=b/c$.

Let $u=AF^2$, $v=AE^2$ and $w=2\overrightarrow{AF}\cdot\overrightarrow{AE}$.
The given ratio becomes $b/c=b^2u/(c^2v)$, whence $bu=cv=u+v$.
The circle through $A,F,E$ has equation
$$
ux^2+wxy+vy^2=ux+vy.
$$
For $(ABC)$ the right hand side is $bux+cvy$. Its tangent at $A$ is
therefore $x+y=0$. Write $R=(r,r)$ and $S=(s,-s)$. The circle equation gives
$$
(u+v+w)r=u+v,\qquad (u+v-w)s=u-v.
$$

Both $T=(t,1-t)$ and $L=(l,1-l)$ lie on $EF$. From $T\in SR$ we get
$2rt=r-s+2rs$. Multiplying by $u+v$ and using the two identities above
gives $2r(u+v)t=2ru$, so $bt=1$. Also $cl+b(1-l)=bc$, giving $(2-b)l=1$.

Now the midpoint of $AB$ lies on $SR$ precisely when
$$
4rs-b(r+s)=0.
$$
Using $bt=1$ and $2rt=r-s+2rs$, the left hand side equals
$2r((2-b)s+1-b)$.

On the other hand, the midpoint of $TL$ lies on $BS$ precisely when
$$
b(t+l)-2b+2s(1-b)=0.
$$
Multiplying the left hand side by $2-b$ and substituting $bt=(2-b)l=1$
gives $2(1-b)((2-b)s+1-b)$. Since $r\ne 0$ and $b\ne 1,2$, the two
conditions are equivalent. $\square$
-/

namespace Bariz.Turkey.MO2023.P6

/-- Coordinates relative to AF and AE, with A as origin and D = (1,1). -/
public structure Point where
  x : ℝ
  y : ℝ

@[expose] public def A : Point := ⟨0, 0⟩
@[expose] public def B (b : ℝ) : Point := ⟨b, 0⟩
@[expose] public def onEF (t : ℝ) : Point := ⟨t, 1 - t⟩

@[expose] public def line (U V W : Point) :=
  (V.x - U.x) * (W.y - U.y) = (V.y - U.y) * (W.x - U.x)

@[expose] public noncomputable def mid (U V : Point) : Point :=
  ⟨(U.x + V.x) / 2, (U.y + V.y) / 2⟩

/-- The quadratic part is squared distance from the origin in the chosen basis. -/
@[expose] public def onAEF (u v w : ℝ) (X : Point) :=
  u * X.x ^ 2 + w * X.x * X.y + v * X.y ^ 2 = u * X.x + v * X.y

/-- Here b = AB/AF, c = AC/AE, u = AF², v = AE² and w = 2 AF⋅AE.
The line BC is cx+by=bc and the tangent at A to (ABC) is bux+cvy=0. -/
public structure Figure (b c u v w l t : ℝ) (R S : Point) : Prop where
  sides : 1 < b ∧ 1 < c
  lengths : 0 < u ∧ 0 < v
  base : b + c = b * c
  ratio : b / c = b ^ 2 * u / (c ^ 2 * v)
  onR : R.x = R.y ∧ R ≠ A ∧ onAEF u v w R
  onS : b * u * S.x + c * v * S.y = 0 ∧ S ≠ A ∧ onAEF u v w S
  onL : c * l + b * (1 - l) = b * c
  onT : line S R (onEF t)

variable {b c u v w l t : ℝ} {R S : Point}

lemma scales (h : Figure b c u v w l t R S) : b * u = c * v ∧ b * u = u + v := by
  obtain ⟨hb, hc⟩ := h.sides
  obtain ⟨hu, hv⟩ := h.lengths
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  have ratio := h.ratio
  field_simp at ratio
  have eq : b * u = c * v := by linarith
  refine ⟨eq, ?_⟩
  apply mul_left_cancel₀ cp.ne'
  linear_combination -u * h.base + eq

lemma intersections (h : Figure b c u v w l t R S) :
    R.x ≠ 0 ∧ R.y = R.x ∧ S.y = -S.x ∧
      (u + v + w) * R.x = u + v ∧ (u + v - w) * S.x = u - v := by
  obtain ⟨r, nr, cr⟩ := h.onR
  obtain ⟨s, ns, cs⟩ := h.onS
  have tangent : S.y = -S.x := by
    rw [← (scales h).1] at s
    apply mul_left_cancel₀ (show b * u ≠ 0 by rw [(scales h).2]; exact (add_pos
      h.lengths.1 h.lengths.2).ne')
    linarith
  have rx : R.x ≠ 0 := by
    intro eq
    exact nr (by cases R; simp_all [A])
  have sx : S.x ≠ 0 := by
    intro eq
    exact ns (by cases S; simp_all [A])
  refine ⟨rx, r.symm, tangent, ?_, ?_⟩
  · unfold onAEF at cr
    rw [← r] at cr
    apply mul_left_cancel₀ rx
    linear_combination cr
  · unfold onAEF at cs
    rw [tangent] at cs
    apply mul_left_cancel₀ sx
    linear_combination cs

lemma intercepts (h : Figure b c u v w l t R S) :
    (2 - b) * l = 1 ∧ b * t = 1 ∧ 2 * R.x * t = R.x - S.x + 2 * R.x * S.x := by
  obtain ⟨rx, ry, sy, cr, cs⟩ := intersections h
  obtain ⟨hb, hc⟩ := h.sides
  have eq : 2 * R.x * t = R.x - S.x + 2 * R.x * S.x := by
    have ht := h.onT
    unfold line onEF at ht
    rw [sy, ry] at ht
    linear_combination -ht
  refine ⟨?_, ?_, eq⟩
  · apply mul_left_cancel₀ (show c ≠ 0 by linarith)
    linear_combination h.onL + (l - 1) * h.base
  · have prod : 2 * R.x * (u + v) * t = 2 * R.x * u := by
      linear_combination (u + v) * eq + S.x * cr + R.x * cs
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) rx)
      h.lengths.1.ne')
    linear_combination prod + 2 * R.x * t * (scales h).2

public theorem solution (h : Figure b c u v w l t R S) :
    line S R (mid A (B b)) ↔ line (B b) S (mid (onEF t) (onEF l)) := by
  obtain ⟨rx, ry, sy, _, _⟩ := intersections h
  obtain ⟨hl, ht, eq⟩ := intercepts h
  have nz : 2 - b ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at hl
    exact zero_ne_one hl
  have nb : 1 - b ≠ 0 := sub_ne_zero.mpr h.sides.1.ne
  trans (2 - b) * S.x + 1 - b = 0
  · unfold line mid A B
    rw [sy, ry]
    have id : 4 * R.x * S.x - b * (R.x + S.x) = 2 * R.x * ((2 - b) * S.x + 1 - b) := by
      linear_combination 2 * R.x * ht - b * eq
    constructor
    · intro m
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) rx)
      linarith
    · intro e
      rw [e] at id
      linarith
  · unfold line mid B onEF
    rw [sy]
    have id : (2 - b) * (b * (t + l) - 2 * b + 2 * S.x * (1 - b)) =
        2 * (1 - b) * ((2 - b) * S.x + 1 - b) := by
      linear_combination (2 - b) * ht + b * hl
    constructor
    · intro e
      rw [e, mul_zero] at id
      have := (mul_eq_zero.mp id).resolve_left nz
      linarith
    · intro m
      have e : b * (t + l) - 2 * b + 2 * S.x * (1 - b) = 0 := by linarith
      rw [e, mul_zero] at id
      exact (mul_eq_zero.mp id.symm).resolve_left (mul_ne_zero (by norm_num) nb)

end Bariz.Turkey.MO2023.P6
