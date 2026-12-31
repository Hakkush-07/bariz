module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2025, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3635504p35695146)

## Restatement

Let $I$ be the incenter of triangle $ABC$. Lines $BI,CI$ meet $AC,AB$
at $E,F$, respectively. The circles $(AEF)$ and $(ABC)$ meet again at $R$.
The tangent to $(ABC)$ at $A$ meets the parallel to $BC$ through $I$ at $P$.
If $BI,CI$ meet $(AEF)$ again at $B',C'$, respectively, prove that $B'$ and
$C'$ lie on a common tangent to $(APR)$.

Proposed by bin_sherlo

## Solution

We will find the point of tangency on $BC$.

Use trilinear coordinates $(x,y,z)$, so that $I=(1,1,1)$, $E=(1,0,1)$
and $F=(1,1,0)$. Write $a=BC$, $b=CA$, $c=AB$ and put
$$
d=a+b,\quad e=a+c,\quad g=a+b+c,\qquad
S=ax+by+cz,\quad H=ayz+bzx+cxy.
$$
The circumcircle has equation $H=0$. Thus the tangent at $A$ is $bz+cy=0$,
and the parallel to $BC$ through $I$ is $S=gx$. This gives $P=(b-c,b,-c)$.
Here $b\ne c$ since $P$ is finite.

Write $L=cey+bdz$. Substituting $A,E,F$ gives the equation of $(AEF)$ as
$deH=LS$. Hence every circle of the form $kH=LS$ passes through $A,R$.
Substituting $P$, we obtain
$$
(b-c)^2gH=aLS
$$
for $(APR)$. Now $X=(0,d,-e)$ satisfies this equation, and $S(X)=g(b-c)$,
so $X$ is finite.

Put $h=a^2-b^2+bc-c^2$. Polarizing the equation of $(APR)$ at $X$ and
canceling $-a(b-c)$ gives the tangent
$$
bc\big(e(y-x)+d(z-x)\big)=ghx.
$$
On the other hand, write $B'=(1,m,1)$ and $C'=(1,1,n)$. Substituting
these in $deH=LS$ and canceling the known roots $m=0$ and $n=0$ gives
$$
bce(m-1)=gh,\qquad bcd(n-1)=gh.
$$
Both points therefore lie on the tangent at $X$. $\square$

When $\angle A=60^\circ$, we have $h=0$, so $B'=C'=I$. The line joining
them is then undefined, but our conclusion that both lie on the tangent at
$X$ still holds.
-/

namespace Bariz.Turkey.Revenge2025.P1

/-- Homogeneous trilinear coordinates. -/
public structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

@[expose] public def A : Point := ⟨1, 0, 0⟩
@[expose] public def P (b c : ℝ) : Point := ⟨b - c, b, -c⟩
@[expose] public def B' (m : ℝ) : Point := ⟨1, m, 1⟩
@[expose] public def C' (n : ℝ) : Point := ⟨1, 1, n⟩
@[expose] public def X (a b c : ℝ) : Point := ⟨0, a + b, -(a + c)⟩

@[expose] public def S (a b c : ℝ) (Y : Point) := a * Y.x + b * Y.y + c * Y.z
@[expose] public def L (a b c : ℝ) (Y : Point) :=
  c * (a + c) * Y.y + b * (a + b) * Y.z
@[expose] public def H (a b c : ℝ) (Y : Point) :=
  a * Y.y * Y.z + b * Y.z * Y.x + c * Y.x * Y.y

@[expose] public def circle (a b c k l : ℝ) (Y : Point) :=
  k * H a b c Y = l * L a b c Y * S a b c Y

/-- A point Y is on the tangent at X if it satisfies the polar equation. -/
@[expose] public def tangent (a b c k l : ℝ) (X Y : Point) :=
  k * (a * (X.y * Y.z + X.z * Y.y) + b * (X.z * Y.x + X.x * Y.z) +
    c * (X.x * Y.y + X.y * Y.x)) =
    l * (L a b c X * S a b c Y + L a b c Y * S a b c X)

@[expose] public def AEF (a b c : ℝ) := circle a b c ((a + b) * (a + c)) 1

/-- On BI and CI we may normalize x = 1 because neither B nor C lies on (AEF). -/
public structure Figure (a b c m n : ℝ) (R : Point) : Prop where
  positive : 0 < a ∧ 0 < b ∧ 0 < c
  finiteP : b ≠ c
  onR : H a b c R = 0 ∧ AEF a b c R
  onB : m ≠ 0 ∧ AEF a b c (B' m)
  onC : n ≠ 0 ∧ AEF a b c (C' n)

variable {a b c m n : ℝ} {R : Point}

def chord (a b c : ℝ) (Y : Point) :=
  b * c * ((a + c) * (Y.y - Y.x) + (a + b) * (Y.z - Y.x)) =
    (a + b + c) * (a ^ 2 - b ^ 2 + b * c - c ^ 2) * Y.x

lemma second_points (h : Figure a b c m n R) :
    chord a b c (B' m) ∧ chord a b c (C' n) := by
  obtain ⟨hm, first⟩ := h.onB
  obtain ⟨hn, second⟩ := h.onC
  dsimp [AEF, circle, H, L, S, B', C'] at first second
  constructor
  · dsimp [chord, B']
    apply mul_left_cancel₀ hm
    linear_combination -first
  · dsimp [chord, C']
    apply mul_left_cancel₀ hn
    linear_combination -second

def coeff (a b c : ℝ) := (b - c) ^ 2 * (a + b + c)

lemma polar {Y : Point} (h : chord a b c Y) :
    tangent a b c (coeff a b c) a (X a b c) Y := by
  dsimp [tangent, coeff, L, S, X]
  unfold chord at h
  linear_combination -a * (b - c) * h

public theorem solution (h : Figure a b c m n R) :
    ∃ k l : ℝ, k ≠ 0 ∧ circle a b c k l A ∧ circle a b c k l (P b c) ∧
      circle a b c k l R ∧ S a b c (X a b c) ≠ 0 ∧ circle a b c k l (X a b c) ∧
      tangent a b c k l (X a b c) (B' m) ∧ tangent a b c k l (X a b c) (C' n) := by
  obtain ⟨ha, hb, hc⟩ := h.positive
  have ne := sub_ne_zero.mpr h.finiteP
  obtain ⟨u, v⟩ := second_points h
  refine ⟨coeff a b c, a, ?_, ?_, ?_, ?_, ?_, ?_, polar u, polar v⟩
  · unfold coeff
    positivity
  · simp [circle, H, L, A]
  · dsimp [circle, H, L, S, P, coeff]
    ring
  · obtain ⟨r, r'⟩ := h.onR
    unfold AEF circle at r'
    unfold circle
    linear_combination a * r' + (coeff a b c - a * (a + b) * (a + c)) * r
  · have eq : S a b c (X a b c) = (a + b + c) * (b - c) := by
      dsimp [S, X]
      ring
    rw [eq]
    positivity
  · dsimp [circle, H, L, S, X, coeff]
    ring

end Bariz.Turkey.Revenge2025.P1
