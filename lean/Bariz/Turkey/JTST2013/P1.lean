module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2013, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536618p3082185)

## Restatement

Let $D$ lie in the interior of side $BC$ of an equilateral triangle $ABC$.
Let $I,J$ be the excenters opposite $D$ of triangles $ABD,ACD$,
respectively. The circumcircles of $AIB$ and $AJC$ meet again at $E$.
Prove that $A$ is the incenter of triangle $IEJ$.

## Solution

Write $\angle BAD=2\alpha$ and $\angle DAC=2\beta$. The exterior
bisectors at $A$ give $\angle IAB=90^\circ-\alpha$ and
$\angle CAJ=90^\circ-\beta$. Since $\alpha+\beta=30^\circ$, we have
$\angle IAJ=150^\circ$. Also $\angle ABI=\angle ACJ=60^\circ$.

Choose $A=(0,0)$, $I=(2,0)$ and $J=(-3v,\sqrt3\,v)$ for some $v>0$.
In coordinates $(X,\sqrt3\,Y)$, the two circles have equations
$$
X^2+3Y^2=2(X-Y),\qquad X^2+3Y^2=-4vX.
$$
Indeed, the first passes through $A,I$ and the second through $A,J$.
The two $60^\circ$ angles give the equations at $B,C$ by comparing
the dot products with the absolute determinants divided by $\sqrt3$.

Put $L=1+3v+3v^2$. Subtracting the circle equations gives
$Y=(1+2v)X$, so their second intersection is
$$
E=\left(-\frac vL,-\frac{\sqrt3\,v(1+2v)}L\right).
$$
Computing the lengths gives
$$
EJ:EI:IJ=v(2+3v):(1+2v):L.
$$
But
$$
v(2+3v)\overrightarrow{AI}+(1+2v)\overrightarrow{AJ}
+L\overrightarrow{AE}=0.
$$
Thus the barycentric coordinates of $A$ in $IJE$ are proportional to
the lengths of the opposite sides, as required. $\square$
-/

namespace Bariz.Turkey.JTST2013.P1

/-- The second coordinate is measured in units of √3. -/
public abbrev Point := ℝ × ℝ

@[expose] public def dot (U V : Point) := U.1 * V.1 + 3 * U.2 * V.2
@[expose] public def det (U V : Point) := U.1 * V.2 - U.2 * V.1
@[expose] public def distSq (U V : Point) := (U.1 - V.1) ^ 2 + 3 * (U.2 - V.2) ^ 2

/-- A circle through the origin and U. -/
@[expose] public def Circle (U X Y : Point) : Prop :=
  ∃ q : ℝ, dot X X - dot U X = q * det U X ∧ dot Y Y - dot U Y = q * det U Y

/-- The origin has positive barycentric weights proportional to the side lengths. -/
@[expose] public def Incenter (I J E : Point) : Prop :=
  det (I.1 - E.1, I.2 - E.2) (J.1 - E.1, J.2 - E.2) ≠ 0 ∧
    ∃ a b c k : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < k ∧
      k * distSq J E = a ^ 2 ∧ k * distSq I E = b ^ 2 ∧ k * distSq I J = c ^ 2 ∧
      a * I.1 + b * J.1 + c * E.1 = 0 ∧ a * I.2 + b * J.2 + c * E.2 = 0

private lemma transfer {U X Y : Point} {k : ℝ} (circle : Circle U X Y)
    (ne : det U X ≠ 0) (angle : dot X X - dot U X = k * det U X) :
    dot Y Y - dot U Y = k * det U Y := by
  obtain ⟨q, hX, hY⟩ := circle
  have e := mul_right_cancel₀ ne (hX.symm.trans angle)
  exact e ▸ hY

private lemma coords {v x y : ℝ} (ne : x ≠ 0 ∨ y ≠ 0)
    (first : x ^ 2 + 3 * y ^ 2 = 2 * (x - y)) (second : x ^ 2 + 3 * y ^ 2 = -4 * v * x) :
    (1 + 3 * v + 3 * v ^ 2) * x = -v ∧
      (1 + 3 * v + 3 * v ^ 2) * y = -v * (1 + 2 * v) := by
  have line : y = (1 + 2 * v) * x := by linear_combination (first - second) / 2
  have hn : x ≠ 0 := by
    intro e
    rw [e, mul_zero] at line
    exact ne.elim (fun h => h e) (fun h => h line)
  have hx : (1 + 3 * v + 3 * v ^ 2) * x = -v := by
    apply mul_left_cancel₀ hn
    rw [line] at second
    linear_combination second / 4
  exact ⟨hx, by rw [line]; linear_combination (1 + 2 * v) * hx⟩

private lemma center {v x y : ℝ} (hv : 0 < v)
    (first : x ^ 2 + 3 * y ^ 2 = 2 * (x - y))
    (hx : (1 + 3 * v + 3 * v ^ 2) * x = -v)
    (hy : (1 + 3 * v + 3 * v ^ 2) * y = -v * (1 + 2 * v)) :
    Incenter (2, 0) (-3 * v, v) (x, y) := by
  let L := 1 + 3 * v + 3 * v ^ 2
  have pos : 0 < L := by unfold L; positivity
  have orient : L * ((2 - x) * (v - y) - (0 - y) * (-3 * v - x)) =
      4 * v * (1 + 3 * v + 3 * v ^ 2) + 2 * v ^ 2 := by
    unfold L
    linear_combination -v * hx - (2 + 3 * v) * hy
  refine ⟨?_, v * (2 + 3 * v), 1 + 2 * v, L, L / 4,
    by positivity, by positivity, pos, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [det]
    intro e
    rw [e, mul_zero] at orient
    exact (by positivity : 0 < 4 * v * (1 + 3 * v + 3 * v ^ 2) + 2 * v ^ 2).ne orient
  · dsimp [distSq, L]
    linear_combination ((1 + 3 * v + 3 * v ^ 2) * first + (6 * v + 2) * (hx - hy)) / 4
  · dsimp [distSq, L]
    linear_combination ((1 + 3 * v + 3 * v ^ 2) * first - 2 * hx - 2 * hy) / 4
  · dsimp [distSq, L]
    ring
  · dsimp [L]
    linear_combination hx
  · dsimp [L]
    linear_combination hy

/-- In this frame B and C give opposite signs for the two 60° angles. -/
public theorem solution {B C : Point} {v x y : ℝ} (hv : 0 < v)
    (ne : x ≠ 0 ∨ y ≠ 0) (hb : det (2, 0) B < 0) (hc : 0 < det (-3 * v, v) C)
    (abi : dot B B - dot (2, 0) B = -1 * det (2, 0) B)
    (acj : dot C C - dot (-3 * v, v) C = 1 * det (-3 * v, v) C)
    (aib : Circle (2, 0) B (x, y)) (ajc : Circle (-3 * v, v) C (x, y)) :
    Incenter (2, 0) (-3 * v, v) (x, y) := by
  have f := transfer aib hb.ne abi
  have g := transfer ajc hc.ne' acj
  dsimp [dot, det] at f g
  have first : x ^ 2 + 3 * y ^ 2 = 2 * (x - y) := by linear_combination f
  have second : x ^ 2 + 3 * y ^ 2 = -4 * v * x := by linear_combination g
  obtain ⟨hx, hy⟩ := coords ne first second
  exact center hv first hx hy

end Bariz.Turkey.JTST2013.P1
