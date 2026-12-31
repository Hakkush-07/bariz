module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Akdeniz University Mathematical Olympiad 2011, High Schools 2 and 3, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191391p5812675)

## Restatement

Three distinct rays $OX,OY,OZ$ in the plane are given. Prove that there
is a unique triple of points $A\in OX$, $B\in OY$, $C\in OZ$ such that
$$
OA+AB+BO=OB+BC+CO=OC+CA+AO=2.
$$

## Solution

Choose $X,Y,Z$ at unit distance from $O$. Put $x=OA$, $y=OB$, $z=OC$ and
$$
a=\frac{XY^2}4,\qquad b=\frac{YZ^2}4,\qquad c=\frac{ZX^2}4.
$$
All three constants are positive. Each radius is less than $1$. Indeed,
the triangle inequality gives $x\le1$. If $x=1$, equality in the triangle
inequality forces $B=C=O$ since the rays are distinct, which is impossible.
Also $x=0$ would give $y=1$, so $0<x<1$ and similarly for $y,z$.

The cosine rule gives $AB^2=(x-y)^2+4axy$. Thus $AB=2-x-y$ is equivalent to
$$
(1-x)(1-y)=axy.
$$
Writing $u=1/x-1$, $v=1/y-1$, $w=1/z-1$, the three equations become
$$
uv=a,\qquad vw=b,\qquad wu=c.
$$
Their unique positive solution is
$$
u=\sqrt{\frac{ac}{b}},\qquad v=\frac au,\qquad w=\frac cu.
$$
Recovering $x=1/(1+u)$ and similarly $y,z$ gives the required points. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P2_3_2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Work with O as origin and X,Y,Z unit vectors in the three directions. -/
@[expose] public def perimeter (X Y : V) (x y : ℝ) : Prop :=
  x + y + ‖x • X - y • Y‖ = 2

@[expose] public def Fits (X Y Z : V) (p : V × V × V) : Prop :=
  ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ p = (x • X, y • Y, z • Z) ∧
    perimeter X Y x y ∧ perimeter Y Z y z ∧ perimeter Z X z x

noncomputable def coeff (X Y : V) : ℝ := ‖X - Y‖ ^ 2 / 4

variable {X Y Z : V} {x y z : ℝ}

omit [InnerProductSpace ℝ V] in
lemma coeff_pos (h : X ≠ Y) : 0 < coeff X Y := by
  have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold coeff
  positivity

lemma cosine_rule (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (x y : ℝ) :
    (2 - x - y) ^ 2 - ‖x • X - y • Y‖ ^ 2 =
      4 * ((1 - x) * (1 - y) - coeff X Y * x * y) := by
  unfold coeff
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, hX, hY,
    mul_one, mul_one, sq_abs, sq_abs]
  ring

lemma equation (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (p : perimeter X Y x y) :
    (1 - x) * (1 - y) = coeff X Y * x * y := by
  have eq := cosine_rule hX hY x y
  unfold perimeter at p
  rw [show 2 - x - y = ‖x • X - y • Y‖ by linarith] at eq
  linarith

lemma perimeter.swap (p : perimeter X Y x y) : perimeter Y X y x := by
  unfold perimeter at *
  rwa [norm_sub_rev, add_comm y]

lemma endpoint (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (ne : X ≠ Y)
    (p : perimeter X Y x y) (big : 1 ≤ x) (hy : 0 ≤ y) : y = 0 := by
  have eq := equation hX hY p
  have le : y ≤ 1 := by
    unfold perimeter at p
    linarith [norm_nonneg (x • X - y • Y)]
  by_contra hy'
  have pos := mul_pos (mul_pos (coeff_pos ne) (zero_lt_one.trans_le big))
    (hy.lt_of_ne (Ne.symm hy'))
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr big)
    (sub_nonneg.mpr le)).not_gt (eq.trans_gt pos)

lemma interior (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1)
    (xy : X ≠ Y) (zx : Z ≠ X) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (p : perimeter X Y x y) (q : perimeter Y Z y z) (r : perimeter Z X z x) :
    x < 1 := by
  by_contra! big
  have e := endpoint hX hY xy p big hy
  have f := endpoint hX hZ zx.symm r.swap big hz
  simp [perimeter, e, f] at q

lemma products {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u * v = a ∧ v * w = b ∧ w * u = c ∧
      ∀ i j k : ℝ, 0 < i → i * j = a → j * k = b → k * i = c →
        i = u ∧ j = v ∧ k = w := by
  let u := Real.sqrt (a * c / b)
  have pos : 0 < u := by unfold u; positivity
  have square : u ^ 2 * b = a * c :=
    (div_eq_iff hb.ne').mp (Real.sq_sqrt (by positivity : 0 ≤ a * c / b)).symm |>.symm
  refine ⟨u, a / u, c / u, pos, by positivity, by positivity, mul_div_cancel₀ _ pos.ne',
    ?_, div_mul_cancel₀ _ pos.ne', ?_⟩
  · field_simp
    linarith
  · intro i j k hi ij jk ki
    have e : i ^ 2 * b = a * c := by rw [← ij, ← jk, ← ki]; ring
    have iu := (sq_eq_sq₀ hi.le pos.le).mp (mul_right_cancel₀ hb.ne' (e.trans square.symm))
    subst i
    exact ⟨rfl, (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans ij),
      (eq_div_iff pos.ne').mpr ki⟩

lemma construct {u v : ℝ} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hu : 0 < u) (hv : 0 < v) (product : u * v = coeff X Y) :
    perimeter X Y (1 / (1 + u)) (1 / (1 + v)) := by
  have bound (t : ℝ) (ht : 0 < t) : 1 / (1 + t) < 1 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have same : (1 - 1 / (1 + u)) * (1 - 1 / (1 + v)) =
      coeff X Y * (1 / (1 + u)) * (1 / (1 + v)) := by
    rw [← product]
    field_simp
    ring
  have e := cosine_rule hX hY (1 / (1 + u)) (1 / (1 + v))
  rw [same, sub_self, mul_zero] at e
  have eq := (sq_eq_sq₀ (by linarith [bound u hu, bound v hv]) (norm_nonneg _)).mp
    (sub_eq_zero.mp e)
  unfold perimeter
  linarith

lemma recover (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hx : 0 ≤ x) (lx : x < 1)
    (ly : y < 1) (p : perimeter X Y x y) : 0 < x := by
  apply hx.lt_of_ne
  intro h
  have e := (mul_pos (sub_pos.mpr lx) (sub_pos.mpr ly)).ne'
  apply e
  rw [equation hX hY p, ← h, mul_zero, zero_mul]

lemma transform (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hx : 0 < x) (hy : 0 < y)
    (p : perimeter X Y x y) :
    (1 / x - 1) * (1 / y - 1) = coeff X Y := by
  field_simp
  linarith [equation hX hY p]

public theorem solution (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1)
    (xy : X ≠ Y) (yz : Y ≠ Z) (zx : Z ≠ X) :
    ∃! p, Fits X Y Z p := by
  obtain ⟨u, v, w, hu, hv, hw, a, b, c, unique⟩ :=
    products (coeff_pos xy) (coeff_pos yz) (coeff_pos zx)
  refine ⟨((1 / (1 + u)) • X, (1 / (1 + v)) • Y, (1 / (1 + w)) • Z),
    ⟨_, _, _, by positivity, by positivity, by positivity, rfl,
      construct hX hY hu hv a, construct hY hZ hv hw b, construct hZ hX hw hu c⟩, ?_⟩
  rintro _ ⟨x, y, z, hx, hy, hz, rfl, p, q, r⟩
  have lx := interior hX hY hZ xy zx hy hz p q r
  have ly := interior hY hZ hX yz xy hz hx q r p
  have lz := interior hZ hX hY zx yz hx hy r p q
  have px := recover hX hY hx lx ly p
  have py := recover hY hZ hy ly lz q
  have pz := recover hZ hX hz lz lx r
  have pos : 0 < 1 / x - 1 :=
    sub_pos.mpr ((lt_div_iff₀ px).mpr (by linarith))
  obtain ⟨eu, ev, ew⟩ := unique _ _ _ pos (transform hX hY px py p)
    (transform hY hZ py pz q) (transform hZ hX pz px r)
  rw [← eu, ← ev, ← ew]
  simp

end Bariz.Turkey.Akdeniz2011.P2_3_2
