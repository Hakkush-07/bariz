module

public import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2010, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h382471p2119603)

## Restatement

Put $M=2010^{18}$. A polynomial $P(x)=ax^2+bx$ with $0\le a,b<M$ is called
good if there is a polynomial $Q(x)=cx^2+dx$ with $0\le c,d<M$ such that
$Q(P(x))\equiv x\pmod M$ for every integer $x$. How many good polynomials
are there?

## Solution

Work modulo $M$ and put $u=a+b$, $v=a-b$, $t=2a+b$. At $1,-1,2$ we have
$$cu^2+du=1,\qquad cv^2+dv=-1,\qquad 4ct^2+2dt=2.$$
In particular $u$ is a unit. Multiply these equations by $vt(v-2t)$,
$tu(2t-u)$ and $uvb$, respectively, and add. The left side vanishes and
we get $12a^2u=0$. Thus $M\mid 12a^2$.

Since $2010=2\cdot 3\cdot 5\cdot 67$, this says precisely that
$T=2010^9/2$ divides $a$. In particular $4a^2=a^3=0$. Also $b=u-a$
is a unit, as every prime divisor of $M$ divides $a$.

Conversely, suppose $T\mid a$ and $b$ is a unit. Write $z=b^{-1}$ and take
$$Q(x)=-az^3x^2+(z+2a^2z^3)x.$$
Then $Q(P(x))-x=2a^2z^2(x-x^3)=0$ since $x-x^3$ is even.
There are $M/T$ choices for $a$ and $\varphi(M)$ choices for $b$, giving
$\boxed{2\cdot 2010^9\varphi(2010^{18})}$. $\square$
-/

namespace Bariz.Turkey.MO2010.P5

/-- The pair represents the two coefficients in decreasing order. -/
public def Good {N : ℕ} (ab : ZMod N × ZMod N) : Prop :=
  ∃ c d : ZMod N, ∀ x : ZMod N,
    c * (ab.1 * x ^ 2 + ab.2 * x) ^ 2 + d * (ab.1 * x ^ 2 + ab.2 * x) = x

/-- The modulus for the two polynomials. -/
public abbrev M := 2010 ^ 18
private abbrev T := 2010 ^ 9 / 2

private lemma divisor {a : ℕ} (h : M ∣ 12 * a ^ 2) : T ∣ a := by
  let k := T / 3
  have e : T = 3 * k := by decide
  have h' : 3 * k ^ 2 ∣ a ^ 2 := by
    rw [show M = 12 * (3 * k ^ 2) from by decide] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 12) h
  have hk := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ((dvd_mul_left (k ^ 2) 3).trans h')
  obtain ⟨b, rfl⟩ := hk
  rw [mul_pow, mul_comm 3] at h'
  have hb := Nat.prime_three.dvd_of_dvd_pow
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < k ^ 2) h')
  rw [e, mul_comm 3]
  exact mul_dvd_mul_left k hb

private lemma vanish {a : ZMod M} (h : T ∣ a.val) : 4 * a ^ 2 = 0 ∧ a ^ 3 = 0 := by
  obtain ⟨k, hk⟩ := h
  have ha : a = ((T * k : ℕ) : ZMod M) := by rw [← hk, ZMod.natCast_zmod_val]
  rw [ha, Nat.cast_mul, mul_pow, mul_pow, ← mul_assoc]
  have h₁ : 4 * (T : ZMod M) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_ofNat (n := 4), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    decide
  have h₂ : (T : ZMod M) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    decide
  simp only [h₁, h₂, zero_mul, and_self]

private lemma determinant {N : ℕ} (a b : ZMod N) (h : Good (a, b)) :
    12 * a ^ 2 = 0 ∧ IsUnit (a + b) := by
  obtain ⟨c, d, h⟩ := h
  dsimp only at h
  have h₁ : c * (a + b) ^ 2 + d * (a + b) = 1 := by simpa using h 1
  have he : (a + b) * (c * (a + b) + d) = 1 := by linear_combination h₁
  have hu := IsUnit.of_mul_eq_one _ he
  have ha : 12 * a ^ 2 = 0 := by
    apply hu.mul_left_cancel
    linear_combination
      (a - b) * (2 * a + b) * (a - b - 2 * (2 * a + b)) * h₁ +
      (2 * a + b) * (a + b) * (2 * (2 * a + b) - (a + b)) * h (-1) +
      (a + b) * (a - b) * b * h 2
  exact ⟨ha, hu⟩

private lemma necessary {N t : ℕ} [NeZero N]
    (hd : ∀ {v : ℕ}, N ∣ 12 * v ^ 2 → t ∣ v)
    (hv : ∀ {x : ZMod N}, t ∣ x.val → 4 * x ^ 2 = 0 ∧ x ^ 3 = 0)
    (a b : ZMod N) (h : Good (a, b)) :
    t ∣ a.val ∧ IsUnit b := by
  obtain ⟨ha, hu⟩ := determinant _ _ h
  have ha' : t ∣ a.val := by
    apply hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_zmod_val]
    exact ha
  refine ⟨ha', ?_⟩
  let e : ZMod N := ↑hu.unit⁻¹
  have he : (a + b) * e = 1 := hu.mul_val_inv
  have nil : IsNilpotent (a * e) := ⟨3, by rw [mul_pow, (hv ha').2, zero_mul]⟩
  have hb : b * e = 1 - a * e := by linear_combination he
  exact (IsUnit.mul_iff.mp (hb.symm ▸ nil.isUnit_one_sub : IsUnit (b * e))).1

private lemma even_diff {N : ℕ} [NeZero N] (x : ZMod N) : ∃ k : ZMod N, x - x ^ 3 = 2 * k := by
  rcases Nat.even_or_odd x.val with ⟨n, hn⟩ | ⟨n, hn⟩
  · have e : x = (n : ZMod N) + n := by rw [← Nat.cast_add, ← hn, ZMod.natCast_zmod_val]
    exact ⟨n - 4 * (n : ZMod N) ^ 3, by rw [e]; ring⟩
  · have e : x = 2 * (n : ZMod N) + 1 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod N) hn
    exact ⟨-4 * (n : ZMod N) ^ 3 - 6 * (n : ZMod N) ^ 2 - 2 * n, by rw [e]; ring⟩

private lemma sufficient {N : ℕ} [NeZero N] (a b : ZMod N)
    (ha : 4 * a ^ 2 = 0 ∧ a ^ 3 = 0) (hb : IsUnit b) : Good (a, b) := by
  let z : ZMod N := ↑hb.unit⁻¹
  have hz : b * z = 1 := hb.mul_val_inv
  obtain ⟨h₂, h₃⟩ := ha
  refine ⟨-a * z ^ 3, z + 2 * a ^ 2 * z ^ 3, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := even_diff x
  dsimp only
  linear_combination
    z ^ 3 * (2 * x ^ 2 - x ^ 4) * h₃ +
    z ^ 3 * b * k * h₂ +
    (x - a * z * (b * z + 1) * x ^ 2) * hz +
    2 * a ^ 2 * z ^ 3 * b * hk

/-- The number of multiples of T among the M residues. -/
public abbrev C := 2 * 2010 ^ 9

private lemma small {k N t : ℕ} (h : k * t = N) (ht : 0 < t) (i : Fin k) : i.val * t < N := by
  rw [← h]
  exact Nat.mul_lt_mul_of_pos_right i.isLt ht

private noncomputable def parameters {k N t : ℕ} [NeZero N] (h : k * t = N) (ht : 0 < t)
    (hd : ∀ {v : ℕ}, N ∣ 12 * v ^ 2 → t ∣ v)
    (hv : ∀ {x : ZMod N}, t ∣ x.val → 4 * x ^ 2 = 0 ∧ x ^ 3 = 0) : (Fin k × (ZMod N)ˣ) ≃
    {ab : ZMod N × ZMod N // Good ab} where
  toFun u := ⟨(↑(u.1.val * t), ↑u.2), sufficient _ _ (hv (by
    rw [ZMod.val_natCast_of_lt (small h ht u.1)]
    exact dvd_mul_left _ _)) u.2.isUnit⟩
  invFun v := (⟨v.val.1.val / t, by
    rw [Nat.div_lt_iff_lt_mul ht, h]
    exact v.val.1.val_lt⟩, (necessary hd hv _ _ v.property).2.unit)
  left_inv u := by
    apply Prod.ext
    · apply Fin.ext
      change (↑(u.1.val * t) : ZMod N).val / t = u.1.val
      rw [ZMod.val_natCast_of_lt (small h ht u.1), Nat.mul_div_cancel _ ht]
    · exact Units.ext rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change (↑(v.val.1.val / t * t) : ZMod N) = v.val.1
      rw [Nat.div_mul_cancel (necessary hd hv _ _ v.property).1, ZMod.natCast_zmod_val]
    · rfl

private lemma count {k N t : ℕ} [NeZero N] (h : k * t = N) (ht : 0 < t)
    (hd : ∀ {v : ℕ}, N ∣ 12 * v ^ 2 → t ∣ v)
    (hv : ∀ {x : ZMod N}, t ∣ x.val → 4 * x ^ 2 = 0 ∧ x ^ 3 = 0) :
    Nat.card {ab : ZMod N × ZMod N // Good ab} = k * Nat.totient N := by
  rw [← Nat.card_congr (parameters h ht hd hv), Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

public theorem solution :
    Nat.card {ab : ZMod M × ZMod M // Good ab} =
      C * Nat.totient M := by
  have m : NeZero M := ⟨by decide⟩
  exact @count C M T m (by decide) (by decide) (@divisor) (@vanish)

end Bariz.Turkey.MO2010.P5
