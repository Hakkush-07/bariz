module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1989, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553571p3216002)

## Restatement

Fix points $A_1$ and $A_2$ on circles $C_1$ and $C_2$, respectively.
Choose $P_i\ne A_i$ on $C_i$ for $i=1,2$ so that the chords
$A_1P_1$ and $A_2P_2$ are parallel. Find the locus of the midpoint
$M$ of $P_1P_2$.

## Solution

Let $O$ and $N$ be the midpoints of the two centers $O_1,O_2$ and of
$A_1,A_2$, respectively. If $O=N$, the locus is the single point $O$.
Otherwise it is the circle of center $O$ and radius $ON$, omitting the
reflections of $N$ in the lines through $O$ parallel to $O_1A_1$ and
$O_2A_2$. The two omitted points may coincide. They correspond to
tangents, which are excluded because each chord must have positive length.

Represent the vectors $O_1A_1,O_2A_2,O_1P_1,O_2P_2$ by complex numbers
$x,y,p,q$. Then $n=(x+y)/2$ and $m=(p+q)/2$ represent $ON,OM$.
Since $|p|=|x|$, we have
$$
\frac{p-x}{\overline{p-x}}=-\frac p{\bar x}.
$$
The analogous identity holds for $q,y$. The two chords are parallel
exactly when the left sides agree. Equivalently,
$p=w\bar x$ and $q=w\bar y$ for some $|w|=1$. Thus $m=w\bar n$.

If $n=0$, this forces $m=0$, attained by taking both diameters.
Otherwise each point of the circle determines $w=m/\bar n$ uniquely.
Taking $p=w\bar x$ and $q=w\bar y$ works unless $w=x/\bar x$ or
$w=y/\bar y$, when a chord collapses. These give exactly the two
reflections described above. $\square$
-/

namespace Bariz.Turkey.TST1989.P3

open Complex
open scoped ComplexConjugate

@[expose] public def Attained (x y m : ℂ) : Prop :=
  ∃ p q : ℂ, normSq p = normSq x ∧ normSq q = normSq y ∧ p ≠ x ∧ q ≠ y ∧
    (p - x) * conj (q - y) = (q - y) * conj (p - x) ∧ m = (p + q) / 2

private lemma chord {p x : ℂ} (hp : normSq p = normSq x) :
    p * conj (p - x) = -(p - x) * conj x := by
  rw [map_sub, mul_sub, mul_conj, hp, ← mul_conj]
  ring

private lemma parallel {x y p q : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : normSq p = normSq x) (hq : normSq q = normSq y) (px : p ≠ x) (qy : q ≠ y) :
    (p - x) * conj (q - y) = (q - y) * conj (p - x) ↔ p * conj y = q * conj x := by
  have key : (p * conj y - q * conj x) * (conj (p - x) * conj (q - y)) =
      ((p - x) * conj (q - y) - (q - y) * conj (p - x)) * (-(conj x * conj y)) := by
    linear_combination conj y * conj (q - y) * chord hp - conj x * conj (p - x) * chord hq
  have nz {z : ℂ} (h : z ≠ 0) : conj z ≠ 0 := (map_ne_zero _).mpr h
  have left := mul_ne_zero (nz (sub_ne_zero.mpr px)) (nz (sub_ne_zero.mpr qy))
  have right := neg_ne_zero.mpr (mul_ne_zero (nz hx) (nz hy))
  have e := congrArg (fun z : ℂ => z = 0) key.symm
  simpa only [mul_eq_zero, left, right, or_false, sub_eq_zero] using Iff.of_eq e

private lemma midpoint (w x y : ℂ) :
    (w * conj x + w * conj y) / 2 = w * conj ((x + y) / 2) := by
  rw [map_div₀, map_add, map_ofNat]
  ring

public theorem solution {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (m : ℂ) :
    let n := (x + y) / 2
    Attained x y m ↔ normSq m = normSq n ∧
      (n = 0 ∨ (m * conj x ≠ x * conj n ∧ m * conj y ≠ y * conj n)) := by
  intro n
  have nx : conj x ≠ 0 := (map_ne_zero _).mpr hx
  constructor
  · rintro ⟨p, q, hp, hq, px, qy, line, rfl⟩
    let w := p / conj x
    have wp : w * conj x = p := div_mul_cancel₀ _ nx
    have wq : w * conj y = q := by
      unfold w
      rw [div_mul_eq_mul_div, (parallel hx hy hp hq px qy).mp line]
      exact mul_div_cancel_right₀ _ nx
    have hw : normSq w = 1 := by
      unfold w
      rw [normSq_div, normSq_conj, hp, div_self (mt normSq_eq_zero.mp hx)]
    have hm : (p + q) / 2 = w * conj n := by
      rw [← wp, ← wq]
      exact midpoint w x y
    refine ⟨by rw [hm, normSq_mul, normSq_conj, hw, one_mul], ?_⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    have nz : conj n ≠ 0 := (map_ne_zero _).mpr hn
    rw [hm, mul_right_comm w (conj n) (conj x), wp, mul_right_comm w (conj n) (conj y), wq]
    exact Or.inr ⟨fun h => px (mul_right_cancel₀ nz h), fun h => qy (mul_right_cancel₀ nz h)⟩
  · rintro ⟨circle, cases⟩
    rcases cases with hn | ⟨ex, ey⟩
    · have hm : m = 0 := normSq_eq_zero.mp (circle.trans (normSq_eq_zero.mpr hn))
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have sum : x + y = 0 := (div_eq_zero_iff.mp hn).resolve_right h2
      have op : y = -x := eq_neg_of_add_eq_zero_right sum
      have opp {z : ℂ} (hz : z ≠ 0) : -z ≠ z := fun h =>
        mul_ne_zero h2 hz (by linear_combination -h)
      refine ⟨-x, -y, by simp, by simp, opp hx, opp hy, ?_, ?_⟩
      · rw [op, show - -x - -x = -(-x - x) by ring, map_neg]
        ring
      · rw [op, hm]
        ring
    · have hn : n ≠ 0 := by
        intro h
        have hm := normSq_eq_zero.mp (circle.trans (normSq_eq_zero.mpr h))
        exact ex (by rw [hm, h, map_zero, zero_mul, mul_zero])
      have nz : conj n ≠ 0 := (map_ne_zero _).mpr hn
      let w := m / conj n
      have hw : normSq w = 1 := by
        unfold w
        rw [normSq_div, normSq_conj, circle, div_self (mt normSq_eq_zero.mp hn)]
      have valid (z : ℂ) : normSq (w * conj z) = normSq z := by
        rw [normSq_mul, normSq_conj, hw, one_mul]
      have distinct (z : ℂ) (h : m * conj z ≠ z * conj n) : w * conj z ≠ z := by
        unfold w
        rw [div_mul_eq_mul_div, Ne, div_eq_iff nz]
        exact h
      have px := distinct x ex
      have qy := distinct y ey
      refine ⟨_, _, valid x, valid y, px, qy, ?_, ?_⟩
      · exact (parallel hx hy (valid x) (valid y) px qy).mpr (mul_right_comm _ _ _)
      · rw [midpoint]
        exact (div_mul_cancel₀ _ nz).symm

end Bariz.Turkey.TST1989.P3
