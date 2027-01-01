module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1994, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396466p2204696)

## Restatement

Find all pairs of integers $(a,b)$ such that
$$ab\mid a^2+b^2+3.$$

## Solution

Generate triples $(k,x,y)$ starting from $(5,1,1)$ and $(4,2,1)$.
Allow either of the operations
$$
(k,x,y)\longmapsto(k,y,x),\qquad
(k,x,y)\longmapsto(k,ky-x,y).
$$
All the answers are the pairs $(\pm x,\pm y)$ thus obtained, with
independent signs. Indeed, the two operations preserve
$$x^2+y^2+3=kxy,$$
and are their own inverses.

Conversely, neither entry of a solution can vanish. Take absolute values
and interchange them if necessary to get $x\ge y>0$. If $x=y$, then
$(k-2)x^2=3$, so $x=y=1$ and $k=5$. If $x>y$ and $x=2$, we have
$y=1$ and $k=4$. Otherwise $x>y$ and $x\ge3$. The other root
$u=ky-x$ satisfies
$$0<xu=y^2+3\le(x-1)^2+3<x^2.$$
Replacing $x$ by $u$ reduces the sum of the entries. By descent every
positive solution reaches one of the two starting triples. $\square$
-/

namespace Bariz.Turkey.TST1994.P6

public inductive Generated : ℤ → ℤ → ℤ → Prop where
  | first : Generated 5 1 1
  | second : Generated 4 2 1
  | swap {k x y} : Generated k x y → Generated k y x
  | jump {k x y} : Generated k x y → Generated k (k * y - x) y

private def Eqn (k x y : ℤ) : Prop := x ^ 2 + y ^ 2 + 3 = x * y * k

private lemma jump {k x y : ℤ} (h : Eqn k x y) : Eqn k (k * y - x) y := by
  unfold Eqn at *
  linear_combination h

private lemma swap {k x y : ℤ} (h : Eqn k x y) : Eqn k y x := by
  unfold Eqn at *
  linear_combination h

private lemma sound {k x y : ℤ} (h : Generated k x y) : Eqn k x y := by
  induction h with
  | first => unfold Eqn; norm_num
  | second => unfold Eqn; norm_num
  | swap _ ih => exact swap ih
  | jump _ ih => exact jump ih

private lemma ordered {k x y : ℤ} (hy : 0 < y) (le : y ≤ x) (h : Eqn k x y)
    (ih : ∀ u : ℤ, 0 < u → u < x → Eqn k u y → Generated k u y) :
    Generated k x y := by
  have eq := h
  unfold Eqn at eq
  by_cases same : x = y
  · subst y
    have d : x ^ 2 ∣ 3 := ⟨k - 2, by linear_combination eq⟩
    have sm := Int.le_of_dvd (by decide : (0 : ℤ) < 3) d
    have e : x = 1 := by
      by_contra ne
      nlinarith [show 2 ≤ x by omega]
    subst x
    have : k = 5 := by linarith
    subst k
    exact Generated.first
  by_cases two : x = 2
  · have : y = 1 := by omega
    subst x y
    have : k = 4 := by linarith
    subst k
    exact Generated.second
  let u := k * y - x
  have prod : x * u = y ^ 2 + 3 := by
    unfold u
    linear_combination -eq
  have pos : 0 < u := by
    by_contra! neg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x) neg]
  have lt : u < x := by
    by_contra! big
    have sq : y ^ 2 ≤ (x - 1) ^ 2 := by nlinarith [show y ≤ x - 1 by omega]
    nlinarith [mul_le_mul_of_nonneg_left big (by omega : 0 ≤ x), show 3 ≤ x by omega]
  have g := (ih u pos lt (jump h)).jump
  rwa [show k * y - u = x by unfold u; ring] at g

private lemma complete {k x y : ℤ} (hx : 0 < x) (hy : 0 < y) (h : Eqn k x y)
    (n : ℕ) (bound : x + y ≤ n) : Generated k x y := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    rcases le_total y x with le | le
    · exact ordered hy le h fun _ hu lt e ↦ ih hu hy e (by omega)
    · exact (ordered hx le (swap h) fun _ hu lt e ↦ ih hu hx e (by omega)).swap

public theorem solution (a b : ℤ) :
    a * b ∣ a ^ 2 + b ^ 2 + 3 ↔ ∃ k : ℤ, Generated k |a| |b| := by
  rw [← abs_dvd, abs_mul, ← sq_abs a, ← sq_abs b]
  constructor
  · rintro ⟨k, h⟩
    have pos : 0 < |a| * |b| * k := by rw [← h]; nlinarith
    have ha : 0 < |a| := (abs_nonneg a).lt_of_ne fun e ↦ by
      rw [← e, zero_mul, zero_mul] at pos
      omega
    have hb : 0 < |b| := (abs_nonneg b).lt_of_ne fun e ↦ by
      rw [← e, mul_zero, zero_mul] at pos
      omega
    exact ⟨k, complete ha hb h (|a| + |b|).toNat (by omega)⟩
  · rintro ⟨k, h⟩
    exact ⟨k, sound h⟩

end Bariz.Turkey.TST1994.P6
