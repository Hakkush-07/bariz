module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2000, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396239p2203313)

## Restatement

(a) Prove that for every positive integer $n$ the number of ordered pairs
of integers satisfying $x^2-xy+y^2=n$ is divisible by $3$.

(b) Find all such pairs for $n=727$.

## Solution

(a) The identity $2n=x^2+y^2+(x-y)^2$ bounds both coordinates, so there
are finitely many solutions. The transformation
$$
(x,y)\longmapsto(-y,x-y)\longmapsto(y-x,-x)\longmapsto(x,y)
$$
preserves the equation. Its only fixed point is $(0,0)$, excluded by
$n>0$. Thus the solutions occur in triples.

(b) We have
$$
(13x-31y)(13y-31x)=727xy-403(x^2-xy+y^2).
$$
Since $727$ is prime, after interchanging $x,y$ if necessary we may write
$13x-31y=727t$. Modulo $31$ this gives $x\equiv13t$, so for an integer $u$
$$
x=13t+31u,\qquad y=-18t+13u.
$$
Substitution gives $t^2+tu+u^2=1$. Since
$4=(2t+u)^2+3u^2=(t+2u)^2+3t^2$, we have $|t|,|u|\le1$.
Checking these values gives the pairs
$$
\pm(31,13),\qquad\pm(13,-18),\qquad\pm(18,31)
$$
and their transposes. All twelve work. $\square$
-/

namespace Bariz.Turkey.TST2000.P1

open Finset

public def Solutions (n : ℕ) : Set (ℤ × ℤ) :=
  {z | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = n}

public def pairs : Finset (ℤ × ℤ) :=
  {(31, 13), (-31, -13), (13, -18), (-13, 18), (18, 31), (-18, -31)}

private lemma finite (n : ℕ) : (Solutions n).Finite := by
  have f := Set.finite_Icc (-2 * (n : ℤ)) (2 * n)
  refine (f.prod f).subset ?_
  rintro ⟨x, y⟩ (h : x ^ 2 - x * y + y ^ 2 = (n : ℤ))
  have b : x ^ 2 + y ^ 2 ≤ 2 * n := by linarith [sq_nonneg (x - y)]
  change (-2 * (n : ℤ) ≤ x ∧ x ≤ 2 * n) ∧ (-2 * (n : ℤ) ≤ y ∧ y ≤ 2 * n)
  constructor <;> constructor <;> by_contra! bad <;> nlinarith [sq_nonneg x, sq_nonneg y]

private def rot (n : ℕ) : Solutions n ≃ Solutions n where
  toFun z := ⟨(-z.val.2, z.val.1 - z.val.2), by
    change (-z.val.2) ^ 2 - -z.val.2 * (z.val.1 - z.val.2) +
      (z.val.1 - z.val.2) ^ 2 = (n : ℤ)
    rw [← (show z.val.1 ^ 2 - z.val.1 * z.val.2 + z.val.2 ^ 2 = (n : ℤ) from z.property)]
    ring⟩
  invFun z := ⟨(z.val.2 - z.val.1, -z.val.1), by
    change (z.val.2 - z.val.1) ^ 2 - (z.val.2 - z.val.1) * -z.val.1 +
      (-z.val.1) ^ 2 = (n : ℤ)
    rw [← (show z.val.1 ^ 2 - z.val.1 * z.val.2 + z.val.2 ^ 2 = (n : ℤ) from z.property)]
    ring⟩
  left_inv := by rintro ⟨⟨x, y⟩, _⟩; simp
  right_inv := by rintro ⟨⟨x, y⟩, _⟩; simp

private lemma triples (n : ℕ) (hn : 0 < n) : 3 ∣ (Solutions n).ncard := by
  let := (finite n).fintype
  let w (z : Solutions n) : ℕ := if 0 < z.val.1 ∧ 0 ≤ z.val.2 then 1 else 0
  have each (z : Solutions n) : w z + w (rot n z) + w (rot n (rot n z)) = 1 := by
    obtain ⟨⟨x, y⟩, h⟩ := z
    change x ^ 2 - x * y + y ^ 2 = (n : ℤ) at h
    have nz : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! e
      simp [e.1, e.2] at h
      omega
    dsimp [w, rot]
    split_ifs <;> omega
  have s := sum_congr (s₁ := univ) rfl (fun z _ ↦ each z)
  rw [sum_add_distrib, sum_add_distrib, (rot n).sum_comp w,
    (rot n).sum_comp (fun z ↦ w (rot n z)), (rot n).sum_comp w, sum_const, card_univ,
    Set.fintypeCard_eq_ncard] at s
  simp at s
  exact ⟨∑ z, w z, by omega⟩

private lemma classify {x y : ℤ} (h : x ^ 2 - x * y + y ^ 2 = 727)
    (hd : 727 ∣ 13 * x - 31 * y) : (x, y) ∈ pairs := by
  obtain ⟨t, e⟩ := hd
  let u := -5 * x + 12 * y + 281 * t
  have ex : x = 13 * t + 31 * u := by unfold u; omega
  have ey : y = -18 * t + 13 * u := by unfold u; omega
  rw [ex, ey] at h ⊢
  have f : t ^ 2 + t * u + u ^ 2 = 1 := by linarith
  have a : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (t + 2 * u)]
  have b : -1 ≤ u ∧ u ≤ 1 := by
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (2 * t + u)]
  clear_value u
  obtain ⟨ta, tb⟩ := a
  obtain ⟨ua, ub⟩ := b
  interval_cases t <;> interval_cases u <;> norm_num at f <;> norm_num [pairs]

public theorem solution :
    (∀ n : ℕ, 0 < n → (Solutions n).Finite ∧ 3 ∣ (Solutions n).ncard) ∧
    (∀ x y : ℤ, x ^ 2 - x * y + y ^ 2 = 727 ↔ (x, y) ∈ pairs ∨ (y, x) ∈ pairs) := by
  refine ⟨fun n hn ↦ ⟨finite n, triples n hn⟩, fun x y ↦ ?_⟩
  constructor
  · intro h
    have hp : Prime (727 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 727)
    have hd : 727 ∣ (13 * x - 31 * y) * (13 * y - 31 * x) :=
      ⟨x * y - 403, by linarith⟩
    rcases hp.dvd_or_dvd hd with e | e
    · exact .inl (classify h e)
    · exact .inr (classify (by linarith) e)
  · simp only [pairs, mem_insert, mem_singleton, Prod.mk.injEq]
    rintro (h | h) <;> rcases h with (h | h | h | h | h | h) <;>
      obtain ⟨rfl, rfl⟩ := h <;> decide

end Bariz.Turkey.TST2000.P1
