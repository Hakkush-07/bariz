module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2022, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802473p24692999)

## Restatement

For a real number $a$, let $\lfloor a\rfloor$ denote the greatest
integer not exceeding $a$. Find all positive real numbers $x$ satisfying
$$
x\lfloor x\rfloor+2022=\lfloor x^2\rfloor.
$$

## Solution

Write $x=m+t$ with $m=\lfloor x\rfloor$ and $0\le t<1$.
Since the right hand side is an integer, $mt$ is an integer too. Hence
$$
\lfloor x^2\rfloor=m^2+2mt+\lfloor t^2\rfloor=m^2+2mt.
$$
It follows that $mt=2022$, so $m>2022$. Conversely, for any integer
$m>2022$ we may take $t=2022/m$ and all steps are reversible.
Thus the solutions are
$$
x=m+\frac{2022}{m},\qquad m=2023,2024,\ldots.\quad\square
$$
-/

namespace Bariz.Turkey.JTST2022.P2

private lemma square_floor {x : ℝ} {m t : ℤ} (hm : ⌊x⌋ = m)
    (ht : (m : ℝ) * (x - m) = t) : ⌊x ^ 2⌋ = m ^ 2 + 2 * t := by
  obtain ⟨a, b⟩ := Int.floor_eq_iff.mp hm
  have small : (x - m) ^ 2 < 1 := by nlinarith
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith [sq_nonneg (x - m)]

public theorem classification (N : ℤ) (hN : 0 < N) (x : ℝ) :
    (0 < x ∧ x * ⌊x⌋ + N = (⌊x ^ 2⌋ : ℝ)) ↔
      ∃ m : ℤ, N < m ∧ x = m + (N : ℝ) / m := by
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨hx, eq⟩
    let m := ⌊x⌋
    let t := ⌊x ^ 2⌋ - N - m ^ 2
    have ht : (m : ℝ) * (x - m) = t := by
      unfold t m
      push_cast
      linarith
    have hf := square_floor rfl ht
    have hn : (m : ℝ) * (x - m) = N := by
      have e := congrArg (fun z : ℤ => (z : ℝ)) hf
      push_cast at e
      change x * m + N = (⌊x ^ 2⌋ : ℝ) at eq
      linarith
    have hm : 0 < (m : ℝ) := by
      apply pos_of_mul_pos_left _ (sub_nonneg.mpr (Int.floor_le x))
      rwa [hn]
    have lt : (N : ℝ) < m := by
      rw [← hn]
      have b : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
      exact mul_lt_of_lt_one_right hm (by linarith)
    refine ⟨m, by exact_mod_cast lt, ?_⟩
    rw [← sub_eq_iff_eq_add', eq_div_iff hm.ne', mul_comm]
    exact hn
  · rintro ⟨m, hm, rfl⟩
    have lt : (N : ℝ) < m := by exact_mod_cast hm
    have mp := pos.trans lt
    have floor : ⌊(m : ℝ) + N / m⌋ = m := by
      rw [Int.floor_eq_iff]
      exact ⟨le_add_of_nonneg_right (by positivity),
        add_lt_add_right ((div_lt_one mp).mpr lt) _⟩
    have ht : (m : ℝ) * (m + N / m - m) = N := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ mp.ne']
    refine ⟨by positivity, ?_⟩
    rw [floor, square_floor floor ht]
    push_cast
    field_simp
    ring

public theorem solution (x : ℝ) :
    (0 < x ∧ x * ⌊x⌋ + 2022 = (⌊x ^ 2⌋ : ℝ)) ↔
      ∃ m : ℤ, 2022 < m ∧ x = m + (2022 : ℝ) / m := by
  simpa using classification 2022 (by decide) x

end Bariz.Turkey.JTST2022.P2
