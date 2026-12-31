module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2024, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3318989p30687475)

## Restatement

Find all positive real numbers $x,y,z$ such that
$$
\{23x+24y+25z,23y+24z+25x,23z+24x+25y\}
=\{x^5+y^5,y^5+z^5,z^5+x^5\}.
$$

## Solution

**Answer.** $x=y=z=\sqrt6$.

Write $m=\min(x,y,z)$, $M=\max(x,y,z)$ and $s=x+y+z$.
Subtracting $24s$ from the three numbers on the left gives $z-x,x-y,y-z$.
Hence any two of them differ by at most $2(M-m)$. On the right, omitting
$m^5$ and $M^5$ in turn from $x^5+y^5+z^5$ gives two values differing by
$M^5-m^5$. Thus
$$
M^4(M-m)\le M^5-m^5\le 2(M-m).
$$
If $M>m$, this gives $M^4\le 2$, so each number on the right is at most
$2M^5\le 4M$. But each on the left is at least $23M$, a contradiction.

Consequently $x=y=z$ and $72x=2x^5$. The only positive root is $\sqrt6$,
which indeed works. $\square$
-/

namespace Bariz.Turkey.JTST2024.P3

@[expose] public def SameSets (x y z : ℝ) : Prop :=
  ({23 * x + 24 * y + 25 * z, 23 * y + 24 * z + 25 * x, 23 * z + 24 * x + 25 * y} :
    Set ℝ) = {x ^ 5 + y ^ 5, y ^ 5 + z ^ 5, z ^ 5 + x ^ 5}

/-- No multiplicity assumption is needed, even when two entries agree. -/
lemma all_equal (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : SameSets x y z) : x = y ∧ y = z := by
  let m := min x (min y z)
  let M := max x (max y z)
  have lo : m ≤ x ∧ m ≤ y ∧ m ≤ z := by simp [m, min_le_iff]
  have hi : x ≤ M ∧ y ≤ M ∧ z ≤ M := by simp [M, le_max_iff]
  have hm : m ∈ ({x, y, z} : Set ℝ) := by
    simp only [m, min_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp
  have hM : M ∈ ({x, y, z} : Set ℝ) := by
    simp only [M, max_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp
  let t := x ^ 5 + y ^ 5 + z ^ 5
  let s := 24 * (x + y + z)
  have bounds (a : ℝ) (ha : a ∈ ({x, y, z} : Set ℝ)) :
      s - (M - m) ≤ t - a ^ 5 ∧ t - a ^ 5 ≤ s + (M - m) := by
    have mem : t - a ^ 5 ∈ ({x ^ 5 + y ^ 5, y ^ 5 + z ^ 5, z ^ 5 + x ^ 5} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> unfold t
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (by ring))
      · exact Or.inl (by ring)
    unfold SameSets at h
    rw [← h] at mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem
    unfold s
    rcases mem with h₁ | h₁ | h₁ <;> constructor <;> linarith
  by_cases equal : M ≤ m
  · constructor <;> linarith
  have pm : 0 < m := by simp [m, hx, hy, hz]
  have pM := hx.trans_le hi.1
  have lt := lt_of_not_ge equal
  have diff : M ^ 5 - m ^ 5 ≤ 2 * (M - m) := by
    linarith only [(bounds m hm).2, (bounds M hM).1]
  have small : M ^ 4 ≤ 2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
    linarith only [diff, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pm.le lt.le 4) pm.le]
  have sum : M ≤ x + y + z := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with e | e | e <;> linarith
  have lower := (bounds M hM).1
  unfold t s at lower
  exfalso
  linarith [pow_le_pow_left₀ hx.le hi.1 5, pow_le_pow_left₀ hy.le hi.2.1 5,
    pow_le_pow_left₀ hz.le hi.2.2 5, mul_le_mul_of_nonneg_right small pM.le]

public theorem solution (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    SameSets x y z ↔ x = √6 ∧ y = √6 ∧ z = √6 := by
  have root : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := all_equal x y z hx hy hz h
    simp [SameSets] at h
    have fourth : x ^ 4 = 36 := by
      apply mul_right_cancel₀ hx.ne'
      linarith
    have eq : x = √6 := by
      apply (sq_eq_sq₀ hx.le (by positivity)).mp
      rw [root]
      nlinarith [sq_nonneg x]
    exact ⟨eq, eq, eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have eq : 23 * √6 + 24 * √6 + 25 * √6 = √6 ^ 5 + √6 ^ 5 := by
      rw [show √6 ^ 5 = (√6 ^ 2) ^ 2 * √6 by ring, root]
      ring
    simp [SameSets, eq]

end Bariz.Turkey.JTST2024.P3
