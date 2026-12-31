module

public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Divisors

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Mathematical Olympiad 2024, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3463947p33476797)

## Restatement

Let $1=d_1<d_2<\cdots<d_k=n$ be all the positive divisors of a positive integer
$n$ with $k\ge 7$. Find all $n$ satisfying
$$
2d_2+d_4+d_5=d_7,\qquad d_3d_6d_7=n,\qquad (d_6+d_7)^2=n+1.
$$

## Solution

**Answer.** $n=2024$.

If $n$ were odd, the first equation would equate an even number to an odd one.
Thus $n$ is even and $n+1$ is an odd square, so $8\mid n$. In particular $d_2=2$
and $d_3\le 4$. On the other hand,
$$
d_3d_6d_7=n=4d_6d_7+(d_7-d_6)^2-1\ge 4d_6d_7.
$$
Hence $d_3=4$ and $d_7=d_6+1$. Put $m=d_6$. The equations now give
$$
n=4m(m+1),\qquad m=d_4+d_5+3\ge 14.
$$

Both $8$ and half the even number among $m,m+1$ are divisors strictly between
$4$ and $m$. If they coincide, $m=15$ or $16$. Otherwise they are $d_4,d_5$
in some order, so $m=11+\lceil m/2\rceil$, giving $m=22$ or $23$.

Since $d_3=4$, we have $3\nmid n$, ruling out $15$ and $23$. If $m=16$,
then $d_4+d_5=13$ and one of them is $8$. The other would be $5$, which
does not divide $4\cdot16\cdot17$. Thus $m=22$ and $n=2024$.
Its first seven divisors are $1,2,4,8,11,22,23$, which satisfy all three equations.
$\square$
-/

namespace Bariz.Turkey.MO2024.P4

/-- The first seven entries must form a prefix of the sorted divisor list.
This also excludes $n=0$ and numbers with fewer than seven divisors. -/
@[expose] public def IsSolution (n : ℕ) : Prop :=
  ∃ d₂ d₃ d₄ d₅ d₆ d₇ : ℕ,
    [1, d₂, d₃, d₄, d₅, d₆, d₇] <+: n.divisors.sort ∧
    2 * d₂ + d₄ + d₅ = d₇ ∧
    d₃ * d₆ * d₇ = n ∧
    (d₆ + d₇) ^ 2 = n + 1

variable {n d₂ d₃ d₄ d₅ d₆ d₇ : ℕ}

/-- A prefix containing $d$ contains every divisor up to $d$. -/
lemma dvd_iff_mem_prefix {l : List ℕ} {d x : ℕ} (hpre : l <+: n.divisors.sort)
    (hd : d ∈ l) (hx : x ≤ d) : x ∣ n ↔ x ∈ l := by
  have mem (y) (hy : y ∈ l) : y ∈ n.divisors :=
    (Finset.mem_sort _).mp (hpre.subset hy)
  refine ⟨fun h => ?_, fun h => Nat.dvd_of_mem_divisors (mem x h)⟩
  have hn := Nat.ne_zero_of_mem_divisors (mem d hd)
  have hx' : x ∈ n.divisors.sort := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨h, hn⟩)
  obtain ⟨tail, eq⟩ := hpre
  have sorted := n.divisors.sortedLT_sort.pairwise
  rw [← eq] at sorted hx'
  exact (List.mem_append.mp hx').resolve_right fun ht =>
    hx.not_gt ((List.pairwise_append.mp sorted).2.2 d hd x ht)

lemma small_divisor (hpre : [1, d₂, d₃, d₄, d₅, d₆, d₇] <+: n.divisors.sort)
    (x : ℕ) (hx : x ≤ d₇) :
    x ∣ n ↔ x = 1 ∨ x = d₂ ∨ x = d₃ ∨ x = d₄ ∨ x = d₅ ∨ x = d₆ ∨ x = d₇ := by
  rw [dvd_iff_mem_prefix hpre (d := d₇) (by simp) hx]
  simp

lemma eight_dvd (h₄ : d₄ ∣ n) (h₅ : d₅ ∣ n) (h₇ : d₇ ∣ n)
    (sum : 2 * d₂ + d₄ + d₅ = d₇) (square : (d₆ + d₇) ^ 2 = n + 1) : 8 ∣ n := by
  have even : 2 ∣ n := by
    have one_even : 2 ∣ d₄ ∨ 2 ∣ d₅ ∨ 2 ∣ d₇ := by omega
    rcases one_even with h | h | h
    · exact h.trans h₄
    · exact h.trans h₅
    · exact h.trans h₇
  -- The only odd square modulo 8 is 1.
  have h := Nat.pow_mod (d₆ + d₇) 2 8
  rw [square] at h
  have lt := Nat.mod_lt (d₆ + d₇) (by decide : 0 < 8)
  interval_cases (d₆ + d₇) % 8 <;> norm_num at h <;> omega

/-- The positive gap between $d_6$ and $d_7$ forces equality in $d_3\le 4$. -/
lemma consecutive (le : d₃ ≤ 4) (pos : 0 < d₆) (lt : d₆ < d₇)
    (prod : d₃ * d₆ * d₇ = n) (square : (d₆ + d₇) ^ 2 = n + 1) :
    d₃ = 4 ∧ d₇ = d₆ + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have lower : 4 * d₆ * (d₆ + t + 1) ≤ n := by
    nlinarith only [square, Nat.zero_le t, Nat.zero_le (t ^ 2)]
  rw [← prod] at lower
  have ge := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right lower (Nat.succ_pos _)) pos
  have eq := le_antisymm le ge
  rw [← prod, eq] at square
  exact ⟨eq, by nlinarith only [square, Nat.zero_le (t ^ 2)]⟩

/-- Only two divisors, $x=d_4$ and $y=d_5$, lie strictly between $4$ and $m=d_6$. -/
lemma sixth_divisor {x y m : ℕ} (hpre : [1, 2, 4, x, y, m, m + 1] <+: n.divisors.sort)
    (hx : 4 < x) (hxy : x < y) (eight : 8 ∣ n)
    (sum : 2 * 2 + x + y = m + 1) (prod : 4 * m * (m + 1) = n) : m = 22 := by
  have lower : 14 ≤ m := by omega
  have small := small_divisor hpre
  have hm := (small m (by omega)).mpr (by simp)
  have hm' := (small (m + 1) le_rfl).mpr (by simp)
  -- Half the even member of the consecutive pair is a divisor between 4 and m.
  let t := (m + 1) / 2
  have half : t ∣ n := by
    have even : m = t * 2 ∨ m + 1 = t * 2 := by omega
    rcases even with h | h
    · exact dvd_trans (show t ∣ m from ⟨2, h⟩) hm
    · exact dvd_trans (show t ∣ m + 1 from ⟨2, h⟩) hm'
  have h8 : 8 = x ∨ 8 = y := by
    have := (small 8 (by omega)).mp eight
    omega
  have ht : t = x ∨ t = y := by
    have := (small t (by omega)).mp half
    omega
  have candidates : m = 15 ∨ m = 16 ∨ m = 22 ∨ m = 23 := by omega
  -- Neither m nor m+1 can be divisible by 3.
  have no3 : ¬3 ∣ n := by
    rw [small 3 (by omega)]
    omega
  have left : ¬3 ∣ m := fun h => no3 (h.trans hm)
  have right : ¬3 ∣ m + 1 := fun h => no3 (h.trans hm')
  have remaining : m = 16 ∨ m = 22 := by omega
  refine remaining.resolve_left fun h => ?_
  have five : 5 ∣ n := (small 5 (by omega)).mpr (by omega)
  rw [← prod, h] at five
  exact (by decide : ¬5 ∣ 4 * 16 * (16 + 1)) five

lemma unique (h : IsSolution n) : n = 2024 := by
  obtain ⟨a, b, x, y, m, r, hpre, sum, prod, square⟩ := h
  have order := n.divisors.sortedLT_sort.pairwise.sublist hpre.sublist
  simp only [List.pairwise_cons_cons_iff_of_trans, List.pairwise_singleton, and_true] at order
  have small := small_divisor hpre
  have eight := eight_dvd ((small x (by omega)).mpr (by simp))
    ((small y (by omega)).mpr (by simp)) ((small r le_rfl).mpr (by simp)) sum square
  have two := (small 2 (by omega)).mp (dvd_trans (by decide : 2 ∣ 8) eight)
  have four := (small 4 (by omega)).mp (dvd_trans (by decide : 4 ∣ 8) eight)
  have ha : a = 2 := by omega
  subst a
  obtain ⟨rfl, rfl⟩ := consecutive (by omega) (by omega) (by omega) prod square
  have hm := sixth_divisor hpre (by omega) (by omega) eight sum prod
  rw [← prod, hm]

/-- Check only through 23. All larger divisors follow this prefix in increasing order. -/
lemma first_seven_2024 : [1, 2, 4, 8, 11, 22, 23] <+: (2024 : ℕ).divisors.sort := by
  let first := [1, 2, 4, 8, 11, 22, 23]
  change first <+: _
  have check (d : ℕ) (hd : d ≤ 23) : d ∣ 2024 ↔ d ∈ first := by
    interval_cases d <;> decide
  have bound (d : ℕ) (hd : d ∈ first) : d ≤ 23 := by
    simp only [first, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  let rest := {d ∈ (2024 : ℕ).divisors | 23 < d}
  refine ⟨rest.sort, List.SortedLT.eq_of_mem_iff ?_ (Finset.sortedLT_sort _) ?_⟩
  · refine List.sortedLT_iff_pairwise.mpr (List.pairwise_append.mpr
      ⟨by decide, rest.sortedLT_sort.pairwise, ?_⟩)
    intro x hx y hy
    exact lt_of_le_of_lt (bound x hx) (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2
  · intro d
    rw [List.mem_append, Finset.mem_sort, Finset.mem_sort, Finset.mem_filter, Nat.mem_divisors]
    by_cases hd : d ≤ 23
    · simp [← check d hd, hd.not_gt]
    · have absent : d ∉ first := fun h => hd (bound d h)
      simp [absent, Nat.lt_of_not_ge hd]

/-- The unique solution is $2024$. -/
public theorem solution (n : ℕ) : IsSolution n ↔ n = 2024 := by
  refine ⟨unique, ?_⟩
  rintro rfl
  exact ⟨2, 4, 8, 11, 22, 23, first_seven_2024, rfl, rfl, rfl⟩

end Bariz.Turkey.MO2024.P4
