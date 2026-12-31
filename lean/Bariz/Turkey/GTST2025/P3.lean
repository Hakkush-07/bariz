module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Turkey EGMO Team Selection Test 2025, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3496647p33954182)

## Restatement

For a positive integer $n$, let $S_n$ be the set of positive integers
at most $n$ and coprime to $n$. Let $f(n)$ be the least number of
arithmetic progressions into which $S_n$ can be partitioned.
A single term counts as an arithmetic progression.

Prove that there are infinitely many pairs of integers $(a,b)$ with
$a,b>2025$, $a\mid b$ and $f(a)\nmid f(b)$.

## Solution

Take a prime $p>8$. The set $S_{2p}$ consists of the odd numbers below $2p$ except
for $p$. Likewise, $S_{4p}$ consists of the odd numbers below $4p$ except for $p$
and $3p$. Splitting at the missing numbers gives two and three progressions
of step two, respectively.

Why can't we use fewer parts? Suppose we have at most two progressions. For each
missing odd number $t$, the three numbers
$$
t-8,\quad t-6,\quad t-4
$$
are present. Two of them, say $x<y$, lie in the same progression. In all three
cases $y-x$ divides $t-x$, so the common difference also divides $t-x$.
If this progression reached or passed $t$, it would contain $t$.

In $S_{2p}$ we therefore need one part ending before $p$ and another containing
$p+2$. In $S_{4p}$ we get a part ending before $p$ and a part ending before $3p$.
These are distinct since the second contains a number at least $3p-8>p$.
The number $3p+2$ belongs to neither, so we need a third part.

Thus $f(2p)=2$ and $f(4p)=3$. Since $2p\mid 4p$ and $2\nmid 3$, the pairs
$(2p,4p)$ work for arbitrarily large primes $p$, whatever lower bound we choose.
$\square$
-/

namespace Bariz.Turkey.GTST2025.P3

@[expose] public def S (n : ℕ) : Set ℕ := {x | 1 ≤ x ∧ x ≤ n ∧ x.Coprime n}

/-- A nonempty finite arithmetic progression consists of all the integers
in an interval that have a fixed residue modulo a positive step. -/
@[expose] public def IsAP (A : Set ℕ) : Prop :=
  A.Nonempty ∧ ∃ l u r d : ℕ, 0 < d ∧ ∀ x, x ∈ A ↔ l ≤ x ∧ x < u ∧ x ≡ r [MOD d]

/-- The parts are indexed by `Fin k`, so the partition has exactly k parts. -/
public structure Partition (n : ℕ) {k : ℕ} (A : Fin k → Set ℕ) : Prop where
  progression : ∀ i, IsAP (A i)
  cover : ∀ x, x ∈ S n ↔ ∃ i, x ∈ A i
  disjoint : ∀ i j x, x ∈ A i → x ∈ A j → i = j

/-- The possible numbers of parts in a partition of `S n`. -/
@[expose] public def sizes (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ A : Fin k → Set ℕ, Partition n A}

@[expose] public noncomputable def f (n : ℕ) : ℕ := sInf (sizes n)

variable {n k p x y z t : ℕ} {A : Fin k → Set ℕ}

lemma singleton_ap (x : ℕ) : IsAP {x} := by
  refine ⟨⟨x, rfl⟩, x, x + 1, 0, 1, by decide, ?_⟩
  intro y
  simp [Nat.ModEq]
  omega

/-- The partition into singletons guarantees that the minimum is attained. -/
public theorem f_isLeast (hn : 0 < n) : IsLeast (sizes n) (f n) := by
  have fin : (S n).Finite := (Set.finite_Icc 1 n).subset fun _ hx => ⟨hx.1, hx.2.1⟩
  let : Fintype (S n) := fin.fintype
  let e := (Fintype.equivFin (S n)).symm
  have one : 1 ∈ S n := ⟨le_rfl, hn, Nat.coprime_one_left n⟩
  have pos : 0 < Fintype.card (S n) := Fintype.card_pos_iff.mpr ⟨⟨1, one⟩⟩
  have exists_size : (sizes n).Nonempty := by
    refine ⟨_, pos, fun i => {(e i).val}, ?_, ?_, ?_⟩
    · exact fun i => singleton_ap _
    · intro x
      constructor
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      · rintro ⟨i, hi⟩
        rw [Set.mem_singleton_iff] at hi
        exact hi.symm ▸ (e i).property
    · intro i j x hi hj
      rw [Set.mem_singleton_iff] at hi hj
      exact e.injective (Subtype.ext (hi.symm.trans hj))
  exact ⟨Nat.sInf_mem exists_size, fun _ h => Nat.sInf_le h⟩

/-- The only odd multiples of p in the range under consideration are p and 3p. -/
lemma odd_multiples (hp : p.Prime) (lo : 1 ≤ x) (hi : x ≤ 4 * p) (odd : x % 2 = 1) :
    p ∣ x ↔ x = p ∨ x = 3 * p := by
  constructor
  · rintro ⟨m, rfl⟩
    rw [Nat.mul_comm 4] at hi
    have hm : m ≤ 4 := Nat.le_of_mul_le_mul_left hi hp.pos
    interval_cases m <;> omega
  · rintro (rfl | rfl)
    · exact dvd_refl _
    · exact Nat.dvd_mul_left _ _

lemma mem_four (hp : p.Prime) :
    x ∈ S (4 * p) ↔ 1 ≤ x ∧ x < 4 * p ∧ x % 2 = 1 ∧ x ≠ p ∧ x ≠ 3 * p := by
  have four : x.Coprime 4 ↔ x % 2 = 1 := by
    rw [show 4 = 2 * 2 from rfl, Nat.coprime_mul_iff_right, and_self,
      Nat.coprime_two_right, Nat.odd_iff]
  change 1 ≤ x ∧ x ≤ 4 * p ∧ x.Coprime (4 * p) ↔ _
  rw [Nat.coprime_mul_iff_right, four, Nat.coprime_comm (m := p), hp.coprime_iff_not_dvd]
  constructor
  · rintro ⟨lo, hi, odd, nd⟩
    rw [odd_multiples hp lo hi odd] at nd
    omega
  · rintro ⟨lo, hi, odd, ne, ne'⟩
    rw [odd_multiples hp lo hi.le odd]
    omega

lemma mem_two (hp : p.Prime) :
    x ∈ S (2 * p) ↔ 1 ≤ x ∧ x < 2 * p ∧ x % 2 = 1 ∧ x ≠ p := by
  have initial : x ∈ S (2 * p) ↔ x ≤ 2 * p ∧ x ∈ S (4 * p) := by
    simp only [S, Set.mem_ofPred_eq, show 4 = 2 * 2 from rfl, Nat.coprime_mul_iff_right]
    omega
  rw [initial, mem_four hp]
  omega

/-- A consecutive block of odd numbers in the half-open interval [l,u). -/
def block (l u : ℕ) : Set ℕ := {x | l ≤ x ∧ x < u ∧ x % 2 = 1}

lemma block_ap {l u : ℕ} (h : (block l u).Nonempty) : IsAP (block l u) :=
  ⟨h, l, u, 1, 2, by decide, fun _ => Iff.rfl⟩

lemma two_blocks (hp : p.Prime) (big : 8 < p) : 2 ∈ sizes (2 * p) := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨by decide, ![block 1 p, block (p + 1) (2 * p)], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact block_ap ⟨1, by simp [block]; omega⟩
    · exact block_ap ⟨p + 2, by simp [block]; omega⟩
  · intro x
    simp [mem_two hp, Fin.exists_fin_succ, block]
    omega
  · intro i j x
    fin_cases i <;> fin_cases j <;> simp [block] <;> omega

lemma three_blocks (hp : p.Prime) (big : 8 < p) : 3 ∈ sizes (4 * p) := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨by decide, ![block 1 p, block (p + 1) (3 * p), block (3 * p + 1) (4 * p)],
    ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact block_ap ⟨1, by simp [block]; omega⟩
    · exact block_ap ⟨p + 2, by simp [block]; omega⟩
    · exact block_ap ⟨3 * p + 2, by simp [block]; omega⟩
  · intro x
    simp [mem_four hp, Fin.exists_fin_succ, block]
    omega
  · intro i j x
    fin_cases i <;> fin_cases j <;> simp [block] <;> omega

/-- If two terms line up with a missing term, the progression must stop before it. -/
lemma IsAP.stops_before {B : Set ℕ} (ap : IsAP B) (hole : t ∉ B)
    (hx : x ∈ B) (hy : y ∈ B) (xy : x ≤ y) (xt : x ≤ t) (div : y - x ∣ t - x) :
    ∀ z ∈ B, z < t := by
  obtain ⟨_, l, u, r, d, _, mem⟩ := ap
  obtain ⟨lx, _, mx⟩ := (mem x).mp hx
  have my := ((mem y).mp hy).2.2
  have step := (Nat.modEq_iff_dvd' xy).mp (mx.trans my.symm)
  have mt := (Nat.modEq_iff_dvd' xt).mpr (step.trans div)
  intro z hz
  by_contra! tz
  exact hole ((mem t).mpr ⟨lx.trans xt, tz.trans_lt ((mem z).mp hz).2.1, mt.symm.trans mx⟩)

/-- With at most two parts, some pair among t−8, t−6, t−4 belongs to the same part.
Whichever pair we get, its difference divides the distance to t. -/
lemma Partition.before_hole (part : Partition n A) (hk : k ≤ 2) (ht : 8 < t)
    (near : t - 8 ∈ S n ∧ t - 6 ∈ S n ∧ t - 4 ∈ S n ∧ t ∉ S n) :
    ∃ i, (∃ x ∈ A i, t - 8 ≤ x) ∧ ∀ z ∈ A i, z < t := by
  obtain ⟨h8, h6, h4, hole⟩ := near
  obtain ⟨i, hi⟩ := (part.cover _).mp h8
  obtain ⟨j, hj⟩ := (part.cover _).mp h6
  obtain ⟨l, hl⟩ := (part.cover _).mp h4
  have missing (a : Fin k) : t ∉ A a := fun h => hole ((part.cover _).mpr ⟨a, h⟩)
  have pair : i = j ∨ i = l ∨ j = l := by omega
  rcases pair with ij | il | jl
  · subst j
    exact ⟨i, ⟨_, hi, le_rfl⟩, (part.progression i).stops_before (missing i)
      hi hj (by omega) (by omega) ⟨4, by omega⟩⟩
  · subst l
    exact ⟨i, ⟨_, hi, le_rfl⟩, (part.progression i).stops_before (missing i)
      hi hl (by omega) (by omega) ⟨2, by omega⟩⟩
  · subst l
    exact ⟨j, ⟨_, hj, by omega⟩, (part.progression j).stops_before (missing j)
      hj hl (by omega) (by omega) ⟨3, by omega⟩⟩

lemma different_parts {i j : Fin k} (stops : ∀ x ∈ A i, x < t) (hz : z ∈ A j)
    (later : t ≤ z) : i ≠ j := by
  rintro rfl
  exact later.not_gt (stops z hz)

/-- A part must end before p, and another must contain p+2. -/
lemma need_two (hp : p.Prime) (big : 8 < p) (part : Partition (2 * p) A) :
    2 ≤ k := by
  by_contra! hk
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨i, _, stop⟩ := part.before_hole (by omega) big (by simp only [mem_two hp]; omega)
  obtain ⟨j, hj⟩ := (part.cover (p + 2)).mp (by rw [mem_two hp]; omega)
  have ij : i ≠ j := different_parts stop hj (by omega)
  omega

/-- The parts ending before p and 3p are distinct. Neither can contain 3p+2. -/
lemma need_three (hp : p.Prime) (big : 8 < p) (part : Partition (4 * p) A) :
    3 ≤ k := by
  by_contra! hk
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨i, _, stop₁⟩ := part.before_hole (by omega) big (by simp only [mem_four hp]; omega)
  obtain ⟨j, ⟨y, hy, lo⟩, stop₂⟩ := part.before_hole (t := 3 * p) (by omega) (by omega)
    (by simp only [mem_four hp]; omega)
  obtain ⟨l, hl⟩ := (part.cover (3 * p + 2)).mp (by rw [mem_four hp]; omega)
  have ij : i ≠ j := different_parts stop₁ hy (by omega)
  have il : i ≠ l := different_parts stop₁ hl (by omega)
  have jl : j ≠ l := different_parts stop₂ hl (by omega)
  omega

public theorem f_two_mul_prime (hp : p.Prime) (big : 8 < p) : f (2 * p) = 2 := by
  have least := f_isLeast (n := 2 * p) (by omega)
  obtain ⟨_, A, part⟩ := least.1
  exact le_antisymm (least.2 (two_blocks hp big)) (need_two hp big part)

public theorem f_four_mul_prime (hp : p.Prime) (big : 8 < p) : f (4 * p) = 3 := by
  have least := f_isLeast (n := 4 * p) (by omega)
  obtain ⟨_, A, part⟩ := least.1
  exact le_antisymm (least.2 (three_blocks hp big)) (need_three hp big part)

/-- The pairs (2p, 4p) work above any prescribed lower bound. -/
public theorem infinitely_many_pairs (N : ℕ) :
    {ab : ℕ × ℕ | N < ab.1 ∧ N < ab.2 ∧ ab.1 ∣ ab.2 ∧ ¬ f ab.1 ∣ f ab.2}.Infinite := by
  intro finite
  obtain ⟨M, hM⟩ := (finite.image Prod.fst).bddAbove
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (M + N + 9)
  have big : 8 < p := by omega
  have nd : ¬ f (2 * p) ∣ f (4 * p) := by
    rw [f_two_mul_prime hp big, f_four_mul_prime hp big]
    decide
  have bound : 2 * p ≤ M := by
    apply hM
    refine ⟨(2 * p, 4 * p), ?_, rfl⟩
    exact ⟨by omega, by omega, ⟨2, by omega⟩, nd⟩
  omega

public theorem solution :
    {ab : ℕ × ℕ | 2025 < ab.1 ∧ 2025 < ab.2 ∧ ab.1 ∣ ab.2 ∧ ¬ f ab.1 ∣ f ab.2}.Infinite :=
  infinitely_many_pairs 2025

end Bariz.Turkey.GTST2025.P3
