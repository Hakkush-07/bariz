module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2017, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1580669p9752310)

## Restatement

Let $1=x_0\le x_1\le\cdots\le x_{2017}$ be positive integers such that
exactly $25$ distinct values occur among $x_1,\ldots,x_{2017}$. Prove that
$$
\sum_{i=2}^{2017}(x_i-x_{i-2})x_i\ge623
$$
and find the number of sequences for which equality holds.

## Solution

**Answer.** $\binom{1992}{23}$.

Let $S$ be the sum in question, $d_i=x_i-x_{i-2}$ and $T(t)=t(t+1)$. Since
$$
2d_ix_i=T(x_i)-T(x_{i-2})+d_i(d_i-1),
$$
summing gives
$$
2S=T(x_{2016})+T(x_{2017})-T(x_1)-2+\sum_{i=2}^{2017}d_i(d_i-1).
$$
Put $a=x_1$. The last two terms of the sequence are at least $a+23$ and
$a+24$, respectively, since at most one new value appears at the last step.
Each $d_i$ is a nonnegative integer, so
$$
2S\ge T(a+23)+T(a+24)-T(a)-2
=1246+(a-1)(a+96)\ge1246.
$$

Equality requires $x_1=1$, $x_{2016}=24$, $x_{2017}=25$ and $d_i\le1$ for
all $i$, and these conditions suffice. Thus every increase is by one, and
no two increases occur at consecutive indices. The last increase is at
$2017$, so the other $23$ occur at nonconsecutive indices
$2\le j_1<\cdots<j_{23}\le2015$. Conversely any such choice determines a
unique sequence attaining equality. Subtracting $r$ from $j_r$ gives an
arbitrary $23$-element subset of $\{1,\ldots,1992\}$, as desired.
$\square$

## Formalization

Each sequence is extended constantly after index $2017$ so that every finite
sequence has exactly one representative. We count nonconsecutive increases
by splitting according to whether the first available position is used.
-/

namespace Bariz.Turkey.MO2017.P5

open Finset

/-- A finite sequence with its last term repeated indefinitely. -/
public structure Valid (x : ℕ → ℕ) : Prop where
  first : x 0 = 1
  mono : Monotone x
  stop : ∀ i ≥ 2017, x i = x 2017
  values : ((Icc 1 2017).image x).card = 25

/-- The sum in the problem, indexed from zero. -/
@[expose] public def score (x : ℕ → ℕ) :=
  ∑ i ∈ range 2016, (x (i + 2) - x i) * x (i + 2)

private def T (t : ℕ) := t * (t + 1)

private def error (d : ℕ) := d * (d - 1)

private lemma term {u v : ℕ} (huv : u ≤ v) :
    2 * ((v - u) * v) + T u = T v + error (v - u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  unfold T error
  rw [Nat.add_sub_cancel_left]
  cases d with
  | zero => simp
  | succ d => rw [Nat.succ_sub_one]; ring

private lemma telescope {x : ℕ → ℕ} (hx : Monotone x) (n : ℕ) :
    2 * (∑ i ∈ range n, (x (i + 2) - x i) * x (i + 2)) + T (x 0) + T (x 1) =
      T (x n) + T (x (n + 1)) + ∑ i ∈ range n, error (x (i + 2) - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, show n + 1 + 1 = n + 2 by rfl]
    have := term (hx (show n ≤ n + 2 by omega))
    omega

private lemma endpoints {x : ℕ → ℕ} (hx : Valid x) :
    1 ≤ x 1 ∧ x 1 + 23 ≤ x 2016 ∧ x 1 + 24 ≤ x 2017 := by
  have h₁ := hx.mono (show 0 ≤ 1 by decide)
  rw [hx.first] at h₁
  have sub : (Icc 1 2017).image x ⊆ Icc (x 1) (x 2017) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hx.mono hl, hx.mono hu⟩
  have sub' : (Icc 1 2017).image x ⊆ insert (x 2017) (Icc (x 1) (x 2016)) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨hi, hi'⟩ := mem_Icc.mp hi
    by_cases h : i = 2017
    · exact mem_insert.mpr (Or.inl (congrArg x h))
    · exact mem_insert.mpr (Or.inr (mem_Icc.mpr ⟨hx.mono hi, hx.mono (by omega)⟩))
  have h := card_le_card sub
  have h' := (card_le_card sub').trans (card_insert_le _ _)
  rw [hx.values, Nat.card_Icc] at h h'
  omega

private lemma lower {x : ℕ → ℕ} (hx : Valid x) :
    623 ≤ score x ∧ (score x = 623 ↔ x 1 = 1 ∧ x 2016 = 24 ∧ x 2017 = 25 ∧
      ∀ i < 2016, x (i + 2) ≤ x i + 1) := by
  obtain ⟨hu, hv, hw⟩ := endpoints hx
  let e := ∑ i ∈ range 2016, error (x (i + 2) - x i)
  have h : 2 * score x + T 1 + T (x 1) = T (x 2016) + T (x 2017) + e := by
    simpa only [hx.first, score, e] using telescope hx.mono 2016
  have bound : 1246 + x 1 + x 2016 + x 2017 + e ≤ 2 * score x + 50 := by
    unfold T at h
    nlinarith [Nat.mul_le_mul hu hu, Nat.mul_le_mul hv hv, Nat.mul_le_mul hw hw]
  have zero : e = 0 ↔ ∀ i < 2016, x (i + 2) ≤ x i + 1 := by
    unfold e error
    rw [sum_eq_zero_iff]
    simp only [mem_range, mul_eq_zero]
    exact forall_congr' fun i => forall_congr' fun _ => by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro heq
    exact ⟨by omega, by omega, by omega, zero.mp (by omega)⟩
  · rintro ⟨h₁, h₂, h₃, hd⟩
    rw [h₁, h₂, h₃, zero.mpr hd] at h
    unfold T at h
    omega

/-- A path starts with two ones and makes k nonconsecutive unit increases by step n. -/
private structure Path (n k : ℕ) (x : ℕ → ℕ) : Prop where
  first : x 0 = 1
  second : x 1 = 1
  step : ∀ i, x i ≤ x (i + 1)
  bound : ∀ i, x (i + 2) ≤ x i + 1
  stop : ∀ i ≥ n, x i = k + 1

private def paths (n k : ℕ) := {x | Path n k x}

private lemma Path.mono {n k : ℕ} {x : ℕ → ℕ} (h : Path n k x) : Monotone x :=
  monotone_nat_of_le_succ h.step

private def stay (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => x i

private def jump (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i + 2 => x i + 1

private lemma stay_inj : Function.Injective stay := by
  intro x y h
  funext i
  exact congrFun h (i + 1)

private lemma jump_inj : Function.Injective jump := by
  intro x y h
  funext i
  exact Nat.add_right_cancel (show x i + 1 = y i + 1 from congrFun h (i + 2))

private lemma split_paths (n k : ℕ) :
    paths (n + 2) (k + 1) =
      jump '' paths n k ∪ stay '' paths (n + 1) (k + 1) := by
  ext x
  constructor
  · intro hx
    change Path (n + 2) (k + 1) x at hx
    by_cases h : x 2 = 1
    · right
      refine ⟨fun i => x (i + 1), ⟨hx.second, h, fun i => hx.step (i + 1),
        fun i => hx.bound (i + 1), fun i hi => hx.stop (i + 1) (by omega)⟩, ?_⟩
      funext i
      cases i with
      | zero => exact hx.first.symm
      | succ i => rfl
    · have h₂ : x 2 = 2 := by
        have high : x 2 ≤ x 0 + 1 := hx.bound 0
        have low : x 1 ≤ x 2 := hx.step 1
        rw [hx.first] at high
        rw [hx.second] at low
        omega
      have h₃ : x 3 = 2 := by
        have high : x 3 ≤ x 1 + 1 := hx.bound 1
        have low : x 2 ≤ x 3 := hx.step 2
        rw [hx.second] at high
        omega
      left
      refine ⟨fun i => x (i + 2) - 1, ⟨by simpa using h₂, by simpa using h₃, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        exact Nat.sub_le_sub_right (hx.step (i + 2)) 1
      · intro i
        have := hx.bound (i + 2)
        omega
      · intro i hi
        rw [hx.stop (i + 2) (by omega)]
        omega
      · funext i
        match i with
        | 0 => exact hx.first.symm
        | 1 => exact hx.second.symm
        | i + 2 =>
          exact Nat.sub_add_cancel (hx.first.ge.trans (hx.mono (Nat.zero_le (i + 2))))
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · change Path n k y at hy
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · rintro (_ | _ | i)
        · exact le_rfl
        · exact Nat.le_add_left 1 (y 0)
        · exact Nat.add_le_add_right (hy.step i) 1
      · rintro (_ | _ | i)
        · simp [jump, hy.first]
        · simp [jump, hy.second]
        · exact Nat.add_le_add_right (hy.bound i) 1
      · rintro (_ | _ | i) hi
        · omega
        · omega
        · exact congrArg (· + 1) (hy.stop i (by omega))
    · change Path (n + 1) (k + 1) y at hy
      refine ⟨rfl, hy.first, ?_, ?_, ?_⟩
      · rintro (_ | i)
        · exact hy.first.ge
        · exact hy.step i
      · rintro (_ | i)
        · simp [stay, hy.second]
        · exact hy.bound i
      · rintro (_ | i) hi
        · omega
        · exact hy.stop i (by omega)

private lemma no_jumps (n : ℕ) : paths n 0 = {fun _ => 1} := by
  ext x
  constructor
  · intro h
    change Path n 0 x at h
    apply funext
    intro i
    have ha := h.mono (Nat.zero_le i)
    have hb := h.mono (Nat.le_max_left i n)
    rw [h.stop _ (le_max_right _ _)] at hb
    rw [h.first] at ha
    exact le_antisymm hb ha
  · rintro rfl
    exact ⟨rfl, rfl, fun _ => le_rfl, fun _ => by decide, fun _ _ => rfl⟩

private lemma short (n k : ℕ) (hn : n ≤ 1) :
    (paths n k).encard = ((n - k).choose k : ℕ) := by
  cases k with
  | zero => simp [no_jumps]
  | succ k =>
    have empty : paths n (k + 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change Path n (k + 1) x at hx
      have := hx.stop 1 hn
      have := hx.second
      omega
    rw [empty, Set.encard_empty, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma count_paths (n k : ℕ) :
    (paths n k).encard = ((n - k).choose k : ℕ) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => exact short 0 k (by decide)
  | one => exact short 1 k le_rfl
  | more n ih ih' =>
    cases k with
    | zero => simp [no_jumps]
    | succ k =>
      have disj : Disjoint (jump '' paths n k) (stay '' paths (n + 1) (k + 1)) := by
        apply Set.disjoint_left.mpr
        rintro x ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
        have eq := congrFun h 2
        change b 1 = a 0 + 1 at eq
        rw [(show Path n k a from ha).first, (show Path (n + 1) (k + 1) b from hb).second] at eq
        omega
      rw [split_paths, Set.encard_union_eq disj, jump_inj.encard_image, stay_inj.encard_image,
        ih, ih', ← Nat.cast_add, show n + 1 - (k + 1) = n - k by omega]
      by_cases hk : k ≤ n
      · rw [show n + 2 - (k + 1) = n - k + 1 by omega, Nat.choose_succ_succ']
      · rw [Nat.choose_eq_zero_of_lt (show n - k < k by omega),
          Nat.choose_eq_zero_of_lt (show n - k < k + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 2 - (k + 1) < k + 1 by omega), Nat.zero_add]

private lemma values {n k : ℕ} {x : ℕ → ℕ} (hx : Path n k x) (hn : 1 ≤ n) :
    (Icc 1 n).image x = Icc 1 (k + 1) := by
  ext v
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hx.second.ge.trans (hx.mono hl),
      (hx.mono hu).trans (hx.stop n le_rfl).le⟩
  · intro h
    obtain ⟨hl, hu⟩ := mem_Icc.mp h
    have ex : ∃ i, 1 ≤ i ∧ v ≤ x i := ⟨n, hn, hu.trans (hx.stop n le_rfl).ge⟩
    let i := Nat.find ex
    have hi : 1 ≤ i ∧ v ≤ x i := Nat.find_spec ex
    refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi.1,
      Nat.find_min' ex ⟨hn, hu.trans (hx.stop n le_rfl).ge⟩⟩, ?_⟩
    by_cases he : i = 1
    · rw [he, hx.second] at hi ⊢
      omega
    · have prev : ¬(1 ≤ i - 1 ∧ v ≤ x (i - 1)) := Nat.find_min ex (show i - 1 < i by omega)
      have top := hx.bound (i - 1)
      have next : x i ≤ x (i - 1 + 2) := hx.mono (by omega)
      omega

/-- Add the forced final increase at index 2017. -/
private def finish (x : ℕ → ℕ) (i : ℕ) := if i ≤ 2016 then x i else 25

private lemma finish_path {x : ℕ → ℕ} (hx : Path 2015 23 x) : Path 2017 24 (finish x) := by
  refine ⟨hx.first, hx.second, ?_, ?_, ?_⟩
  · intro i
    unfold finish
    split_ifs with hi hi'
    · exact hx.step i
    · rw [hx.stop i (by omega)]
      decide
    · omega
    · exact le_rfl
  · intro i
    unfold finish
    split_ifs with hi hi'
    · exact hx.bound i
    · omega
    · rw [hx.stop i (by omega)]
    · decide
  · intro i hi
    exact ite_eq_right (by omega)

private lemma finish_inj : Set.InjOn finish (paths 2015 23) := by
  intro x hx y hy h
  change Path 2015 23 x at hx
  change Path 2015 23 y at hy
  funext i
  by_cases hi : i ≤ 2016
  · simpa only [finish, ite_eq_left hi] using congrFun h i
  · rw [hx.stop i (by omega), hy.stop i (by omega)]

private lemma equality_sequences :
    {x | Valid x ∧ score x = 623} = finish '' paths 2015 23 := by
  ext x
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨h₁, h₂, h₃, hd⟩ := (lower hx).2.mp he
    have h₄ : x 2015 = 24 := by
      have h : x 2017 ≤ x 2015 + 1 := hd 2015 (by decide)
      have h' := hx.mono (show 2015 ≤ 2016 by decide)
      omega
    let y := fun i => min (x i) 24
    refine ⟨y, ⟨by simp [y, hx.first], by simp [y, h₁], ?_, ?_, ?_⟩, ?_⟩
    · intro i
      exact min_le_min_right 24 (hx.mono (Nat.le_succ i))
    · intro i
      unfold y
      by_cases hi : i < 2016
      · have := hd i hi
        omega
      · have := hx.mono (show 2016 ≤ i by omega)
        omega
    · intro i hi
      have := hx.mono hi
      unfold y
      omega
    · funext i
      unfold finish y
      split
      next hi => exact min_eq_left ((hx.mono hi).trans h₂.le)
      next hi => rw [hx.stop i (by omega), h₃]
  · rintro ⟨y, hy, rfl⟩
    change Path 2015 23 y at hy
    have hp := finish_path hy
    have hv : Valid (finish y) := by
      refine ⟨hp.first, hp.mono, fun i hi => (hp.stop i hi).trans (hp.stop 2017 le_rfl).symm, ?_⟩
      rw [values hp (by decide), Nat.card_Icc]
    exact ⟨hv, (lower hv).2.mpr
      ⟨hp.second, hy.stop 2016 (by decide), hp.stop 2017 le_rfl, fun i _ => hp.bound i⟩⟩

public theorem solution :
    (∀ x, Valid x → 623 ≤ score x) ∧
    {x | Valid x ∧ score x = 623}.ncard = Nat.choose 1992 23 := by
  refine ⟨fun _ hx => (lower hx).1, ?_⟩
  rw [equality_sequences, Set.ncard, finish_inj.encard_image, count_paths, ENat.toNat_natCast]

end Bariz.Turkey.MO2017.P5
