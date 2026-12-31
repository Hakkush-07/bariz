module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2025, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3636110p35703852)

## Restatement

Is there a bijection $g:\mathbb R\to\mathbb R$ for which the only function
$f:\mathbb R\to\mathbb R$ satisfying the following conditions is $f(x)=x$?

i) For every $x\in\mathbb R$, there is an integer $\ell$ such that
$f(x+1)=f(x)+2\ell+1$.

ii) $g^{-1}(f(g(x+1)))-g^{-1}(f(g(x)))=1$ for every $x\in\mathbb R$.

Proposed by Deniz Can Karacelebi

## Solution

**Answer.** Yes.

Write each real number uniquely as $r+n$ with $0\le r<1$ and $n\in\mathbb Z$.
For each $r$ we will choose a permutation $h_r$ of $\mathbb Z$ and put
$g(r+n)=r+h_r(n)$.

List the rationals as $q_0,q_1,\ldots$. Color the integers as follows.

* All negative integers are white.
* All nonnegative even integers are black.
* For $j\ge0$, color $2j+1$ black if $r<q_j$ and white otherwise.

Both colors occur infinitely often, so we may choose $h_r$ taking the black
integers bijectively onto the evens and the white integers onto the odds.
This defines a bijection $g$.

Now let $F=g^{-1}\circ f\circ g$. If $F(r)=s+k$, where $0\le s<1$ and
$k\in\mathbb Z$, then by the second condition $F(r+n)=s+k+n$. Hence
$$
f(r+h_r(n))=s+h_s(k+n).
$$
By the first condition, two inputs differing by an integer have outputs
differing by an integer of the same parity. Thus the coloring for $r$ agrees
with the shifted coloring for $s$ up to possibly interchanging the colors.
Taking $n$ sufficiently negative rules out this interchange.

The first black integer is $0$ in each coloring. Hence $k=0$. Reading the
colors at $2j+1$ gives $r<q_j$ if and only if $s<q_j$ for all $j$.
Thus $r=s$, so $F$ and hence $f$ are the identity, which clearly works. $\square$
-/

namespace Bariz.Turkey.Revenge2025.P3

private def Black (q : ℕ → ℚ) (r : ℝ) (i : ℤ) : Prop :=
  0 ≤ i ∧ (i % 2 = 0 ∨ r < (q (i.toNat / 2) : ℝ))

private lemma recolor (q : ℕ → ℚ) (r : ℝ) :
    ∃ h : Equiv.Perm ℤ, ∀ i, h i % 2 = 0 ↔ Black q r i := by
  classical
  let B := Black q r
  let E (i : ℤ) := i % 2 = 0
  let : Infinite {i // B i} := Infinite.of_injective
    (fun j : ℕ => (⟨2 * j, by unfold B Black; omega⟩ : {i // B i}))
    (by intro i j e; have := congrArg Subtype.val e; dsimp at this; omega)
  let : Infinite {i // ¬ B i} := Infinite.of_injective
    (fun j : ℕ => (⟨-↑j - 1, by unfold B Black; omega⟩ : {i // ¬ B i}))
    (by intro i j e; have := congrArg Subtype.val e; dsimp at this; omega)
  let : Infinite {i // E i} := Infinite.of_injective
    (fun j : ℕ => (⟨2 * j, by unfold E; omega⟩ : {i // E i}))
    (by intro i j e; have := congrArg Subtype.val e; dsimp at this; omega)
  let : Infinite {i // ¬ E i} := Infinite.of_injective
    (fun j : ℕ => (⟨2 * j + 1, by unfold E; omega⟩ : {i // ¬ E i}))
    (by intro i j e; have := congrArg Subtype.val e; dsimp at this; omega)
  let ev : {i // B i} ≃ {i // E i} := Classical.choice inferInstance
  let od : {i // ¬ B i} ≃ {i // ¬ E i} := Classical.choice inferInstance
  refine ⟨((Equiv.sumCompl B).symm.trans (ev.sumCongr od)).trans (Equiv.sumCompl E), ?_⟩
  intro i
  simp only [Equiv.trans_apply]
  by_cases hi : B i
  · rw [Equiv.sumCompl_symm_apply_of_pos hi]
    exact iff_of_true (ev ⟨i, hi⟩).property hi
  · rw [Equiv.sumCompl_symm_apply_of_neg hi]
    exact iff_of_false (od ⟨i, hi⟩).property hi

private lemma read_color {q : ℕ → ℚ} (hq : Function.Surjective q) {r s : ℝ}
    (same : ∀ i, Black q r i ↔ Black q s i) : r = s := by
  have read (j : ℕ) (a : ℝ) : Black q a (2 * j + 1) ↔ a < (q j : ℝ) := by
    unfold Black
    rw [show (2 * (j : ℤ) + 1).toNat / 2 = j by omega]
    have hi : 0 ≤ 2 * (j : ℤ) + 1 := by omega
    simp [hi]
  have cut (z : ℚ) : r < (z : ℝ) ↔ s < (z : ℝ) := by
    obtain ⟨j, rfl⟩ := hq z
    rw [← read j r, ← read j s, same]
  rcases lt_trichotomy r s with lt | e | gt
  · obtain ⟨z, a, b⟩ := exists_rat_btwn lt
    exact (b.not_ge ((cut z).mp a).le).elim
  · exact e
  · obtain ⟨z, a, b⟩ := exists_rat_btwn gt
    exact (b.not_ge ((cut z).mpr a).le).elim

private noncomputable def rearrange (h : ℝ → Equiv.Perm ℤ) : Equiv.Perm ℝ where
  toFun x := Int.fract x + ↑(h (Int.fract x) ⌊x⌋)
  invFun x := Int.fract x + ↑((h (Int.fract x)).symm ⌊x⌋)
  left_inv x := by
    simp [Int.fract_add_intCast, Int.floor_add_intCast, Int.fract_add_floor]
  right_inv x := by
    simp [Int.fract_add_intCast, Int.floor_add_intCast, Int.fract_add_floor]

private lemma shifted (h : ℝ → Equiv.Perm ℤ) (x : ℝ) (n : ℤ) :
    rearrange h (x + n) = rearrange h x +
      ↑(h (Int.fract x) (⌊x⌋ + n) - h (Int.fract x) ⌊x⌋) := by
  simp only [rearrange, Equiv.coe_fn_mk, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.cast_sub]
  ring

private lemma steps {f : ℝ → ℝ} (hf : ∀ x, ∃ k : ℤ, f (x + 1) = f x + 2 * k + 1)
    (x : ℝ) (n : ℤ) : ∃ k : ℤ, f (x + n) = f x + ↑(n + 2 * k) := by
  induction n using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := hf (x + i)
    refine ⟨k + m, ?_⟩
    push_cast at *
    rw [← add_assoc, hm, hk]
    ring
  | pred i ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := hf (x + -(i : ℝ) - 1)
    refine ⟨k - m, ?_⟩
    push_cast at *
    rw [sub_add_cancel, hk] at hm
    rw [← add_sub_assoc]
    linarith

private lemma translate {F : ℝ → ℝ} (hF : ∀ x, F (x + 1) - F x = 1)
    (x : ℝ) (n : ℤ) : F (x + n) = F x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at *
    rw [← add_assoc, ← add_assoc, ← ih]
    linarith [hF (x + i)]
  | pred i ih =>
    have e := hF (x + -(i : ℝ) - 1)
    push_cast at *
    rw [sub_add_cancel, ih] at e
    rw [← add_sub_assoc]
    linarith

private lemma recognize {q : ℕ → ℚ} (hq : Function.Surjective q) (h : ℝ → Equiv.Perm ℤ)
    (colors : ∀ r i, h r i % 2 = 0 ↔ Black q r i) {r s : ℝ} {i j : ℤ}
    (parity : ∀ n : ℤ, ∃ k : ℤ,
      h s (j + n) - h s j = h r (i + n) - h r i + 2 * k) :
    r = s ∧ i = j := by
  let m := -max i j - 1
  have white (a : ℝ) (n : ℤ) (hn : n < 0) : h a n % 2 ≠ 0 :=
    fun e => hn.not_ge ((colors a n).mp e).1
  have anchor := white r (i + m) (by unfold m; omega)
  have anchor' := white s (j + m) (by unfold m; omega)
  obtain ⟨k, e⟩ := parity m
  have same (n : ℤ) : Black q r (i + n) ↔ Black q s (j + n) := by
    rw [← colors, ← colors]
    obtain ⟨l, eq⟩ := parity n
    omega
  have zero (a : ℝ) : Black q a 0 := ⟨le_rfl, Or.inl rfl⟩
  have u := ((same (-i)).mp (by rw [add_neg_cancel]; exact zero _)).1
  have v := ((same (-j)).mpr (by rw [add_neg_cancel]; exact zero _)).1
  have ij : i = j := by omega
  subst j
  refine ⟨read_color hq (fun t => ?_), rfl⟩
  simpa only [add_sub_cancel] using same (t - i)

@[expose] public def Satisfies (g : Equiv.Perm ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, ∃ k : ℤ, f (x + 1) = f x + 2 * k + 1) ∧
  (∀ x, g.symm (f (g (x + 1))) - g.symm (f (g x)) = 1)

public theorem solution : ∃ g : Equiv.Perm ℝ, ∀ f, Satisfies g f ↔ f = id := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  choose h colors using recolor q
  let g := rearrange h
  refine ⟨g, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · let F (x : ℝ) := g.symm (f (g x))
    have e (x : ℝ) : g (F x) = f (g x) := g.apply_symm_apply _
    funext y
    obtain ⟨x, rfl⟩ := g.surjective y
    have eq (n : ℤ) : g (F x + n) = f (g (x + n)) := by
      rw [← translate (F := F) hf.2 x n, e]
    have recg : Int.fract x = Int.fract (F x) ∧ ⌊x⌋ = ⌊F x⌋ := by
      apply recognize hq h colors
      intro n
      have t := eq n
      unfold g at t
      rw [shifted, shifted] at t
      obtain ⟨k, hk⟩ := steps hf.1 (g x) (h (Int.fract x) (⌊x⌋ + n) - h (Int.fract x) ⌊x⌋)
      rw [hk, ← e] at t
      exact ⟨k, Int.cast_injective (α := ℝ) (add_left_cancel t)⟩
    have fix : x = F x := by
      calc
        x = Int.fract x + ⌊x⌋ := (Int.fract_add_floor x).symm
        _ = F x := by rw [recg.1, recg.2, Int.fract_add_floor]
    exact (e x).symm.trans (congrArg g fix.symm)
  · rintro rfl
    exact ⟨fun _ => ⟨0, by simp⟩, fun x => by simp⟩

end Bariz.Turkey.Revenge2025.P3
