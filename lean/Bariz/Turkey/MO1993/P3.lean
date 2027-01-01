module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Turkey Mathematical Olympiad 1993, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h116380p661110)

## Restatement

Let $n$ be a positive integer. For a permutation $\sigma$ of
$\{1,\ldots,n\}$, let $S_\sigma$ be the set of permutations $f$ for
which the sequence
$$
f(\sigma(1)),\ldots,f(\sigma(n))
$$
is strictly increasing up to some term and strictly decreasing
from that term on. The peak may be at either end.

(a) Prove that $|S_\sigma|=2^{n-1}$.

(b) For $n\ge4$, prove that there are permutations $\sigma,\tau$
such that $S_\sigma\cap S_\tau=\varnothing$.

## Solution

(a) As $f$ runs through the permutations, so does $f\circ\sigma$.
In a sequence of the required form, the smallest term must be at
one end. Deleting it leaves a sequence of the same form. Conversely
we may put it back at either end. Starting with the largest term
alone we thus have two choices at each of $n-1$ steps.

(b) Take $\sigma$ to be the identity and let $\tau$ exchange $1,2$
and $3,4$, fixing every other number. Among the first four terms
of either sequence, the smallest must be at one end of the four.
In the first sequence these ends are $f(1),f(4)$, and in the second
they are $f(2),f(3)$. This is impossible. $\square$
-/

namespace Bariz.Turkey.MO1993.P3

open Equiv Finset

variable {n : ℕ}

public def Peaked (g : Perm (Fin n)) : Prop :=
  ∃ p, (∀ i j, i < j → j ≤ p → g i < g j) ∧
       (∀ i j, p ≤ i → i < j → g j < g i)

open scoped Classical in
public noncomputable def good (σ : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  {f | Peaked (f * σ)}

private lemma noValley (g : Perm (Fin (n + 1))) :
    Peaked g ↔ ∀ i j k, i < j → j < k → g i < g j ∨ g k < g j := by
  constructor
  · rintro ⟨p, up, down⟩ i j k ij jk
    rcases le_total j p with h | h
    · exact .inl (up i j ij h)
    · exact .inr (down j k h jk)
  intro h
  let p := g.symm (Fin.last n)
  have highest (i) : g i ≤ g p := by simpa [p] using Fin.le_last (g i)
  have lt (i) (hi : i ≠ p) := lt_of_le_of_ne (highest i) (g.injective.ne hi)
  refine ⟨p, ?_, ?_⟩
  · intro i j ij jp
    rcases jp.eq_or_lt with rfl | le
    · exact lt i ij.ne
    exact (h i j p ij le).resolve_right (not_lt.mpr (highest j))
  · intro i j pi ij
    rcases pi.eq_or_lt with rfl | le
    · exact lt j ij.ne'
    exact (h p i j le ij).resolve_left (not_lt.mpr (highest i))

/-- Insert the least value at position p. The permutation σ records
the positions of the other values before insertion. -/
private lemma insertLeast (p : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    Peaked (Perm.decomposeFin'Symm p σ).symm ↔
      (p = 0 ∨ p = Fin.last (n + 1)) ∧ Peaked σ.symm := by
  let g := (Perm.decomposeFin'Symm p σ).symm
  have gp : g p = 0 := Perm.decomposeFin'Symm_symm_eq_zero p σ
  have old (i : Fin (n + 1)) : g (p.succAbove i) = (σ.symm i).succ := by
    simpa [g] using Perm.decomposeFin'Symm_symm_succAbove p σ (σ.symm i)
  change Peaked g ↔ _
  rw [noValley, noValley]
  constructor
  · intro h
    constructor
    · by_contra! interior
      have x := h 0 p (Fin.last _) (lt_of_le_of_ne (Fin.zero_le _) interior.1.symm)
        (lt_of_le_of_ne (Fin.le_last _) interior.2)
      simp [gp] at x
    intro i j k ij jk
    have x := h _ _ _ (p.strictMono_succAbove ij) (p.strictMono_succAbove jk)
    simpa only [old, Fin.succ_lt_succ_iff] using x
  rintro ⟨edge, h⟩ i j k ij jk
  have ne : j ≠ p := by
    rcases edge with e | e
    · exact ne_of_gt (e.symm ▸ lt_of_le_of_lt (Fin.zero_le i) ij : p < j)
    · exact ne_of_lt (e.symm ▸ lt_of_lt_of_le jk (Fin.le_last k) : j < p)
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ne
  by_cases hi : i = p
  · left
    rw [hi, gp, old]
    exact Fin.succ_pos _
  by_cases hk : k = p
  · right
    rw [hk, gp, old]
    exact Fin.succ_pos _
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hk
  simp only [old, Fin.succ_lt_succ_iff]
  exact h a b d (Fin.succAbove_lt_succAbove_iff.mp ij)
    (Fin.succAbove_lt_succAbove_iff.mp jk)

open scoped Classical in
private noncomputable def weight (g : Perm (Fin n)) : ℕ := if Peaked g then 1 else 0

private lemma doubleCount (σ : Perm (Fin (n + 1))) :
    ∑ p : Fin (n + 2), weight (Perm.decomposeFin'Symm p σ).symm = 2 * weight σ.symm := by
  classical
  have ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  calc
    _ = ∑ p : Fin (n + 2), ((if p = 0 then weight σ.symm else 0) +
        (if p = Fin.last _ then weight σ.symm else 0)) := by
      apply sum_congr rfl
      intro p _
      simp only [weight, insertLeast]
      split_ifs <;> grind
    _ = _ := by simp [sum_add_distrib, two_mul]

private lemma enumeration (m : ℕ) :
    ∑ σ : Perm (Fin (m + 1)), weight σ.symm = 2 ^ m := by
  induction m with
  | zero =>
    have h (σ : Perm (Fin 1)) : Peaked σ.symm := by
      rw [noValley]
      intro i j k ij _
      omega
    simp [weight, h]
  | succ m ih =>
    rw [← Equiv.sum_comp Perm.decomposeFin'.symm (fun σ : Perm (Fin (m + 2)) => weight σ.symm),
      Fintype.sum_prod_type_right]
    simp only [Perm.decomposeFin'_symm, doubleCount, ← mul_sum, ih, pow_succ']

private lemma size (σ : Perm (Fin (n + 1))) : #(good σ) = 2 ^ n := by
  classical
  calc
    _ = ∑ f, weight (f * σ) := by simp [weight, sum_boole, good]
    _ = ∑ f : Perm (Fin (n + 1)), weight f := Equiv.sum_comp (Equiv.mulRight σ) weight
    _ = ∑ f : Perm (Fin (n + 1)), weight f.symm :=
      (Equiv.sum_comp (Equiv.inv (Perm (Fin (n + 1)))) weight).symm
    _ = _ := enumeration n

private lemma incompatible (a b c d : Fin (n + 1)) (ab : a < b) (bc : b < c) (cd : c < d) :
    Disjoint (good 1) (good (swap a b * swap c d)) := by
  classical
  refine disjoint_left.mpr ?_
  intro f hf hg
  have h := (noValley f).mp (by simpa [good] using hf)
  have g := (noValley (f * (swap a b * swap c d))).mp ((mem_filter.mp hg).2)
  have x := h a b d ab (bc.trans cd)
  have y := h a c d (ab.trans bc) cd
  have z := g a b d ab (bc.trans cd)
  have w := g a c d (ab.trans bc) cd
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne (ab.trans bc).ne
    (ab.trans (bc.trans cd)).ne, swap_apply_of_ne_of_ne bc.ne (bc.trans cd).ne,
    swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne (ab.trans bc).ne' bc.ne',
    swap_apply_of_ne_of_ne (ab.trans (bc.trans cd)).ne' (bc.trans cd).ne'] at z w
  grind

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∀ σ : Perm (Fin n), #(good σ) = 2 ^ (n - 1)) ∧
    (4 ≤ n → ∃ σ τ : Perm (Fin n), Disjoint (good σ) (good τ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨size, ?_⟩
  intro h
  exact ⟨_, _, incompatible ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    ⟨3, by omega⟩ (by exact Nat.zero_lt_one) (by simp) (by simp)⟩

end Bariz.Turkey.MO1993.P3
