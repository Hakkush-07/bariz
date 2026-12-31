module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Relation

/-!
# Turkey EGMO Team Selection Test 2015, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1285734p6777932)

## Restatement

In a tuple of $2015$ positive integers, choose two distinct positions $k,l$
such that $a_k$ is even. Replace $a_k$ by $a_k/2$ and add the other half to
$a_l$. Prove that starting from $(1,2,\ldots,2015)$ we can reach any
permutation of these numbers in finitely many steps.

## Solution

We prove this for $(1,2,\ldots,n)$. For any $2\le m\le n$, we can cyclically
shift the values $1,2,\ldots,m$ by one place, wherever they are, leaving
the larger values fixed.

Indeed, take the positions currently containing $1,2,\ldots,m$ in that order.
Pass half of the second entry to the third, half of the new third entry to
the fourth, and so on. Just before using position $j$ its entry is $2(j-1)$,
since it received $j-2$ from its predecessor. Finally pass half of the last
entry to the first. The resulting entries are $m,1,2,\ldots,m-1$.

By repeating this shift with $m=n$ we can put $n$ in its desired position.
Proceed with $m=n-1,n-2,\ldots,2$. Each shift preserves the positions
already fixed, so we obtain the desired permutation. $\square$
-/

namespace Bariz.Turkey.GTST2015.P3

variable {n : ℕ}

public abbrev Tuple (n : ℕ) := Fin n → ℕ

@[expose] public def Move (a b : Tuple n) : Prop :=
  ∃ i j, i ≠ j ∧ a i = 2 * b i ∧ b j = a j + b i ∧
    ∀ k, k ≠ i → k ≠ j → b k = a k

public abbrev Reach (a b : Tuple n) := Relation.ReflTransGen Move a b

private def Arranged (a : Tuple n) : Prop :=
  Function.Injective a ∧ ∀ i, 1 ≤ a i ∧ a i ≤ n

variable {a b : Tuple n} {m : ℕ}

private lemma has (h : Arranged a) (lo : 0 < m) (hi : m ≤ n) : ∃ i, a i = m := by
  let f (i : Fin n) : Fin n := ⟨a i - 1, by have := h.2 i; omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have e' : a i - 1 = a j - 1 := congrArg Fin.val e
    apply h.1
    have := h.2 i
    have := h.2 j
    omega
  obtain ⟨i, e⟩ := Finite.surjective_of_injective inj ⟨m - 1, by omega⟩
  have e' : a i - 1 = m - 1 := congrArg Fin.val e
  exact ⟨i, by have := h.2 i; omega⟩

-- The state just before passing half of entry r to the next position.
private def carry (r v : ℕ) : ℕ :=
  if v = 1 then 1 else if v < r then v - 1 else if v = r then 2 * (r - 1) else v

private lemma pass (h : Arranged a) (lo : 2 ≤ m) (hi : m ≤ n) :
    Reach a (carry m ∘ a) := by
  induction m, lo using Nat.le_induction with
  | base =>
    have e : carry 2 ∘ a = a := by
      funext i
      have := h.2 i
      simp only [Function.comp_apply, carry]
      split_ifs <;> omega
    rw [e]
  | succ m lo ih =>
    obtain ⟨i, ei⟩ := has h (m := m) (by omega) (by omega)
    obtain ⟨j, ej⟩ := has h (m := m + 1) (by omega) hi
    refine (ih (by omega)).tail ⟨i, j, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      omega
    · simp only [Function.comp_apply, ei, carry]
      split_ifs <;> omega
    · simp only [Function.comp_apply, ei, ej, carry]
      split_ifs <;> omega
    · intro k ki kj
      have ei' : a k ≠ m := fun eq => ki (h.1 (eq.trans ei.symm))
      have ej' : a k ≠ m + 1 := fun eq => kj (h.1 (eq.trans ej.symm))
      simp only [Function.comp_apply, carry]
      split_ifs <;> omega

private def shift (m v : ℕ) : ℕ :=
  if v = 1 then m else if v ≤ m then v - 1 else v

private lemma rotate (h : Arranged a) (lo : 2 ≤ m) (hi : m ≤ n) :
    Reach a (shift m ∘ a) := by
  obtain ⟨i, ei⟩ := has h (m := m) (by omega) hi
  obtain ⟨j, ej⟩ := has h (m := 1) one_pos (by omega)
  refine (pass h lo hi).tail ⟨i, j, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    omega
  · simp only [Function.comp_apply, ei, carry, shift]
    split_ifs <;> omega
  · simp only [Function.comp_apply, ei, ej, carry, shift]
    split_ifs <;> omega
  · intro k ki kj
    have ei' : a k ≠ m := fun eq => ki (h.1 (eq.trans ei.symm))
    have ej' : a k ≠ 1 := fun eq => kj (h.1 (eq.trans ej.symm))
    simp only [Function.comp_apply, carry, shift]
    split_ifs <;> omega

private lemma shifted (h : Arranged a) (lo : 2 ≤ m) (hi : m ≤ n) :
    Arranged (shift m ∘ a) := by
  constructor
  · intro i j e
    apply h.1
    have := h.2 i
    have := h.2 j
    simp only [Function.comp_apply, shift] at e
    split_ifs at e <;> omega
  · intro i
    have := h.2 i
    simp only [Function.comp_apply, shift]
    split_ifs <;> omega

private lemma place (h : Arranged a) (hi : m ≤ n) (i : Fin n) (small : a i ≤ m)
    (fuel : ℕ) (le : a i ≤ fuel) :
    ∃ c, Reach a c ∧ Arranged c ∧ c i = m ∧ ∀ j, m < a j → c j = a j := by
  induction fuel generalizing a with
  | zero => have := h.2 i; omega
  | succ d ih =>
    have := h.2 i
    by_cases eq : a i = m
    · exact ⟨a, .refl, h, eq, fun _ _ => rfl⟩
    have lo : 2 ≤ m := by omega
    have step := rotate h lo hi
    have next := shifted h lo hi
    have fixed (j : Fin n) (gt : m < a j) : (shift m ∘ a) j = a j := by
      simp only [Function.comp_apply, shift]
      split_ifs <;> omega
    by_cases one : a i = 1
    · exact ⟨_, step, next, by simp [one, shift], fixed⟩
    have dec : (shift m ∘ a) i = a i - 1 := by simp [shift, one, small]
    obtain ⟨c, reach, hc, ci, rest⟩ := ih next (by omega) (by omega)
    refine ⟨c, step.trans reach, hc, ci, fun j gt => ?_⟩
    rw [rest j (by rwa [fixed j gt]), fixed j gt]

private lemma finish (hb : Arranged b) (hi : m ≤ n) (ha : Arranged a)
    (done : ∀ i, m < b i → a i = b i) : Reach a b := by
  induction m generalizing a with
  | zero =>
    have e : a = b := funext fun i => done i (hb.2 i).1
    exact e ▸ Relation.ReflTransGen.refl
  | succ m ih =>
    obtain ⟨i, bi⟩ := has hb (m := m + 1) (by omega) hi
    have small : a i ≤ m + 1 := by
      by_contra! gt
      obtain ⟨j, bj⟩ := has hb (ha.2 i).1 (ha.2 i).2
      have eq : j = i := ha.1 ((done j (by omega)).trans bj)
      subst j
      omega
    obtain ⟨c, reach, hc, ci, fixed⟩ := place ha hi i small _ small
    refine reach.trans (ih (by omega) hc ?_)
    intro j gt
    by_cases eq : b j = m + 1
    · have e := hb.1 (eq.trans bi.symm)
      exact e.symm ▸ ci.trans bi.symm
    have lt : m + 1 < b j := by omega
    rw [fixed j (by rwa [done j lt]), done j lt]

public theorem rearrange (σ : Equiv.Perm (Fin n)) :
    Reach (fun i : Fin n => i.val + 1) (fun i => (σ i).val + 1) := by
  have arr (f : Equiv.Perm (Fin n)) : Arranged (fun i => (f i).val + 1) :=
    ⟨fun _ _ e => f.injective (Fin.ext (Nat.succ.inj e)), fun i => ⟨Nat.succ_pos _, (f i).isLt⟩⟩
  exact finish (arr σ) le_rfl (arr (Equiv.refl _)) fun i gt => by
    have := (σ i).isLt
    omega

public theorem solution (σ : Equiv.Perm (Fin 2015)) :
    Reach (fun i : Fin 2015 => i.val + 1) (fun i => (σ i).val + 1) :=
  rearrange σ

end Bariz.Turkey.GTST2015.P3
