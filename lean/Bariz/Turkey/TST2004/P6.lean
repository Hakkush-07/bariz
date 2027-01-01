module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Turkey Team Selection Test 2004, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h490134p2748281)

## Restatement

Each student in a class has between $0$ and $6$ pieces of candy. At each step
the teacher chooses some students and gives one piece to each chosen student
and to each other student who is friends with at least one of them. A student
who receives a seventh piece eats all seven.

For any two students there is a third who is friends with exactly one of
them. Prove that the teacher can reach any prescribed distribution of candy
from any initial distribution in finitely many steps.

## Solution

Work modulo $7$. We can add two sequences of moves by performing one after
the other. We can also subtract a sequence by performing it six times.

For a student $u$, let $N(u)$ consist of $u$ and all friends of $u$.
For any set $T$ we can give one piece to everyone outside
$\bigcup_{u\in T}N(u)$ and leave the others unchanged. Indeed, give everyone
one piece, then subtract the move that chooses $T$.

Fix a student $v$. We can impose, one at a time, the additional conditions
that a recipient must belong to $N(u)$ exactly when $v$ does. If
$v\notin N(u)$, simply add $u$ to $T$. Otherwise subtract the result for
$T\cup\{u\}$ from that for $T$, with all earlier conditions kept in both.
This works by induction because at each stage we can start with arbitrary $T$.

Start with $T$ empty and impose all the conditions. Only $v$ remains, since
a third student distinguishes $v$ from any other student. Thus we can give
one piece to any single student, which suffices. $\square$
-/

namespace Bariz.Turkey.TST2004.P6

open Finset

variable {V : Type} (friend : V → V → Prop)

@[expose] public def sees (u x : V) := u = x ∨ friend u x

open Classical in
@[expose] public noncomputable def give (T : Finset V) (x : V) : ZMod 7 :=
  if ∃ u ∈ T, sees friend u x then 1 else 0

private def Possible (f : V → ZMod 7) : Prop :=
  ∃ L : List (Finset V), ∀ x, (L.map fun T => give friend T x).sum = f x

private lemma combine {f g} (a : Possible friend f) (b : Possible friend g) :
    Possible friend (fun x => f x + g x) := by
  obtain ⟨L, h⟩ := a
  obtain ⟨M, k⟩ := b
  exact ⟨L ++ M, fun x => by simp [h, k]⟩

private lemma repeatMoves {f} (a : Possible friend f) (n : ℕ) :
    Possible friend (fun x => (n : ZMod 7) * f x) := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul] using combine friend ih a

private lemma subtract {f g} (a : Possible friend f) (b : Possible friend g) :
    Possible friend (fun x => f x - g x) := by
  have six : ((6 : ℕ) : ZMod 7) = -1 := by decide
  simpa only [six, neg_one_mul, sub_eq_add_neg] using combine friend a (repeatMoves friend b 6)

variable [Fintype V]

open Classical in
private lemma isolate (v : V) (S T : Finset V) :
    Possible friend (fun x =>
      if (∀ u ∈ S, sees friend u x ↔ sees friend u v) ∧ ¬∃ u ∈ T, sees friend u x
      then 1 else 0) := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have one : Possible friend (fun _ => 1) := by
      refine ⟨[univ], fun x => ?_⟩
      have hit : ∃ u ∈ (univ : Finset V), sees friend u x := ⟨x, mem_univ _, .inl rfl⟩
      simp only [List.map_singleton, List.sum_singleton, give, ite_eq_left hit]
    have move : Possible friend (give friend T) := ⟨[T], by simp⟩
    suffices (fun x => (1 : ZMod 7) - give friend T x) =
        (fun x => if (∀ u ∈ (∅ : Finset V), sees friend u x ↔ sees friend u v) ∧
          ¬∃ u ∈ T, sees friend u x then 1 else 0) by
      exact this ▸ subtract friend one move
    funext x
    simp only [give, notMem_empty, false_implies, implies_true, true_and]
    split <;> simp_all
  | @insert u S _ ih =>
    by_cases c : sees friend u v
    · convert subtract friend (ih T) (ih (insert u T)) using 1
      funext x
      simp only [forall_mem_insert, exists_mem_insert, c, iff_true]
      split_ifs <;> simp_all
    · simpa [forall_mem_insert, exists_mem_insert, c, not_or, and_assoc,
        and_comm, and_left_comm] using ih (insert u T)

omit [Fintype V] in
public theorem solution [Finite V]
    (distinguish : ∀ v w : V, v ≠ w → ∃ u, u ≠ v ∧ u ≠ w ∧ (friend u v ↔ ¬friend u w))
    (start target : V → ZMod 7) :
    ∃ L : List (Finset V), ∀ x, start x + (L.map fun T => give friend T x).sum = target x := by
  classical
  let _ := Fintype.ofFinite V
  have unit (v : V) : Possible friend (fun x => if x = v then 1 else 0) := by
    have eq (x : V) : (∀ u, sees friend u x ↔ sees friend u v) ↔ x = v := by
      refine ⟨fun h => ?_, by rintro rfl; simp⟩
      by_contra ne
      obtain ⟨u, ux, uv, diff⟩ := distinguish x v ne
      have both := h u
      simp only [sees, ux, uv, false_or] at both
      exact (iff_not_self (both.symm.trans diff))
    simpa [eq] using isolate friend v univ ∅
  have fill (S : Finset V) : Possible friend
      (fun x => if x ∈ S then target x - start x else 0) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert v S hv ih =>
      convert combine friend (repeatMoves friend (unit v) (target v - start v).val) ih using 1
      funext x
      by_cases h : x = v
      · subst x; simp [hv]
      · simp [h]
  obtain ⟨L, hl⟩ := fill univ
  exact ⟨L, fun x => by simp [hl]⟩

end Bariz.Turkey.TST2004.P6
