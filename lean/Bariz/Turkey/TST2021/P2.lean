module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

/-!
# Turkey Team Selection Test 2021, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570897p22068789)

## Restatement

Friendship in a school is mutual, and each student is their own friend.
Any three distinct students have a common friend. For any two distinct
friends, their common friends are pairwise friends. The school cannot
be split into two nonempty groups so that everyone in either group is
friends with everyone in the other. Prove that all pairs of nonfriends
have the same number of common friends.

## Solution

Write $S(A,B)$ for the set of common friends of $A$ and $B$. If $A,B$
are not friends, no two distinct members of $S(A,B)$ can be friends,
as otherwise their common friends $A,B$ would be friends too.

Suppose $A$ is friends with neither $B$ nor $C$. For every $X\in S(A,B)$,
take a common friend $Y$ of $A,C,X$. These three are distinct, since
$X$ is friends with both $A$ and $B$. This gives a map
$$
S(A,B)\longrightarrow S(A,C).
$$
Two different students $X$ cannot give the same $Y$. Indeed, both would
then be common friends of the two distinct friends $A,Y$, contradicting
our first observation. Interchanging $B,C$ now gives
$|S(A,B)|=|S(A,C)|$.

Join two students by an edge if they are **not** friends and label the
edge with their number of common friends. We have just shown that edges
with a common endpoint have equal labels. The graph is connected, since
otherwise a component and its complement would give the forbidden
partition. Hence all labels are equal. $\square$
-/

namespace Bariz.Turkey.TST2021.P2

open Finset

variable {V : Type} [Fintype V] {F : V → V → Prop} [DecidableRel F]

public structure School (F : V → V → Prop) : Prop where
  self : ∀ a, F a a
  symm : ∀ {a b}, F a b → F b a
  three : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∃ d, F a d ∧ F b d ∧ F c d
  clique : ∀ {a b x y}, a ≠ b → F a b → F a x → F b x → F a y → F b y → F x y
  no_split : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → ¬ ∀ a ∈ S, ∀ b ∉ S, F a b

@[expose] public def common (F : V → V → Prop) [DecidableRel F] (a b : V) : Finset V :=
  univ.filter fun x => F a x ∧ F b x

variable (h : School F) {a b c d : V}

private lemma mem {x : V} : x ∈ common F a b ↔ F a x ∧ F b x := by
  simp [common]

private lemma flip : common F a b = common F b a := by
  ext
  rw [mem, mem, and_comm]

include h

/-- Matching common friends across two nonfriend pairs incident to a. -/
private lemma compare (ab : ¬ F a b) (ac : ¬ F a c) :
    (common F a b).card ≤ (common F a c).card := by
  have pick (x : V) (hx : x ∈ common F a b) : ∃ y, y ∈ common F a c ∧ F x y := by
    obtain ⟨ax, bx⟩ := mem.mp hx
    have ne : a ≠ c := fun eq => ac (eq ▸ h.self a)
    have ax' : a ≠ x := by rintro rfl; exact ab (h.symm bx)
    have cx : c ≠ x := by rintro rfl; exact ac ax
    obtain ⟨y, ay, cy, xy⟩ := h.three a c x ne ax' cx
    exact ⟨y, mem.mpr ⟨ay, cy⟩, xy⟩
  let _ : Nonempty V := ⟨a⟩
  choose! f hf using pick
  refine card_le_card_of_injOn f (fun x hx => (hf x hx).1) ?_
  intro x hx z hz eq
  by_contra ne
  obtain ⟨ax, bx⟩ := mem.mp hx
  obtain ⟨az, bz⟩ := mem.mp hz
  obtain ⟨hy, xy⟩ := hf x hx
  obtain ⟨ay, cy⟩ := mem.mp hy
  have ny : a ≠ f x := fun e => ac (h.symm (e.symm ▸ cy))
  have zy : F z (f x) := eq.symm ▸ (hf z hz).2
  have xz := h.clique ny ay ax (h.symm xy) az (h.symm zy)
  exact ab (h.clique ne xz (h.symm ax) (h.symm az) (h.symm bx) (h.symm bz))

private lemma incident (ab : ¬ F a b) (ac : ¬ F a c) :
    (common F a b).card = (common F a c).card :=
  Nat.le_antisymm (compare h ab ac) (compare h ac ab)

public theorem solution (ab : ¬ F a b) (cd : ¬ F c d) :
    (common F a b).card = (common F c d).card := by
  let S : Set V := {x | ∃ y, ¬ F x y ∧ (common F x y).card = (common F a b).card}
  have ha : a ∈ S := ⟨b, ab, rfl⟩
  have hc : c ∈ S := by
    by_contra out
    apply h.no_split S ⟨a, ha⟩ ⟨c, out⟩
    rintro x ⟨z, xz, same⟩ y hy
    by_contra xy
    apply hy
    exact ⟨x, fun yx => xy (h.symm yx), by rw [flip, incident h xy xz, same]⟩
  obtain ⟨z, cz, eq⟩ := hc
  exact eq.symm.trans (incident h cz cd)

end Bariz.Turkey.TST2021.P2
