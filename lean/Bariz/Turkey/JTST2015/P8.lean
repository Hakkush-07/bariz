module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Turkey JBMO Team Selection Test 2015, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261880p6554028)

## Restatement

Colour the points of $\{0,1,\ldots,99\}^2$ red or white. Coordinates are
taken modulo $100$. Every unit square with sides parallel to the axes must
have at least one red corner. Changing any one red point to white breaks
this condition. What is the greatest possible number of red points?

## Solution

**Answer.** $5000$.

For each red point choose a unit square in which it is the only red corner.
Draw arrows from the point to the two adjacent white corners of this square.

At most two arrows can end at any white point $W$. Indeed, among any three
incoming arrows two must be opposite, say from the left and right. But then
an arrow from above or below is impossible. Its chosen square would have to
use one of the two red neighbours to the left and right of $W$.

Thus twice the number of red points is at most twice the number of white
points. This gives the upper bound $5000$.

Colour $(x,y)$ red if $x+y$ is $0$ or $1$ modulo $4$. Exactly half the
points are red. Each unit square has three consecutive residues among its
corners, so it contains a red point. A red point of residue $0$ is the only
red corner of the square extending left and down from it. For residue $1$
use the square extending right and up. $\square$
-/

namespace Bariz.Turkey.JTST2015.P8

open Finset

public abbrev Index := Fin 100
public abbrev Point := Index × Index

@[expose] public def shift (i : Index) (s : Bool) := if s then i + 1 else i - 1

@[expose] public def H (p : Point) (s : Bool) : Point := (shift p.1 s, p.2)
@[expose] public def V (p : Point) (t : Bool) : Point := (p.1, shift p.2 t)

/-- Allow every corner as the starting point of a square. -/
@[expose] public def Covers (R : Finset Point) : Prop :=
  ∀ p s t, p ∈ R ∨ H p s ∈ R ∨ V p t ∈ R ∨ V (H p s) t ∈ R

@[expose] public def Critical (R : Finset Point) : Prop :=
  Covers R ∧ ∀ p ∈ R, ¬Covers (R.erase p)

private def Alone (R : Finset Point) (p : Point) (s t : Bool) : Prop :=
  H p s ∉ R ∧ V p t ∉ R ∧ V (H p s) t ∉ R

@[simp] private lemma back (i : Index) (s : Bool) : shift (shift i s) (!s) = i := by
  cases s <;> simp [shift]

@[simp] private lemma changed (i : Index) (s : Bool) : shift i s ≠ i := by
  cases s <;> simp [shift]

@[simp] private lemma changed' (i : Index) (s : Bool) : i ≠ shift i s :=
  (changed i s).symm

variable {R : Finset Point} {p : Point}

private lemma square (h : Critical R) (hp : p ∈ R) : ∃ s t, Alone R p s t := by
  have bad := h.2 p hp
  unfold Covers at bad
  push Not at bad
  obtain ⟨q, s, t, a, b, c, d⟩ := bad
  have only {x : Point} (miss : x ∉ R.erase p) (e : x ∈ R) : p = x :=
    (Classical.byContradiction fun ne => miss (mem_erase.mpr ⟨Ne.symm ne, e⟩))
  obtain ⟨i,j⟩ := q
  rcases h.1 (i,j) s t with e | e | e | e
  · have := only a e
    subst p
    exact ⟨s, t, by simpa [Alone, H, V] using And.intro b (And.intro c d)⟩
  · have := only b e
    subst p
    exact ⟨!s, t, by simpa [Alone, H, V] using And.intro a (And.intro d c)⟩
  · have := only c e
    subst p
    exact ⟨s, !t, by simpa [Alone, H, V] using And.intro d (And.intro a b)⟩
  · have := only d e
    subst p
    exact ⟨!s, !t, by simpa [Alone, H, V] using And.intro c (And.intro b a)⟩

private def side (p : Point) (axis sign : Bool) := if axis then H p sign else V p sign

private lemma otherEnd (p : Point) (a s : Bool) : side (side p a s) a (!s) = p := by
  cases a <;> simp [side, H, V]

-- A receiving point has two slots. Use the axis unless both neighbours on
-- that axis are red. In that case no arrow comes from the other axis.
private def slot (R : Finset Point) (p : Point) (a s : Bool) : Bool :=
  if side p a (!s) ∈ R then s else a

private def Incoming (R : Finset Point) (p : Point) (a s : Bool) : Prop :=
  side p a s ∈ R ∧ ∃ t, side p (!a) t ∉ R

private lemma separate {a b s t : Bool} (hs : Incoming R p a s) (ht : Incoming R p b t)
    (eq : slot R p a s = slot R p b t) : a = b ∧ s = t := by
  obtain ⟨red, u, white⟩ := hs
  obtain ⟨red', v, white'⟩ := ht
  by_cases ab : a = b
  · subst b
    refine ⟨rfl, ?_⟩
    by_contra ne
    have e : (!s) = t := by cases s <;> cases t <;> simp_all
    subst t
    simp [slot, red, red'] at eq
  · have e : (!a) = b := by cases a <;> cases b <;> simp_all
    subst b
    rw [Bool.not_not] at white'
    have us : v = (!s) := by
      have : v ≠ s := fun h => white' (h ▸ red)
      cases v <;> cases s <;> simp_all
    have vt : u = (!t) := by
      have : u ≠ t := fun h => white (h ▸ red')
      cases u <;> cases t <;> simp_all
    subst v u
    simp [slot, white', white] at eq

private lemma upper (h : Critical R) : R.card ≤ 5000 := by
  classical
  have ex (p : Point) : ∃ s t, p ∈ R → Alone R p s t := by
    by_cases hp : p ∈ R
    · obtain ⟨s,t,e⟩ := square h hp
      exact ⟨s,t,fun _ => e⟩
    · exact ⟨false,false,fun e => (hp e).elim⟩
  choose s t hs using ex
  let d (p : Point) (a : Bool) := if a then s p else t p
  let dest (p : Point) (a : Bool) := side p a (d p a)
  let send (x : Point × Bool) :=
    (dest x.1 x.2, slot R (dest x.1 x.2) x.2 (!(d x.1 x.2)))
  have white (p : Point) (hp : p ∈ R) (a : Bool) : dest p a ∉ R := by
    obtain ⟨e, f, _⟩ := hs p hp
    cases a
    · exact f
    · exact e
  have receive (p : Point) (hp : p ∈ R) (a : Bool) :
      Incoming R (dest p a) a (!(d p a)) := by
    refine ⟨by unfold dest; rwa [otherEnd], ?_⟩
    have diag := (hs p hp).2.2
    cases a
    · exact ⟨s p, diag⟩
    · exact ⟨t p, diag⟩
  have count : (R ×ˢ (univ : Finset Bool)).card ≤
      (Rᶜ ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn send
    · rintro ⟨p,a⟩ he
      change (p,a) ∈ R ×ˢ (univ : Finset Bool) at he
      change send (p,a) ∈ Rᶜ ×ˢ (univ : Finset Bool)
      rw [mem_product, mem_compl]
      exact ⟨white p (mem_product.mp he).1 a, mem_univ _⟩
    · rintro ⟨p,a⟩ hp ⟨q,b⟩ hq eq
      obtain ⟨same, mark⟩ := Prod.mk.inj eq
      change dest p a = dest q b at same
      change slot R (dest p a) a (!(d p a)) = slot R (dest q b) b (!(d q b)) at mark
      have in₁ := receive p (mem_product.mp hp).1 a
      rw [same] at mark in₁
      obtain ⟨rfl, e⟩ := separate in₁ (receive q (mem_product.mp hq).1 b) mark
      have end₁ : side (dest p a) a (!(d p a)) = p := otherEnd ..
      rw [same, e, show side (dest q a) a (!(d q a)) = q from otherEnd ..] at end₁
      exact Prod.ext end₁.symm rfl
  simp only [card_product, card_compl, card_univ, Fintype.card_bool, Point,
    Fintype.card_prod, Index, Fintype.card_fin] at count
  omega

private lemma missing {s t : Bool} (h : Alone R p s t) : ¬Covers (R.erase p) := by
  intro cover
  obtain ⟨a, b, c⟩ := h
  rcases cover p s t with h | h | h | h
  · exact notMem_erase _ _ h
  · exact a (mem_of_mem_erase h)
  · exact b (mem_of_mem_erase h)
  · exact c (mem_of_mem_erase h)

private lemma halfCount (R : Finset Point) (h : R.card = Rᶜ.card) : R.card = 5000 := by
  simp only [card_compl, Point, Fintype.card_prod, Index, Fintype.card_fin] at h
  omega

private def striped := (univ : Finset Point).filter fun p => (p.1.val + p.2.val) % 4 < 2

private lemma red (p : Point) : p ∈ striped ↔ (p.1.val + p.2.val) % 4 < 2 := by
  simp [striped]

private lemma construct (red : ∀ p : Point, p ∈ R ↔ (p.1.val + p.2.val) % 4 < 2) :
    Critical R := by
  constructor
  · intro p s t
    simp only [red, H, V]
    cases s <;> cases t <;> simp only [shift, Bool.false_eq_true, ↓reduceIte,
      Fin.add_def, Fin.sub_def, Fin.val_one] <;> omega
  · intro p hp cover
    rw [red] at hp
    have alone : ∃ s t, Alone R p s t := by
      rcases (show (p.1.val + p.2.val) % 4 = 0 ∨ (p.1.val + p.2.val) % 4 = 1 by omega) with e | e
      · refine ⟨false, false, ?_⟩
        simp only [Alone, red, V, H, shift, Bool.false_eq_true, ↓reduceIte, Fin.sub_def,
          Fin.val_one]
        omega
      · refine ⟨true, true, ?_⟩
        simp only [Alone, red, V, H, shift, ↓reduceIte, Fin.add_def, Fin.val_one]
        omega
    obtain ⟨s, t, a, b, c⟩ := alone
    exact missing (s := s) (t := t) ⟨a,b,c⟩ cover

private lemma swapCount {α : Type} [Fintype α] [DecidableEq α] (T : Finset α)
    (f g : α → α) (h : ∀ p, p ∈ T → f p ∉ T) (k : ∀ p, p ∉ T → g p ∈ T)
    (gf : ∀ p, g (f p) = p) (fg : ∀ p, f (g p) = p) : T.card = Tᶜ.card :=
  card_bij' (fun p _ => f p) (fun p _ => g p)
    (fun p hp => mem_compl.mpr (h p hp)) (fun p hp => k p (mem_compl.mp hp))
    (fun p _ => gf p) (fun p _ => fg p)

private lemma half (red : ∀ p : Point, p ∈ R ↔ (p.1.val + p.2.val) % 4 < 2) :
    R.card = 5000 := by
  apply halfCount
  refine swapCount R (fun p => (p.1 + 2, p.2)) (fun p => (p.1 - 2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [red] at hp
    rw [red]
    change ¬(((p.1.val + 2) % 100 + p.2.val) % 4 < 2)
    omega
  · intro p hp
    rw [red] at hp
    rw [red]
    change ((100 - 2 + p.1.val) % 100 + p.2.val) % 4 < 2
    omega
  · intro p
    simp
  · intro p
    simp

public theorem solution :
    (∀ R, Critical R → R.card ≤ 5000) ∧ ∃ R, Critical R ∧ R.card = 5000 :=
  ⟨fun _ h => upper h, striped, construct red, half red⟩

end Bariz.Turkey.JTST2015.P8
