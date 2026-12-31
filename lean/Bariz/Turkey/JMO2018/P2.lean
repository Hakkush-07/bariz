module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.ByContra

/-!
# Turkey Junior Mathematical Olympiad 2018, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1765919p11562976)

## Restatement

Rooks are placed on distinct squares of an $n\times n$ chessboard.
A rook attacks a square in its row or column if all the squares strictly
between them are empty. Any two rooks that do not attack each other
attack a common empty square. What is the maximum number of rooks?

## Solution

**Answer.** $n+\lfloor n/2\rfloor$.

No row can contain three rooks, since the middle one would block the
other two. Call a row with two rooks a double row. Suppose two double
rows have a rook in the same column $c$, and their other rooks are in
columns $a$ and $b$, respectively. The rook in column $c$ in the first
row and the one in column $b$ in the second row can only meet at the
square in column $b$ in the first row. Thus $a\ne b$ and $a$ is not
between $c$ and $b$. Similarly $b$ is not between $c$ and $a$.
Therefore $c$ lies between $a$ and $b$, so the two remaining rooks
cannot attack a common empty square. This is a contradiction.

Thus the double rows use disjoint pairs of columns. There are at most
$\lfloor n/2\rfloor$ such rows, giving the desired bound.

Place rooks on the main diagonal and on the upper half of the other
diagonal, omitting the center. To see why this works, consider the
outermost layer. There are rooks at the top left, top right and bottom
right, and they satisfy the condition among themselves. For an interior
rook the only directions that can be blocked are right for a diagonal
rook above the center, up for a diagonal rook below it, and left and
down for a rook on the other diagonal. Hence it has an unobstructed
path to at least one of the two sides meeting at each occupied corner.
The corner rook attacks the same empty square along that side.
Removing the outer layer leaves the same construction on a smaller
board, which proves the claim. $\square$
-/

namespace Bariz.Turkey.JMO2018.P2

open Finset

public abbrev Board (n : ℕ) := Fin n → Finset (Fin n)
variable {n : ℕ} {B : Board n} {r s a b c : Fin n}

@[expose] public def Between (a x b : Fin n) : Prop := a < x ∧ x < b ∨ b < x ∧ x < a

@[expose] public def Row (B : Board n) (r a b : Fin n) : Prop :=
  ∀ x ∈ B r, ¬Between a x b

@[expose] public def Col (B : Board n) (a r s : Fin n) : Prop :=
  ∀ x, a ∈ B x → ¬Between r x s

@[expose] public def Attacks (B : Board n) (r a s b : Fin n) : Prop :=
  (r = s ∧ a ≠ b ∧ Row B r a b) ∨ (a = b ∧ r ≠ s ∧ Col B a r s)

@[expose] public def Valid (B : Board n) : Prop :=
  ∀ r, ∀ a ∈ B r, ∀ s, ∀ b ∈ B s, (r, a) ≠ (s, b) →
    Attacks B r a s b ∨ ∃ i j, j ∉ B i ∧ Attacks B r a i j ∧ Attacks B s b i j

@[expose] public def count (B : Board n) := ∑ r, (B r).card

private lemma sameRow (h : Valid B) (ha : a ∈ B r) (hb : b ∈ B r) (hc : c ∈ B r)
    (ne : a ≠ b) : ¬Between a c b := by
  rcases h r a ha r b hb (by simp [ne]) with hit | ⟨i, j, empty, x, y⟩
  · rcases hit with ⟨_, _, clear⟩ | ⟨e, _⟩
    · exact clear c hc
    · contradiction
  · rcases x with ⟨rfl, _, row⟩ | ⟨rfl, off, _⟩ <;>
      rcases y with ⟨eq, _, row'⟩ | ⟨eq, off', _⟩
    · have := row c hc
      have := row' c hc
      have diff : c ≠ j := by rintro rfl; contradiction
      unfold Between at *
      omega
    · exact (off' rfl).elim
    · exact (off eq).elim
    · exact (ne eq.symm).elim

private lemma atMostTwo (h : Valid B) (r : Fin n) : (B r).card ≤ 2 := by
  by_contra! many
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp many
  have := sameRow h ha hb hc ab
  have := sameRow h ha hc hb ac
  have := sameRow h hb hc ha bc
  unfold Between at *
  omega

/-- A pair in different rows and columns must see one of the other corners. -/
private def Corner (B : Board n) (r a s b : Fin n) :=
  b ∉ B r ∧ Row B r a b ∧ Col B b s r

private lemma corners (h : Valid B) (ha : a ∈ B r) (hb : b ∈ B s)
    (rs : r ≠ s) (ab : a ≠ b) : Corner B r a s b ∨ Corner B s b r a := by
  rcases h r a ha s b hb (by simp [rs]) with hit | ⟨i, j, empty, x, y⟩
  · exact (hit.elim (fun e => rs e.1) fun e => ab e.1).elim
  rcases x with ⟨rfl, _, row⟩ | ⟨rfl, _, col⟩ <;>
    rcases y with ⟨rfl, _, row'⟩ | ⟨rfl, _, col'⟩
  · contradiction
  · exact Or.inl ⟨empty, row, col'⟩
  · exact Or.inr ⟨empty, row', col⟩
  · contradiction

private lemma noOverlap (h : Valid B) (rs : r ≠ s)
    (cr : c ∈ B r) (cs : c ∈ B s) (ar : a ∈ B r) (bs : b ∈ B s)
    (ac : a ≠ c) (bc : b ≠ c) : False := by
  have first := (corners h cr bs rs bc.symm).resolve_right (fun h => h.1 cs)
  have second := (corners h cs ar rs.symm ac.symm).resolve_right (fun h => h.1 cr)
  have ab : a ≠ b := by rintro rfl; exact first.1 ar
  have := first.2.1 a ar
  have := second.2.1 b bs
  rcases corners h ar bs rs ab with good | good
  · have := good.2.1 c cr
    unfold Between at *
    omega
  · have := good.2.1 c cs
    unfold Between at *
    omega

private lemma upper (h : Valid B) : count B ≤ n + n / 2 := by
  let rows := univ.filter fun r => (B r).card = 2
  have another (r) (hr : r ∈ rows) (c) (hc : c ∈ B r) : ∃ a ∈ B r, a ≠ c := by
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp
      (show 1 < (B r).card by rw [(mem_filter.mp hr).2]; decide)
    by_cases e : a = c
    · exact ⟨b, hb, e ▸ ab.symm⟩
    · exact ⟨a, ha, e⟩
  have dis : (rows : Set (Fin n)).PairwiseDisjoint B := by
    intro r hr s hs ne
    apply disjoint_left.mpr
    intro c cr cs
    obtain ⟨a, ar, ac⟩ := another r hr c cr
    obtain ⟨b, bs, bc⟩ := another s hs c cs
    exact noOverlap h ne cr cs ar bs ac bc
  have cap : (rows.biUnion B).card ≤ n := by simpa using card_le_univ (rows.biUnion B)
  rw [card_biUnion dis, sum_const_nat (m := 2) (fun _ hr => (mem_filter.mp hr).2)] at cap
  calc
    count B ≤ ∑ r : Fin n, (1 + if (B r).card = 2 then 1 else 0) := by
      apply sum_le_sum
      intro r _
      have := atMostTwo h r
      split <;> omega
    _ = n + rows.card := by rw [sum_add_distrib, ← sum_filter]; simp [rows]
    _ ≤ _ := by unfold rows; omega

/-- A full diagonal and the upper half of the other diagonal. -/
private def pattern (n : ℕ) : Board n :=
  fun i => if i.val < n / 2 then {i, i.rev} else {i}

private lemma occupied (r a : Fin n) :
    a ∈ pattern n r ↔ a = r ∨ (r.val < n / 2 ∧ a.val + r.val + 1 = n) := by
  unfold pattern
  split
  · simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_rev]
    omega
  · rw [mem_singleton]
    omega

private lemma clearRow (ha : a ∈ pattern n r) (hb : b ∈ pattern n r) :
    Row (pattern n) r a b := by
  intro x hx
  rw [occupied] at ha hb hx
  unfold Between
  omega

private lemma clearCol (ha : a ∈ pattern n r) (hb : a ∈ pattern n s) :
    Col (pattern n) a r s := by
  intro x hx
  rw [occupied] at ha hb hx
  unfold Between
  omega

private lemma obstructed (bad : ¬Corner B r a s b) :
    (∃ x ∈ B r, x = b ∨ Between a x b) ∨ (∃ x, b ∈ B x ∧ Between s x r) := by
  by_cases hit : b ∈ B r
  · exact .inl ⟨b, hit, .inl rfl⟩
  unfold Corner Row Col at bad
  by_contra! ok
  exact bad ⟨hit, fun x hx => (ok.1 x hx).2, ok.2⟩

private lemma visible (ha : a ∈ pattern n r) (hb : b ∈ pattern n s) (rs : r ≠ s)
    (ab : a ≠ b) : Corner (pattern n) r a s b ∨ Corner (pattern n) s b r a := by
  by_contra! bad
  rw [occupied] at ha hb
  rcases obstructed bad.1 with ⟨x, hx, fx⟩ | ⟨x, hx, fx⟩ <;>
    rcases obstructed bad.2 with ⟨y, hy, fy⟩ | ⟨y, hy, fy⟩
  all_goals rw [occupied] at hx hy
  all_goals unfold Between at fx fy
  all_goals omega

private lemma legal (n : ℕ) : Valid (pattern n) := by
  intro r a ha s b hb ne
  by_cases same : r = s
  · subst s
    exact .inl (.inl ⟨rfl, by simpa using ne, clearRow ha hb⟩)
  by_cases eq : a = b
  · subst b
    exact .inl (.inr ⟨rfl, same, clearCol ha hb⟩)
  right
  rcases visible ha hb same eq with ⟨empty, row, col⟩ | ⟨empty, row, col⟩
  · exact ⟨r, b, empty, .inl ⟨rfl, eq, row⟩, .inr ⟨rfl, Ne.symm same, col⟩⟩
  · exact ⟨s, a, empty, .inr ⟨rfl, same, col⟩, .inl ⟨rfl, Ne.symm eq, row⟩⟩

private lemma size (n : ℕ) : count (pattern n) = n + n / 2 := by
  have half : (univ.filter fun i : Fin n => i.val < n / 2).card = n / 2 := by
    conv => rhs; rw [← card_range (n / 2)]
    apply card_bij (fun i _ => i.val)
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    · exact fun _ _ _ _ e => Fin.ext e
    · intro i hi
      have := mem_range.mp hi
      exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, this⟩, rfl⟩
  have row (i : Fin n) : (pattern n i).card = 1 + if i.val < n / 2 then 1 else 0 := by
    unfold pattern
    split
    · exact card_pair (by rw [Ne, Fin.ext_iff, Fin.val_rev]; omega)
    · exact card_singleton _
  simp_rw [count, row]
  rw [sum_add_distrib, ← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl)]
  simp [half]

public theorem solution (n : ℕ) :
    IsGreatest {k | ∃ B : Board n, Valid B ∧ count B = k} (n + n / 2) := by
  refine ⟨⟨_, legal n, size n⟩, ?_⟩
  rintro k ⟨B, h, rfl⟩
  exact upper h

end Bariz.Turkey.JMO2018.P2
