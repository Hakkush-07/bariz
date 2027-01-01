module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2009, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364544p2003331)

## Restatement

Alice has $k$ days to connect some utility poles with wires. Each day
she either chooses one pole and connects it to any number of others,
or chooses at most $17$ pairs of poles and connects each pair. Bob
claims that however many poles there are and however Alice connects
them, he can paint the poles with at most $2009$ colors so that no
wire has endpoints of the same color. What is the greatest $k$ for
which Bob is right?

## Solution

**Answer.** $2000$.

Suppose Alice spends $j$ days connecting at most $17$ pairs per day.
Consider just these wires and color the poles using the fewest possible
colors, say $m$. Any two colors must appear together on some wire,
since otherwise we could merge them. Thus
$$
\binom m2\le17j<\binom{j+10}2,
$$
where the strict inequality follows from
$4(j+10)(j+9)-136j=(2j-15)^2+135>0$.
Hence $m\le j+9$. Give each pole chosen as the center of a star
on the other days its own new color. In all, $k+9$ colors suffice,
so Bob is right for $k=2000$.

In $9$ days Alice can connect all pairs of $18$ poles, since
$\binom{18}2=153=9\cdot17$. In each of the next $1992$ days she
connects one new pole to all previous poles. This makes $2010$
pairwise adjacent poles, so $2009$ colors cannot suffice. $\square$

## Formalization

We can fill each star out to all other poles and discard duplicate
wires. A set of at most $17j$ individual wires fits into $j$ days
by assigning them to distinct slots, $17$ per day.
-/

namespace Bariz.Turkey.MO2009.P3

open Finset

variable {V : Type}

@[expose] public def Proper (E : Finset (V × V)) {C : Type} (f : V → C) :=
  ∀ e ∈ E, f e.1 ≠ f e.2

@[expose] public def Guaranteed (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (S : Finset V) (E : Finset (V × V)) (j : ℕ),
    S.card + j ≤ k → E.card ≤ 17 * j → Proper E id →
    ∃ f : V → Fin 2009, Proper E f ∧ ∀ x ∈ S, ∀ y, x ≠ y → f x ≠ f y

private lemma sparse [Fintype V] [DecidableEq V] (E : Finset (V × V)) {j : ℕ}
    (few : E.card ≤ 17 * j)
    (simple : Proper E id) : ∃ f : V → V, Proper E f ∧ (univ.image f).card ≤ j + 9 := by
  classical
  let paints := univ.filter fun f : V → V => Proper E f
  obtain ⟨f, hf, best⟩ := exists_min_image paints (fun f => (univ.image f).card)
    ⟨id, mem_filter.mpr ⟨mem_univ _, simple⟩⟩
  have proper := (mem_filter.mp hf).2
  let U := univ.image f
  let forward := fun e : V × V => (f e.1, f e.2)
  let reverse := fun e : V × V => (f e.2, f e.1)
  have cover : U.offDiag ⊆ E.image forward ∪ E.image reverse := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, ne⟩ := mem_offDiag.mp hab
    by_contra miss
    let g := fun x => if f x = a then b else f x
    have ok : Proper E g := by
      intro e he eq
      have bad := proper e he
      dsimp only [g] at eq
      split at eq <;> split at eq
      · exact bad (by grind)
      · apply miss
        exact mem_union.mpr (.inl (mem_image.mpr ⟨e, he, Prod.ext (by assumption) eq.symm⟩))
      · exact miss (mem_union.mpr (.inr (mem_image.mpr ⟨e, he, Prod.ext (by assumption) eq⟩)))
      · exact bad eq
    have sub : univ.image g ⊆ U.erase a := by
      rw [image_subset_iff]
      intro x hx
      unfold g
      split
      · exact mem_erase.mpr ⟨Ne.symm ne, hb⟩
      · exact mem_erase.mpr ⟨by assumption, mem_image_of_mem f hx⟩
    have small := (best g (mem_filter.mpr ⟨mem_univ _, ok⟩)).trans (card_le_card sub)
    exact (Nat.not_le.mpr (card_lt_card (erase_ssubset ha))) small
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [offDiag_card] at count
  refine ⟨f, proper, ?_⟩
  change U.card ≤ j + 9
  by_contra! h
  have one := Nat.mul_le_mul (show j + 10 ≤ U.card by omega)
    (show j + 9 ≤ U.card - 1 by omega)
  rw [Nat.mul_sub, Nat.mul_one] at one
  have two : 34 * j < (j + 10) * (j + 9) := by
    nlinarith [sq_nonneg ((j : ℤ) * 2 - 15)]
  omega

private lemma upper : Guaranteed 2000 := by
  classical
  intro V inst S E j days few simple
  obtain ⟨f, ok, size⟩ := sparse E few simple
  let U := univ.image f
  let g : V → ↥S ⊕ ↥U := fun x =>
    if h : x ∈ S then .inl ⟨x, h⟩ else .inr ⟨f x, mem_image_of_mem f (mem_univ x)⟩
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥S ⊕ ↥U) (β := Fin 2009) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
      change U.card ≤ j + 9 at size
      omega)
  refine ⟨fun x => embed (g x), ?_, ?_⟩
  · intro e he eq
    have same := embed.injective eq
    have bad := ok e he
    unfold g at same
    split at same <;> split at same <;> simp at same <;> grind
  · intro x hx y ne eq
    have same := embed.injective eq
    unfold g at same
    split at same <;> split at same <;> simp at same <;> grind

private lemma eighteen :
    ((univ : Finset (Fin 18)).offDiag.filter fun e => e.1 < e.2).card ≤ 153 := by
  let U := (univ : Finset (Fin 18)).offDiag
  let T := U.filter fun e => e.1 < e.2
  have sub : T.image Prod.swap ⊆ U \ T := by
    intro a ha
    obtain ⟨⟨i, j⟩, h, rfl⟩ := mem_image.mp ha
    have h' : i < j := (mem_filter.mp h).2
    exact mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h'.ne'⟩,
      fun h => h'.not_gt (mem_filter.mp h).2⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ Prod.swap_injective, card_sdiff_of_subset (filter_subset _ _),
    show U.card = 306 by simp [U, offDiag_card]] at le
  change T.card ≤ 306 - T.card at le
  change T.card ≤ 153
  omega

public theorem solution : IsGreatest {k | Guaranteed k} 2000 := by
  classical
  refine ⟨upper, ?_⟩
  intro k hk
  by_contra! big
  let V := Fin 18 ⊕ Fin 1992
  let S : Finset V := univ.image Sum.inr
  let F := (univ : Finset (Fin 18)).offDiag.filter fun e => e.1 < e.2
  let pair : Fin 18 × Fin 18 → V × V := fun e => (.inl e.1, .inl e.2)
  have sz : S.card ≤ 1992 := card_image_le.trans (by simp)
  have simple : Proper (F.image pair) id := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact fun h => (mem_filter.mp hp).2.ne (Sum.inl.inj h)
  obtain ⟨f, ok, star⟩ := hk V S (F.image pair) 9 (by omega)
    (card_image_le.trans eighteen) simple
  have adj (i j : Fin 18) (h : i < j) : f (.inl i) ≠ f (.inl j) :=
    ok (pair (i,j)) (mem_image_of_mem pair (mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h.ne⟩, h⟩))
  have mem (i : Fin 1992) : (.inr i : V) ∈ S := mem_image_of_mem Sum.inr (mem_univ _)
  have inj : Function.Injective f := by
    rintro (i | i) (j | j) eq
    · rcases lt_trichotomy i j with h | h | h
      · exact (adj _ _ h eq).elim
      · rw [h]
      · exact (adj _ _ h eq.symm).elim
    · exact (star _ (mem j) _ (by simp) eq.symm).elim
    · exact (star _ (mem i) _ (by simp) eq).elim
    · by_contra ne
      exact star _ (mem i) _ ne eq
  have := Fintype.card_le_of_injective f inj
  simp [V] at this

end Bariz.Turkey.MO2009.P3
