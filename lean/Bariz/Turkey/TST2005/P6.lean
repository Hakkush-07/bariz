module

public import Mathlib.Data.List.Cycle
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Turkey Team Selection Test 2005, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433450p2449279)

## Restatement

We have $5040$ balls in $k$ colours, with equally many of each colour.
They are put into $2520$ bags, each containing two balls of different
colours. Find the smallest possible $k$ for which, however the bags are
filled, we can arrange them around a circle so that neighbouring bags
have no colour in common.

## Solution

**Answer.** $6$.

For two or three colours any two bags overlap. For four colours take
$630$ copies of each of $AB,CD,AC,BD$. Starting with $AB$ forces us to
alternate $AB$ and $CD$, leaving no place for the other bags.
For five colours take $1008$ bags $AB$ and $504$ each of $CD,DE,EC$.
Each bag of the latter three types must be followed by $AB$, but
there are $1512$ such bags and only $1008$ bags $AB$.

Now let there be six colours and $r$ balls of each. We prove the result
for every $r\ge1$ by induction. Call colours partners if they occur
together in some bag. The partners of any $s$ colours include at least
$s$ colours, since the $rs$ balls have $rs$ distinct partners among the
balls. By Hall's marriage theorem there is a permutation taking each
colour to a partner.

No cycle of this permutation has length one. If all cycles are even,
alternate edges in each cycle give three bags $AB,CD,EF$ covering the
colours. Otherwise we have two triangles $AB,BC,CA$ and $DE,EF,FD$.
Remove these three or six bags. Each colour loses one or two balls,
respectively, so we can arrange the remaining bags by induction.

To insert the removed bags, find a gap $X,Y$ where $X$ meets $AB$ and
$Y$ does not. Such a gap exists in any nonempty remaining circle, since
with $s$ balls of each colour, at most $2s$ of its $3s$ bags meet $AB$.
Put $AB$ next to $Y$. In the first case at least one of $CD,EF$ misses
$X$, so put it next to $X$ and the other in between. In the second case
at least one of $DE,EF,FD$ misses $X$. Start with it next to $X$ and
alternate triangles, ending with $AB$. If no bags remain, simply circle
the matching or alternate the triangles. Finally take $r=840$. $\square$
-/

namespace Bariz.Turkey.TST2005.P6

open Finset

public abbrev Bag (k : ℕ) := Finset (Fin k)

public def freq {k : ℕ} (l : List (Bag k)) (i : Fin k) : ℕ :=
  (l.map (fun x ↦ if i ∈ x then (1 : ℕ) else 0)).sum

public def Regular {k : ℕ} (l : List (Bag k)) (r : ℕ) : Prop :=
  (∀ x ∈ l, #x = 2) ∧ ∀ i, freq l i = r

public def Ringed {k : ℕ} (l : List (Bag k)) : Prop :=
  l = [] ∨ ∃ x t, l.Perm (x :: t) ∧ List.IsChain Disjoint (x :: (t ++ [x]))

public def Works (k : ℕ) : Prop :=
  2 ≤ k ∧ k ∣ 5040 ∧ ∀ l : List (Bag k), l.length = 2520 → Regular l (5040 / k) → Ringed l

section Upper

private abbrev B := Bag 6
private abbrev V := Fin 6

variable {l : List B} {r : ℕ}

-- Count the balls whose colours lie in a specified set.
private def balls (l : List B) (s : B) := ∑ i ∈ s, freq l i

private lemma balls_cons (x s : B) (l : List B) :
    balls (x :: l) s = #(s ∩ x) + balls l s := by
  have eq (i : V) : freq (x :: l) i = (if i ∈ x then 1 else 0) + freq l i := rfl
  unfold balls
  simp_rw [eq]
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, ← card_eq_sum_ones]

private lemma balls_regular (h : Regular l r) (s : B) : balls l s = #s * r := by
  unfold balls
  simp_rw [h.2]
  rw [sum_const]
  rfl

private lemma length_regular (h : Regular l r) : l.length = 3 * r := by
  have count (u : List B) (hu : ∀ x ∈ u, #x = 2) : balls u univ = 2 * u.length := by
    induction u with
    | nil => simp [balls, freq]
    | cons x u ih =>
      rw [balls_cons, univ_inter, hu x (by simp), ih (by
        intro y hy; exact hu y (List.mem_cons_of_mem _ hy)), List.length_cons]
      omega
  have e := count l h.1
  rw [balls_regular h, card_univ, Fintype.card_fin] at e
  omega

private def partners (l : List B) (i : V) : B :=
  univ.filter (fun j ↦ i ≠ j ∧ ({i, j} : B) ∈ l)

private lemma pair_count (s : B) {i j : V} (h : i ≠ j) :
    #(s ∩ {i, j}) = (if i ∈ s then 1 else 0) + (if j ∈ s then 1 else 0) := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [*, inter_insert_of_mem, inter_insert_of_notMem]

private lemma hall (h : Regular l r) (hr : 0 < r) :
    ∃ f : V → V, Function.Injective f ∧ ∀ i, f i ∈ partners l i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro s
  let t := s.biUnion (partners l)
  have mate (i j : V) (ij : i ≠ j) (hij : ({i, j} : B) ∈ l) (hi : i ∈ s) : j ∈ t :=
    mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ij, hij⟩⟩
  have bound (x : B) (hx : x ∈ l) : #(s ∩ x) ≤ #(t ∩ x) := by
    obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp (h.1 x hx)
    have h₁ := mate i j ne hx
    have h₂ := mate j i ne.symm (by rwa [pair_comm])
    rw [pair_count s ne, pair_count t ne]
    split_ifs <;> grind
  have count (u : List B) (hu : u ⊆ l) : balls u s ≤ balls u t := by
    induction u with
    | nil => simp [balls, freq]
    | cons x u ih =>
      rw [balls_cons, balls_cons]
      exact Nat.add_le_add (bound x (hu (by simp))) (ih (fun _ hy ↦ hu (List.mem_cons_of_mem _ hy)))
  have e := count l (by rfl)
  rw [balls_regular h, balls_regular h] at e
  exact Nat.le_of_mul_le_mul_right e hr


private def Shape (l : List B) : Prop :=
  ∃ a b c d e f : V, [a, b, c, d, e, f].Nodup ∧
    (({a, b} : B) ∈ l ∧ ({c, d} : B) ∈ l ∧ ({e, f} : B) ∈ l ∨
      ({a, b} : B) ∈ l ∧ ({b, c} : B) ∈ l ∧ ({c, a} : B) ∈ l ∧
      ({d, e} : B) ∈ l ∧ ({e, f} : B) ∈ l ∧ ({f, d} : B) ∈ l)

private lemma cover {a b c d e f : V} (h : [a, b, c, d, e, f].Nodup) (z : V) :
    z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f := by
  have eq := eq_univ_of_card _ ((List.toFinset_card_of_nodup h).trans (Fintype.card_fin 6).symm)
  have hz := List.mem_toFinset.mp (show z ∈ [a, b, c, d, e, f].toFinset by rw [eq]; simp)
  simpa using hz

-- After choosing two disjoint directed edges, consider the two unused colours.
private lemma last_two (σ : V → V) (inj : Function.Injective σ)
    (free : ∀ i, i ≠ σ i) (bag : ∀ i, ({i,σ i} : B) ∈ l)
    (a b c d e f : V) (six : [a, b, c, d, e, f].Nodup)
    (ab : σ a = b) (cd : σ c = d) (ea : σ e = a) (fc : σ f = c) :
    Shape l := by
  have h₁ := cover six (σ b)
  have h₂ := cover six (σ d)
  have h : [a, b, c, d, e, f].Nodup := six
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at h
  have ne (x y : V) : σ x = σ y → x = y := @inj x y
  have bf : σ b = e ∨ σ b = f := by grind
  have bd : σ d = e ∨ σ d = f := by grind
  rcases bf with be | bf
  · have df : σ d = f := by grind
    refine ⟨a, b, e, c, d, f, ?_, .inr ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      grind
    · exact ⟨by rw [← ab]; exact bag _, by rw [← be]; exact bag _, by rw [← ea]; exact bag _,
        by rw [← cd]; exact bag _, by rw [← df]; exact bag _, by rw [← fc]; exact bag _⟩
  · refine ⟨e, a, b, f, c, d, ?_, .inl ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      grind
    · exact ⟨by rw [← ea]; exact bag _, by rw [← bf]; exact bag _, by rw [← cd]; exact bag _⟩

private lemma shape (h : Regular l r) (hr : 0 < r) : Shape l := by
  obtain ⟨σ, inj, partners'⟩ := hall h hr
  have free (i : V) := (mem_filter.mp (partners' i)).2.1
  have bag (i : V) := (mem_filter.mp (partners' i)).2.2
  let a : V := 0
  let b := σ a
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective inj a
  have lt : #({a, b, u} : B) < #(univ : B) := by
    rw [card_univ, Fintype.card_fin]
    have := card_insert_le a ({b, u} : B)
    have := card_insert_le b ({u} : B)
    rw [card_singleton] at this
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert, mem_singleton, not_or] at hc
  let d := σ c
  have ab : a ≠ b := free a
  have cd : c ≠ d := free c
  have da : d ≠ a := fun e ↦ hc.2.2 (inj (e.trans hu.symm))
  have db : d ≠ b := fun e ↦ hc.1 (inj e)
  let t : B := {a, b, c, d}
  have four : #t = 4 := by
    unfold t
    rw [card_insert_of_notMem (by simp [ab, Ne.symm hc.1, da.symm]),
      card_insert_of_notMem (by simp [Ne.symm hc.2.1, db.symm]), card_pair cd]
  obtain ⟨e, f, ef, left⟩ := card_eq_two.mp (show #tᶜ = 2 by
    rw [card_compl, Fintype.card_fin, four])
  have he : e ∉ t := mem_compl.mp (by rw [left]; simp)
  have hf : f ∉ t := mem_compl.mp (by rw [left]; simp)
  simp only [t, mem_insert, mem_singleton, not_or] at he hf
  have six : [a, b, c, d, e, f].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
    grind
  by_cases yes : ({e, f} : B) ∈ l
  · exact ⟨a, b, c, d, e, f, six, .inl ⟨bag a, bag c, yes⟩⟩
  have ne : σ e ≠ f := fun he ↦ yes (he ▸ bag e)
  have nf : σ f ≠ e := fun hf ↦ yes (by rw [pair_comm]; exact hf ▸ bag f)
  have ne' : σ e ≠ b := fun z ↦ he.1 (inj z)
  have nf' : σ f ≠ b := fun z ↦ hf.1 (inj z)
  have ne'' : σ e ≠ d := fun z ↦ he.2.2.1 (inj z)
  have nf'' : σ f ≠ d := fun z ↦ hf.2.2.1 (inj z)
  have images : (σ e = a ∧ σ f = c) ∨ (σ f = a ∧ σ e = c) := by
    have := cover six (σ f)
    have := cover six (σ e)
    have := free e
    have := free f
    have diff : σ e ≠ σ f := fun z ↦ ef (inj z)
    grind
  rcases images with ⟨ea, fc⟩ | ⟨fa, ec⟩
  · exact last_two σ inj free bag a b c d e f six rfl rfl ea fc
  · have six' : [a, b, c, d, f, e].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
      grind
    exact last_two σ inj free bag a b c d f e six' rfl rfl fa ec


private def Insertable (u : List B) : Prop :=
  ∃ A : B, #A = 2 ∧ ∀ X : B, #X = 2 → ¬ Disjoint X A →
    ∃ p : List B, u.Perm (p ++ [A]) ∧ List.IsChain Disjoint (X :: (p ++ [A]))


-- A bag meeting A has only one other ball with which to obstruct its neighbours.
private lemma available {A X D E F : B} (hx : #X = 2) (hit : ¬ Disjoint X A)
    (ad : Disjoint A D) (ae : Disjoint A E) (af : Disjoint A F)
    (none : ∀ i ∈ D, i ∈ E → i ∉ F) :
    Disjoint X D ∨ Disjoint X E ∨ Disjoint X F := by
  obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp hx
  rw [disjoint_left] at ad ae af
  simp only [disjoint_insert_left, disjoint_singleton_left] at hit ⊢
  grind

private lemma matching_order {A D E : B} (ha : #A = 2)
    (ad : Disjoint A D) (ae : Disjoint A E) (de : Disjoint D E) :
    Insertable [A, D, E] := by
  refine ⟨A, ha, ?_⟩
  intro X hx hit
  rcases available hx hit ad ae ae (fun i h h' ↦ (disjoint_left.mp de h h').elim) with
    xd | xe | xe
  · refine ⟨[D, E], ?_, ?_⟩
    · exact List.perm_append_comm (l₁ := [A]) (l₂ := [D, E])
    · simp [xd, de, ae.symm]
  all_goals
    refine ⟨[E, D], ?_, ?_⟩
    · exact (List.Perm.cons A (List.Perm.swap E D [])).trans
        (List.perm_append_comm (l₁ := [A]) (l₂ := [E, D]))
    · simp [xe, de.symm, ad.symm]

private lemma triangle_order {A B' C D E F : B} (ha : #A = 2)
    (ad : Disjoint A D) (ae : Disjoint A E) (af : Disjoint A F)
    (bd : Disjoint B' D) (be : Disjoint B' E) (bf : Disjoint B' F)
    (cd : Disjoint C D) (ce : Disjoint C E) (cf : Disjoint C F)
    (none : ∀ i ∈ D, i ∈ E → i ∉ F) :
    Insertable [A, B', C, D, E, F] := by
  refine ⟨A, ha, ?_⟩
  intro X hx hit
  rcases available hx hit ad ae af none with xd | xe | xf
  · refine ⟨[D, B', E, C, F], ?_, ?_⟩
    · rw [List.perm_iff_count]
      intro x
      simp only [List.cons_append, List.nil_append, List.count_cons]
      ac_rfl
    · simp [xd, bd.symm, be, ce.symm, cf, af.symm]
  · refine ⟨[E, B', D, C, F], ?_, ?_⟩
    · rw [List.perm_iff_count]
      intro x
      simp only [List.cons_append, List.nil_append, List.count_cons]
      ac_rfl
    · simp [xe, be.symm, bd, cd.symm, cf, af.symm]
  · refine ⟨[F, B', E, C, D], ?_, ?_⟩
    · rw [List.perm_iff_count]
      intro x
      simp only [List.cons_append, List.nil_append, List.count_cons]
      ac_rfl
    · simp [xf, bf.symm, be, ce.symm, cd, ad.symm]

private lemma bag_eq {a b c d : V} :
    ({a, b} : B) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro e
    have ha : a ∈ ({c, d} : B) := e ▸ mem_insert_self a _
    have hb : b ∈ ({c, d} : B) := e ▸ (by simp : b ∈ ({a, b} : B))
    have hc : c ∈ ({a, b} : B) := e.symm ▸ mem_insert_self c _
    have hd : d ∈ ({a, b} : B) := e.symm ▸ (by simp : d ∈ ({c, d} : B))
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _


private lemma matching_block {a b c d e f : V} (six : [a, b, c, d, e, f].Nodup) :
    let u : List B := [{a, b}, {c, d}, {e, f}]
    u.Nodup ∧ Regular u 1 ∧ Insertable u := by
  have all := cover six
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at six
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, bag_eq]
    grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact card_pair (by grind)
  · intro i
    have := all i
    simp only [freq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mem_insert,
      mem_singleton]
    grind
  · apply matching_order (card_pair (by grind))
    all_goals
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton]
      grind

private lemma triangle_block {a b c d e f : V} (six : [a, b, c, d, e, f].Nodup) :
    let u : List B := [{a, b}, {b, c}, {c, a}, {d, e}, {e, f}, {f, d}]
    u.Nodup ∧ Regular u 2 ∧ Insertable u := by
  have all := cover six
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at six
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, bag_eq]
    grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact card_pair (by grind)
  · intro i
    have := all i
    simp only [freq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mem_insert,
      mem_singleton]
    grind
  · apply triangle_order (card_pair (by grind))
    all_goals
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton]
      grind

private lemma block (h : Regular l r) (hr : 0 < r) :
    ∃ (u : List B) (s : ℕ), 0 < s ∧ u.Nodup ∧ u ⊆ l ∧ Regular u s ∧ Insertable u := by
  obtain ⟨a, b, c, d, e, f, six, types⟩ := shape h hr
  rcases types with ⟨ab, cd, ef⟩ | ⟨ab, bc, ca, de, ef, fd⟩
  · obtain ⟨nd, reg, ins⟩ := matching_block six
    refine ⟨_, 1, by decide, nd, ?_, reg, ins⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil] at hx
    grind
  · obtain ⟨nd, reg, ins⟩ := triangle_block six
    refine ⟨_, 2, by decide, nd, ?_, reg, ins⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil] at hx
    grind

-- Find two consecutive bags on opposite sides of the partition and
-- splice the block into the chain, reversing it if necessary.
private lemma splice {u : List B} {A : B}
    (block : ∀ X : B, #X = 2 → ¬ Disjoint X A →
      ∃ p : List B, u.Perm (p ++ [A]) ∧ List.IsChain Disjoint (X :: (p ++ [A])))
    {x y : B} {t : List B} (size : ∀ z ∈ x :: t, #z = 2)
    (mix : ∃ z ∈ t, ¬ (Disjoint x A ↔ Disjoint z A))
    (path : List.IsChain Disjoint (x :: (t ++ [y]))) :
    ∃ w, (u ++ t).Perm w ∧ List.IsChain Disjoint (x :: (w ++ [y])) := by
  have bridge (a b : B) (ha : #a = 2) (a' : ¬ Disjoint a A) (b' : Disjoint b A) :
      ∃ p, u.Perm p ∧ List.IsChain Disjoint (a :: (p ++ [b])) := by
    obtain ⟨p, perm, good⟩ := block a ha a'
    refine ⟨p ++ [A], perm, ?_⟩
    simpa using List.IsChain.append_overlap (l₁ := a :: p) (l₂ := [A]) (l₃ := [b])
      good (by simpa using b'.symm) (by simp)
  induction t generalizing x with
  | nil => simp at mix
  | cons v t ih =>
    obtain ⟨e, tail⟩ := List.isChain_cons_cons.mp path
    by_cases same : Disjoint x A ↔ Disjoint v A
    · obtain ⟨z, hz, diff⟩ := mix
      have zz := (List.mem_cons.mp hz).resolve_left (by rintro rfl; exact diff same)
      obtain ⟨w, perm, h⟩ := ih (fun a m => size a (List.mem_cons_of_mem _ m))
        ⟨z, zz, fun d => diff (same.trans d)⟩ tail
      exact ⟨v :: w, List.perm_middle.trans (perm.cons v), List.isChain_cons_cons.mpr ⟨e, h⟩⟩
    · obtain ⟨p, perm, good⟩ :
          ∃ p, u.Perm p ∧ List.IsChain Disjoint (x :: (p ++ [v])) := by
        by_cases dx : Disjoint x A
        · obtain ⟨p, perm, h⟩ := bridge v x (size v (by simp)) (by tauto) dx
          refine ⟨p.reverse, perm.trans (List.reverse_perm p).symm, ?_⟩
          have rev : List.IsChain Disjoint (v :: (p ++ [x])).reverse :=
            List.isChain_reverse.mpr (h.imp fun _ _ d => d.symm)
          simpa using rev
        · exact bridge x v (size x (by simp)) dx (by tauto)
      refine ⟨p ++ v :: t, perm.append_right _, ?_⟩
      simpa using List.IsChain.append_overlap (l₁ := x :: p) (l₂ := [v]) (l₃ := t ++ [y])
        good tail (by simp)

private lemma reinsert {u l : List B} {r : ℕ} (h : Insertable u) (reg : Regular l r)
    (arr : Ringed l) : Ringed (u ++ l) := by
  obtain ⟨A, ha, block⟩ := h
  right
  rcases arr with rfl | ⟨x, t, perm, path⟩
  · have touch : ¬ Disjoint A A := by simp [show A ≠ ∅ by intro e; simp [e] at ha]
    obtain ⟨p, perm, good⟩ := block A ha touch
    rw [List.append_nil]
    exact ⟨A, p, perm.trans List.perm_append_comm, good⟩
  have len := length_regular reg
  have hr : 0 < r := by
    have := perm.length_eq
    rw [List.length_cons] at this
    omega
  have mix : ∃ z ∈ t, ¬ (Disjoint x A ↔ Disjoint z A) := by
    by_contra! uniform
    have all (z : B) (hz : z ∈ l) : Disjoint x A ↔ Disjoint z A := by
      rcases List.mem_cons.mp (perm.mem_iff.mp hz) with rfl | m
      · rfl
      exact uniform z m
    have count (s : List B) (sub : s ⊆ l) :
        if Disjoint x A then balls s A = 0 else s.length ≤ balls s A := by
      induction s with
      | nil => simp [balls, freq]
      | cons z s ih =>
        have equiv := all z (sub (by simp))
        have c := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
        rw [balls_cons, List.length_cons]
        by_cases d : Disjoint x A
        · rw [ite_eq_left d] at c ⊢
          simp [disjoint_iff_inter_eq_empty.mp (equiv.mp d).symm, c]
        · rw [ite_eq_right d] at c ⊢
          have : 0 < #(A ∩ z) := Nat.pos_of_ne_zero fun e =>
            d (equiv.mpr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e)).symm)
          omega
    have e := count l (by rfl)
    rw [balls_regular reg, ha, len] at e
    split at e <;> omega
  obtain ⟨w, eq, good⟩ := splice block (fun z hz => reg.1 z (perm.mem_iff.mpr hz)) mix path
  exact ⟨x, w, (perm.append_left u).trans (List.perm_middle.trans (eq.cons x)), good⟩

private lemma six_colours (h : Regular l r) : Ringed l := by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact .inl (List.length_eq_zero_iff.mp (by rw [length_regular h]))
    obtain ⟨u, s, hs, nd, sub, reg, ins⟩ := block h hr
    obtain ⟨w, p, q⟩ := List.subperm_iff.mp (nd.subperm sub)
    obtain ⟨t, eq⟩ := q.exists_perm_append
    have perm := p.symm.trans eq
    have count (i : V) : r = s + freq t i := by
      rw [← h.2 i, ← reg.2 i]
      unfold freq
      rw [(perm.map _).sum_eq, List.map_append, List.sum_append]
    have small : r - s < r := by omega
    have rest : Regular t (r - s) := by
      constructor
      · intro x hx
        exact h.1 x (perm.mem_iff.mpr (List.mem_append.mpr (.inr hx)))
      · intro i
        have := count i
        omega
    have ring := reinsert ins rest (ih _ small rest)
    rcases ring with empty | ⟨x, tail, order, chain⟩
    · exact .inl (List.length_eq_zero_iff.mp (by rw [perm.length_eq, empty]; rfl))
    · exact .inr ⟨x, tail, perm.trans order, chain⟩

end Upper

-- A family of pairwise intersecting bags can occupy at most half the circle.
private lemma at_most_half {k : ℕ} {l : List (Bag k)} (p : Bag k → Bool)
    (ring : Ringed l)
    (sep : ∀ x ∈ l, ∀ y ∈ l, Disjoint x y → p x = true → p y ≠ true) :
    2 * l.countP p ≤ l.length := by
  rcases ring with rfl | ⟨x, t, perm, chain⟩
  · simp
  have adj (u) (hu : u ∈ l) (v) (hv : v ∈ l) (e : Disjoint u v) :
      (if p u then 1 else 0) + (if p v then 1 else 0) ≤ 1 := by
    have := sep u hu v hv e
    split <;> split <;> first | decide | exact (this (by assumption) (by assumption)).elim
  have path (u : Bag k) (s : List (Bag k)) (sub : ∀ z ∈ u :: s ++ [x], z ∈ l)
      (h : List.IsChain Disjoint (u :: (s ++ [x]))) :
      (u :: s).countP p + (s ++ [x]).countP p ≤ s.length + 1 := by
    induction s generalizing u with
    | nil =>
      simpa [List.countP_cons] using adj u (sub _ (by simp)) x (sub _ (by simp)) h.rel
    | cons v s ih =>
      have e := adj u (sub _ (by simp)) v (sub _ (by simp)) h.rel
      have m := ih v (fun z hz => sub z (by simp at hz ⊢; tauto)) (List.isChain_cons_cons.mp h).2
      simp only [List.cons_append, List.countP_cons, List.length_cons] at m ⊢
      omega
  rw [perm.countP_eq p, perm.length_eq]
  have m := path x t (fun z hz => perm.mem_iff.mpr (by simp at hz ⊢; tauto)) chain
  simp only [List.countP_append, List.countP_cons, List.countP_nil, List.length_cons] at m ⊢
  omega

private lemma same_class {k : ℕ} {l : List (Bag k)} (p : Bag k → Prop)
    (ring : Ringed l)
    (pass : ∀ x ∈ l, ∀ y ∈ l, Disjoint x y → (p x ↔ p y)) :
    ∀ x ∈ l, ∀ y ∈ l, p x ↔ p y := by
  rcases ring with rfl | ⟨a, t, perm, chain⟩
  · simp
  have path (u : Bag k) (s : List (Bag k)) (sub : ∀ z ∈ u :: s, z ∈ l)
      (h : List.IsChain Disjoint (u :: s)) : ∀ z ∈ u :: s, p u ↔ p z := by
    induction s generalizing u with
    | nil => simp
    | cons v s ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · rfl
      exact (pass u (sub _ (by simp)) v (sub _ (by simp)) h.rel).trans
        (ih v (fun w hw => sub w (List.mem_cons_of_mem _ hw)) (List.isChain_cons_cons.mp h).2 z m)
  have all (z) (hz : z ∈ l) : p a ↔ p z :=
    path a (t ++ [a]) (fun w hw => perm.mem_iff.mpr (by simp at hw ⊢; tauto)) chain
      z (by have := perm.mem_iff.mp hz; simp at this ⊢; tauto)
  exact fun x hx y hy => (all x hx).symm.trans (all y hy)

private lemma too_few {k : ℕ} (small : k < 4) (l : List (Bag k))
    (len : l.length = 2520) (reg : Regular l (5040 / k)) (h : Works k) : False := by
  have m := at_most_half (fun _ => true) (h.2.2 l len reg) (by
    intro u hu v hv dis _ _
    have cap := card_le_univ (u ∪ v)
    rw [card_union_of_disjoint dis, reg.1 u hu, reg.1 v hv, Fintype.card_fin] at cap
    omega)
  simp [len] at m

private lemma four_fails (h : Works 4) : False := by
  let l : List (Bag 4) := List.replicate 630 {0, 1} ++ List.replicate 630 {1, 2} ++
    List.replicate 630 {2, 3} ++ List.replicate 630 {3, 0}
  have reg : Regular l (5040 / 4) := by
    constructor
    · intro u hu
      simp only [l, List.mem_append, List.mem_replicate] at hu
      rcases hu with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> decide
    · intro i
      simp only [freq, l, List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate]
      fin_cases i <;> decide
  have ring := h.2.2 l (by simp only [l, List.length_append, List.length_replicate]) reg
  have all := same_class (fun u => 0 ∈ u ↔ 1 ∈ u) ring (by
    intro u hu v hv e
    have cover : u ∪ v = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_union_of_disjoint e, reg.1 u hu, reg.1 v hv, card_univ, Fintype.card_fin])
    have flip (a : Fin 4) : a ∈ u ↔ a ∉ v := by
      have m : a ∈ u ∨ a ∈ v := mem_union.mp (cover.symm ▸ mem_univ a)
      exact ⟨fun h₁ h₂ => disjoint_left.mp e h₁ h₂, m.resolve_right⟩
    rw [flip 0, flip 1]
    tauto)
  have e := all {0, 1} (by simp only [l, List.mem_append, List.mem_replicate]; decide)
    {1, 2} (by simp only [l, List.mem_append, List.mem_replicate]; decide)
  exact absurd e (by decide)

private lemma five_fails (h : Works 5) : False := by
  let l : List (Bag 5) := List.replicate 1008 {0, 1} ++ List.replicate 504 {2, 3} ++
    List.replicate 504 {3, 4} ++ List.replicate 504 {4, 2}
  have len : l.length = 2520 := by simp only [l, List.length_append, List.length_replicate]
  have reg : Regular l (5040 / 5) := by
    constructor
    · intro u hu
      simp only [l, List.mem_append, List.mem_replicate] at hu
      rcases hu with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> decide
    · intro i
      simp only [freq, l, List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate]
      fin_cases i <;> decide
  have m := at_most_half (fun u => decide (0 ∉ u)) (h.2.2 l len reg) (by
    intro u hu v hv dis a b
    simp only [l, List.mem_append, List.mem_replicate] at hu hv
    rcases hu with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      rcases hv with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      first
      | exact absurd a (by decide)
      | exact absurd b (by decide)
      | exact absurd dis (by decide))
  rw [len] at m
  simp only [l, List.countP_append, List.countP_replicate] at m
  exact absurd m (by decide)

private lemma lower_bound {k : ℕ} (h : Works k) : 6 ≤ k := by
  by_contra! small
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by have := h.1; omega
  rcases this with rfl | rfl | rfl | rfl
  · apply too_few (by decide : 2 < 4) (List.replicate 2520 {0, 1})
      (List.length_replicate ..) _ h
    constructor
    · intro u hu
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu
      decide
    · intro i
      simp only [freq, List.map_replicate, List.sum_replicate]
      fin_cases i <;> decide
  · let l : List (Bag 3) := List.replicate 840 {0, 1} ++ List.replicate 840 {1, 2} ++
      List.replicate 840 {2, 0}
    apply too_few (by decide : 3 < 4) l
      (by simp only [l, List.length_append, List.length_replicate]) _ h
    constructor
    · intro u hu
      simp only [l, List.mem_append, List.mem_replicate] at hu
      rcases hu with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> decide
    · intro i
      simp only [freq, l, List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate]
      fin_cases i <;> decide
  · exact four_fails h
  · exact five_fails h

public theorem solution : IsLeast {k : ℕ | Works k} 6 := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun _ h ↦ lower_bound h⟩
  exact fun _ _ h ↦ six_colours h

end Bariz.Turkey.TST2005.P6
