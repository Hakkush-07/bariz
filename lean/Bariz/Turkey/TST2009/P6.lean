module

public import Mathlib.Data.List.Cycle
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Turkey Team Selection Test 2009, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h269251p1459067)

## Restatement

A class has $n\ge 4$ students. Any $n-1$ of them can sit around a round
table so that each student has a friend on both sides, but all $n$ cannot.
Prove that the minimum possible value of $n$ is $10$.

## Solution

Everyone has at least three friends. Indeed, each student has two friends
in a seating, and on omitting one of them the student still needs two.

Leave out a student $v$ with $d$ friends and seat the others clockwise.
Mark the student immediately after each friend of $v$. None of the marked
students is a friend of $v$, or we could insert $v$ between two friends.
Nor can two marked students be friends. If the clockwise order is
$$x,a,\ldots,y,b,\ldots$$
with $x,y$ friends of $v$ and $a,b$ friends of each other, start at $v$,
go to $y$, follow the circle backwards to $a$, cross to $b$, and continue
clockwise to $x$ and back to $v$.

Thus $v$ and the marked students form a set of $d+1$ mutual strangers.
Now omit any friend of $v$. In this seating each of the $d+1$ students
must be followed by someone outside the set. Hence $2(d+1)\le n-1$.
This gives $n\ge 9$, and equality would mean everyone has exactly three
friends, impossible since $9\cdot 3$ is odd.

For $n=10$ use the Petersen graph. Take two pentagons, label the outer
one $0,1,2,3,4$ in order and the inner one $0',2',4',1',3'$ in order,
and add the five edges $ii'$. By symmetry it suffices to omit $0$. Then
a seating is
$$1,2,3,4,4',2',0',3',1'.$$
Indeed, rotating the labels preserves friendship, as does the map
$i\mapsto (2i)'$, $i'\mapsto 2i$ modulo $5$.

A circle through all ten would use two or four of the edges $ii'$.
With two, the corresponding labels would have to be adjacent on both
pentagons. With four, suppose $00'$ is unused. The circle must then
use $1,0,4$ and $2',0',3'$, so also the edges $23$ and $1'4'$.
This closes a smaller circle $1,0,4,4',1'$ before we have seated everyone.
$\square$
-/

namespace Bariz.Turkey.TST2009.P6

open Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {v x y : Fin n}

/-- Each member of the given set occurs once on a cycle of friendships. -/
public def Seating {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∃ c : Cycle (Fin n), c.Nodup ∧ c.Chain G.Adj ∧ ∀ x, x ∈ c ↔ x ∈ s

public def Possible (n : ℕ) : Prop :=
  4 ≤ n ∧ ∃ G : SimpleGraph (Fin n), (∀ v, Seating G (univ.erase v)) ∧ ¬ Seating G univ

variable {c : Cycle (Fin n)}

/-- Rotate the seating so that the list starts with a specified student. -/
private lemma start (hx : x ∈ c) : ∃ l : List (Fin n), c = ↑(x :: l) := by
  induction c using Cycle.induction_on with
  | nil => exact (Cycle.notMem_nil x hx).elim
  | cons a l _ =>
    obtain ⟨u, w, h⟩ := List.mem_iff_append.mp (Cycle.mem_coe_iff.mp hx)
    rw [h]
    exact ⟨w ++ u, Cycle.coe_eq_coe.mpr List.isRotated_append⟩

private def succ (c : Cycle (Fin n)) (hc : c.Nodup) (x : Fin n) : Fin n :=
  if h : x ∈ c then c.next hc x h else x

private lemma succ_mem (hc : c.Nodup) (hx : x ∈ c) : succ c hc x ∈ c := by
  rw [succ, dite_eq_left hx]
  exact c.next_mem hc x hx

private lemma inj (hc : c.Nodup) (hx : x ∈ c) (hy : y ∈ c)
    (h : succ c hc x = succ c hc y) : x = y := by
  rw [succ, dite_eq_left hx, succ, dite_eq_left hy] at h
  have e := congrArg (fun z ↦ if hz : z ∈ c then c.prev hc z hz else z) h
  simpa only [dite_eq_left (c.next_mem hc x hx), dite_eq_left (c.next_mem hc y hy),
    c.prev_next] using e

private lemma head_succ (a : Fin n) (l : List (Fin n))
    (hc : (↑(x :: a :: l) : Cycle (Fin n)).Nodup) :
    succ (↑(x :: a :: l)) hc x = a := by
  have hx : x ∈ (↑(x :: a :: l) : Cycle (Fin n)) := by simp
  rw [succ, dite_eq_left hx]
  exact List.next_cons_cons_eq l x a (by simp)

private lemma next_friend (hc : c.Nodup) (chain : c.Chain G.Adj) (hx : x ∈ c) :
    G.Adj x (succ c hc x) := by
  obtain ⟨l, rfl⟩ := start hx
  cases l with
  | nil => exact ((Cycle.chain_singleton G.Adj x).mp chain).ne.irrefl.elim
  | cons a l =>
    rw [head_succ]
    exact (List.isChain_cons_cons.mp ((Cycle.chain_coe_cons _ _ _).mp chain)).1

-- Inserting v between x and its successor would seat the whole class.
private lemma no_insert (all : ¬ Seating G univ) (hc : c.Nodup) (chain : c.Chain G.Adj)
    (mem : ∀ z, z ∈ c ↔ z ∈ univ.erase v) (hx : G.Adj v x) :
    ¬ G.Adj v (succ c hc x) := by
  have hx' := (mem x).mpr (mem_erase.mpr ⟨hx.ne.symm, mem_univ _⟩)
  obtain ⟨l, rfl⟩ := start hx'
  cases l with
  | nil => exact ((Cycle.chain_singleton G.Adj x).mp chain).ne.irrefl.elim
  | cons a l =>
    rw [head_succ]
    intro h
    apply all
    refine ⟨↑(x :: v :: a :: l), ?_, ?_, ?_⟩
    · have h₀ : v ∉ x :: a :: l := by simpa using mem v
      simp only [Cycle.nodup_coe_iff, List.nodup_cons, List.mem_cons, not_or] at *
      grind
    · rw [Cycle.chain_coe_cons]
      exact List.isChain_cons_cons.mpr ⟨hx.symm, List.isChain_cons_cons.mpr
        ⟨h, (List.isChain_cons_cons.mp ((Cycle.chain_coe_cons _ _ _).mp chain)).2⟩⟩
    · intro z
      specialize mem z
      simp only [Cycle.mem_coe_iff, List.mem_cons, mem_erase, mem_univ] at mem ⊢
      grind


private lemma swap_path {a b : Fin n} (l r : List (Fin n))
    (hc : (x :: ((a :: l) ++ y :: b :: r)).Nodup)
    (chain : Cycle.Chain G.Adj (x :: ((a :: l) ++ y :: b :: r)))
    (mem : ∀ z, z ∈ x :: ((a :: l) ++ y :: b :: r) ↔ z ∈ univ.erase v)
    (hx : G.Adj v x) (hy : G.Adj v y) (hab : G.Adj a b) :
    Seating G univ := by
  let path := y :: ((a :: l).reverse ++ b :: (r ++ [x]))
  have perm : path.Perm (x :: ((a :: l) ++ y :: b :: r)) := by
    have move := List.perm_middle (a := y) (l₁ := a :: l) (l₂ := b :: (r ++ [x]))
    have rot := List.perm_append_comm (l₁ := [x]) (l₂ := (a :: l) ++ y :: b :: r)
    rw [List.append_assoc, List.cons_append, List.cons_append] at rot
    exact (List.Perm.cons y ((List.reverse_perm _).append_right _)).trans
      (move.symm.trans rot.symm)
  refine ⟨↑(v :: path), ?_, ?_, ?_⟩
  · exact Cycle.nodup_coe_iff.mpr (List.nodup_cons.mpr
      ⟨fun h ↦ notMem_erase _ _ ((mem v).mp (perm.mem_iff.mp h)), perm.nodup_iff.mpr hc⟩)
  · rw [Cycle.chain_coe_cons, List.append_assoc, List.cons_append, List.cons_append] at chain
    have hp := (List.isChain_cons_cons.mp chain).2
    obtain ⟨p, _, q⟩ := List.isChain_cons_append_cons_cons.mp hp
    have rev : List.IsChain G.Adj (y :: (l.reverse ++ [a])) := by
      have hr : List.IsChain G.Adj (a :: (l ++ [y])).reverse :=
        List.isChain_reverse.mpr (p.imp fun _ _ h ↦ h.symm)
      simpa using hr
    rw [Cycle.chain_coe_cons]
    unfold path
    simp only [List.reverse_cons, List.append_assoc, List.cons_append]
    exact List.isChain_cons_cons.mpr ⟨hy, List.isChain_cons_append_cons_cons.mpr
      ⟨rev, hab, List.isChain_cons_append_cons_cons.mpr
        ⟨q, hx.symm, List.IsChain.singleton _⟩⟩⟩
  · intro z
    rw [Cycle.mem_coe_iff, List.mem_cons, perm.mem_iff, mem, mem_erase]
    simp only [ne_eq, mem_univ, and_true, iff_true]
    exact em _

private lemma read_next (hc : c.Nodup) {a : Fin n} {l : List (Fin n)}
    (e : c = ↑(x :: a :: l)) : succ c hc x = a := by
  subst c
  exact head_succ _ _ _

private lemma no_cross (all : ¬ Seating G univ) (hc : c.Nodup) (chain : c.Chain G.Adj)
    (mem : ∀ z, z ∈ c ↔ z ∈ univ.erase v) (hx : G.Adj v x) (hy : G.Adj v y) :
    ¬ G.Adj (succ c hc x) (succ c hc y) := by
  intro h
  have nx := no_insert all hc chain mem hx
  have ny := no_insert all hc chain mem hy
  have hx' := (mem x).mpr (mem_erase.mpr ⟨hx.ne.symm, mem_univ _⟩)
  have hy' := (mem y).mpr (mem_erase.mpr ⟨hy.ne.symm, mem_univ _⟩)
  have ne : y ≠ x := by rintro rfl; exact h.ne rfl
  obtain ⟨l, rfl⟩ := start hx'
  cases l with
  | nil => exact ((Cycle.chain_singleton G.Adj x).mp chain).ne.irrefl.elim
  | cons a l =>
    rw [head_succ] at nx h
    have ya : y ≠ a := fun e ↦ nx (e ▸ hy)
    have yl : y ∈ l := by simpa [ne, ya] using hy'
    obtain ⟨u, w, rfl⟩ := List.mem_iff_append.mp yl
    have rot : (↑(x :: a :: (u ++ y :: w)) : Cycle (Fin n)) =
        ↑(y :: (w ++ x :: a :: u)) := by
      exact Cycle.coe_eq_coe.mpr (List.isRotated_append (l := x :: a :: u) (l' := y :: w))
    cases w with
    | nil =>
      have eq := read_next (x := y) (a := x) (l := a :: u) hc rot
      exact ny (eq.symm ▸ hx)
    | cons b r =>
      have eq := read_next (x := y) (a := b) (l := r ++ x :: a :: u) hc rot
      rw [eq] at h
      exact all (swap_path u r hc chain mem hx hy h)


private lemma two (hn : 4 ≤ n) (seat : Seating G (univ.erase y)) (h : v ≠ y) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ≠ y ∧ b ≠ y := by
  obtain ⟨c, hc, chain, mem⟩ := seat
  obtain ⟨l, rfl⟩ := start ((mem v).mpr (mem_erase.mpr ⟨h, mem_univ _⟩))
  have size : 3 ≤ (v :: l).length := by
    have eq : (v :: l).toFinset = univ.erase y := by
      ext z
      exact List.mem_toFinset.trans (mem z)
    rw [← List.toFinset_card_of_nodup (Cycle.nodup_coe_iff.mp hc), eq,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  cases l with
  | nil => simp at size
  | cons a w =>
    induction w using List.reverseRecOn with
    | nil => simp at size
    | append_singleton l b _ =>
      rw [Cycle.chain_coe_cons] at chain
      have h₁ := (List.isChain_cons_cons.mp chain).1
      have tail := (List.isChain_cons_cons.mp chain).2
      change List.IsChain G.Adj (a :: ((l ++ [b]) ++ [v])) at tail
      rw [List.append_assoc, List.singleton_append] at tail
      have h₂ := (List.isChain_cons_append_cons_cons.mp tail).2.1
      have ab := (List.nodup_cons.mp (List.nodup_cons.mp (Cycle.nodup_coe_iff.mp hc)).2).1
      exact ⟨a, b, h₁, h₂.symm, fun e ↦ ab (by simp [e]),
        (mem_erase.mp ((mem a).mp (by simp))).1, (mem_erase.mp ((mem b).mp (by simp))).1⟩

private lemma lower_degree [DecidableRel G.Adj] (hn : 4 ≤ n)
    (seats : ∀ w, Seating G (univ.erase w)) (v : Fin n) : 3 ≤ G.degree v := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨y, hy⟩ := exists_ne v
  obtain ⟨x, _, hx, _⟩ := two hn (seats y) hy.symm
  obtain ⟨a, b, ha, hb, ab, ax, bx⟩ := two hn (seats x) hx.ne
  have sub : {x, a, b} ⊆ G.neighborFinset v := by
    simp [insert_subset_iff, hx, ha, hb]
  have eq : #({x, a, b} : Finset (Fin n)) = 3 := by
    rw [card_insert_of_notMem (by simp [ax.symm, bx.symm]), card_pair ab]
  rw [← G.card_neighborFinset_eq_degree, ← eq]
  exact card_le_card sub

private lemma strangers (seat : Seating G s) (t : Finset (Fin n)) (sub : t ⊆ s)
    (indep : ∀ a ∈ t, ∀ b ∈ t, ¬ G.Adj a b) : 2 * #t ≤ #s := by
  obtain ⟨c, hc, chain, mem⟩ := seat
  have ht : ∀ x ∈ t, x ∈ c := fun x h ↦ (mem x).mpr (sub h)
  have ht' : t.image (succ c hc) ⊆ s := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact (mem _).mp (succ_mem hc (ht _ hx))
  have dis : Disjoint t (t.image (succ c hc)) := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact indep x hx _ hz (next_friend hc chain (ht _ hx))
  have bound := card_le_card (union_subset sub ht')
  have inj' : Set.InjOn (succ c hc) ↑t := fun _ hx _ hy ↦ inj hc (ht _ hx) (ht _ hy)
  rw [card_union_of_disjoint dis, card_image_of_injOn inj'] at bound
  omega


private lemma upper_degree [DecidableRel G.Adj] (hn : 4 ≤ n)
    (seats : ∀ w, Seating G (univ.erase w)) (all : ¬ Seating G univ) (v : Fin n) :
    2 * (G.degree v + 1) ≤ n - 1 := by
  obtain ⟨c, hc, chain, mem⟩ := seats v
  have on : ∀ x ∈ G.neighborFinset v, x ∈ c := fun x hx ↦
    (mem x).mpr (mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hx).ne.symm, mem_univ _⟩)
  let marks := (G.neighborFinset v).image (succ c hc)
  have size : #marks = G.degree v := by
    have i : Set.InjOn (succ c hc) ↑(G.neighborFinset v) :=
      fun _ hx _ hy ↦ inj hc (on _ hx) (on _ hy)
    exact (card_image_of_injOn i).trans (G.card_neighborFinset_eq_degree v)
  have vm : v ∉ marks := by
    intro h
    obtain ⟨x, hx, e⟩ := mem_image.mp h
    have hne := (mem_erase.mp ((mem _).mp (succ_mem hc (on _ hx)))).1
    exact hne e
  have no : ∀ a ∈ marks, ¬ G.Adj v a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact no_insert all hc chain mem ((G.mem_neighborFinset _ _).mp hx)
  have indep : ∀ a ∈ insert v marks, ∀ b ∈ insert v marks, ¬ G.Adj a b := by
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact fun h ↦ h.ne rfl
    · exact no _ hb
    · exact fun h ↦ no _ ha h.symm
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      exact no_cross all hc chain mem ((G.mem_neighborFinset _ _).mp hx)
        ((G.mem_neighborFinset _ _).mp hy)
  have nonempty : 0 < #(G.neighborFinset v) := by
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by decide) (lower_degree hn seats v)
  obtain ⟨y, hy⟩ := card_pos.mp nonempty
  have adj := (G.mem_neighborFinset _ _).mp hy
  have sub : insert v marks ⊆ univ.erase y := by
    intro a ha
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact indep _ (mem_insert_self _ _) _ ha adj
  have h := strangers (seats y) _ sub indep
  rwa [card_insert_of_notMem vm, size, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin] at h

private lemma minimal (h : Possible n) : 10 ≤ n := by
  classical
  obtain ⟨hn, G, seats, all⟩ := h
  by_contra! hsmall
  have d (v : Fin n) : G.degree v = 3 := by
    have := lower_degree hn seats v
    have := upper_degree hn seats all v
    omega
  have upper := upper_degree hn seats all ⟨0, by omega⟩
  rw [d] at upper
  have even := G.sum_degrees_eq_twice_card_edges
  simp only [d, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at even
  omega


-- Petersen graph, writing i + 5 for the vertex i'.
private def friends (x : Fin 10) : List (Fin 10) :=
  match x.val with
  | 0 => [1, 4, 5]
  | 1 => [2, 0, 6]
  | 2 => [3, 1, 7]
  | 3 => [4, 2, 8]
  | 4 => [0, 3, 9]
  | 5 => [7, 8, 0]
  | 6 => [8, 9, 1]
  | 7 => [9, 5, 2]
  | 8 => [5, 6, 3]
  | _ => [6, 7, 4]

private def petersen : SimpleGraph (Fin 10) where
  Adj x y := y ∈ friends x
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private def order (v : Fin 10) : Fin 10 × List (Fin 10) :=
  match v.val with
  | 0 => (1, [2, 3, 4, 9, 7, 5, 8, 6])
  | 1 => (0, [4, 3, 2, 7, 9, 6, 8, 5])
  | 2 => (0, [1, 6, 8, 3, 4, 9, 7, 5])
  | 3 => (0, [1, 2, 7, 5, 8, 6, 9, 4])
  | 4 => (0, [1, 2, 3, 8, 6, 9, 7, 5])
  | 5 => (0, [1, 2, 7, 9, 6, 8, 3, 4])
  | 6 => (0, [1, 2, 3, 8, 5, 7, 9, 4])
  | 7 => (0, [1, 2, 3, 4, 9, 6, 8, 5])
  | 8 => (0, [1, 6, 9, 4, 3, 2, 7, 5])
  | _ => (0, [1, 6, 8, 5, 7, 2, 3, 4])

private lemma nine (v : Fin 10) : Seating petersen (univ.erase v) := by
  have check : ∀ w : Fin 10,
      ((order w).1 :: (order w).2).Nodup ∧
      List.IsChain (fun x y ↦ y ∈ friends x) ((order w).1 :: ((order w).2 ++ [(order w).1])) ∧
      ∀ x, x ∈ (order w).1 :: (order w).2 ↔ x ≠ w := by decide +kernel
  obtain ⟨hc, path, mem⟩ := check v
  refine ⟨↑((order v).1 :: (order v).2), hc, path, fun x ↦ ?_⟩
  rw [Cycle.mem_coe_iff, mem, mem_erase, and_iff_left (mem_univ _)]

-- Search only along edges, avoiding vertices already visited.
private def closes : ℕ → Fin 10 → List (Fin 10) → Bool
  | 0, x, _ => decide (0 ∈ friends x)
  | k + 1, x, seen => (friends x).any fun y ↦
      if y ∈ seen then false else closes k y (y :: seen)

private lemma finds (l : List (Fin 10)) (x : Fin 10) (seen : List (Fin 10))
    (hc : l.Nodup) (fresh : ∀ y ∈ l, y ∉ seen)
    (path : List.IsChain petersen.Adj (x :: (l ++ [0]))) :
    closes l.length x seen = true := by
  induction l generalizing x seen with
  | nil =>
    exact decide_eq_true (show 0 ∈ friends x from (List.isChain_pair.mp path))
  | cons y l ih =>
    obtain ⟨h, path⟩ := List.isChain_cons_cons.mp path
    obtain ⟨hy, hc⟩ := List.nodup_cons.mp hc
    rw [List.length_cons, closes, List.any_eq_true]
    refine ⟨y, h, ?_⟩
    rw [ite_eq_right (fresh y (by simp))]
    refine ih y _ hc ?_ path
    intro z hz e
    rcases List.mem_cons.mp e with rfl | e
    · exact hy hz
    · exact fresh z (List.mem_cons_of_mem y hz) e

private lemma no_ten : ¬ Seating petersen univ := by
  rintro ⟨c, hc, chain, mem⟩
  obtain ⟨l, rfl⟩ := start ((mem 0).mpr (mem_univ _))
  have nd := Cycle.nodup_coe_iff.mp hc
  have len : l.length = 9 := by
    have eq : (0 :: l).toFinset = univ := by
      ext z
      exact List.mem_toFinset.trans (mem z)
    have h := List.toFinset_card_of_nodup nd
    rw [eq, card_univ, Fintype.card_fin, List.length_cons] at h
    omega
  obtain ⟨z, hl⟩ := List.nodup_cons.mp nd
  have h := finds l 0 [0] hl (by
    intro y hy e
    have ey := List.mem_singleton.mp e
    exact z (ey ▸ hy)) chain
  rw [len, show closes 9 0 [0] = false from by decide +kernel] at h
  contradiction

public theorem solution : IsLeast {n : ℕ | Possible n} 10 :=
  ⟨⟨by decide, petersen, nine, no_ten⟩, fun _ h ↦ minimal h⟩

end Bariz.Turkey.TST2009.P6
