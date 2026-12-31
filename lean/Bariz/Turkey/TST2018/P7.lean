module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases

/-!
# Turkey Team Selection Test 2018, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615876p10101558)

## Restatement

A lattice point $(a,b)$ is called basic if $\gcd(a,b)=1$. Make a graph
whose vertices are the basic points, joining each $(a,b)$ to the distinct
points of the form
$$
(a\pm 2b,b)\qquad\text{or}\qquad(a,b\pm 2a).
$$
We erase some edges so that the remaining graph is a forest. What is the
least possible number of edges erased? What is the least possible number
of trees in the resulting forest?

## Solution

**Answer.** One edge and five trees.

The points $(1,1),(-1,1),(-1,-1),(1,-1)$ form a cycle. Erase the edge
joining the first and last of these points.

Give $(a,b)$ height $|a|+|b|$. If $|a|>|b|>0$, exactly one of $a+2b$
and $a-2b$ has absolute value less than $|a|$, and changing $b$ by
$\pm2a$ increases the height. The same holds with the coordinates
interchanged. These operations preserve the gcd. On the axes every edge
increases the height. Finally, $|a|=|b|$ is possible only at the four
corners above. Break ties there by ordering them as listed. Now every
vertex has at most one lower neighbor, so the highest vertex of a cycle
would give a contradiction.

Descending brings any point to one of the four corners or one of the
four axis points $(\pm1,0),(0,\pm1)$. The corners are still joined, so
there are at most five trees.

To see that there must be at least five, even before any edges are erased,
observe that both coordinate parities are invariant. If one coordinate is
even, the odd coordinate is invariant modulo $4$ as well. Thus the four
axis points are in different components and none can reach a corner.
$\square$

## Formalization

A strict subgraph on the same vertex set records that at least one edge is
erased. We exhibit five distinct connected components in every such forest
and a bijection with five elements after deleting a single edge.
-/

namespace Bariz.Turkey.TST2018.P7

open SimpleGraph

@[ext] public structure Point where
  x : ℤ
  y : ℤ
  basic : Int.gcd x y = 1
  deriving DecidableEq

public def lattice : SimpleGraph Point where
  Adj u v := u ≠ v ∧ ((v.x = u.x ∧ (v.y = u.y + 2 * u.x ∨ v.y = u.y - 2 * u.x)) ∨
    (v.y = u.y ∧ (v.x = u.x + 2 * u.y ∨ v.x = u.x - 2 * u.y)))
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by have := h.2; omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel lattice.Adj := fun u v => by
  unfold lattice
  dsimp
  infer_instance

private def corner : Fin 4 → Point
  | 0 => ⟨1, 1, by decide⟩
  | 1 => ⟨-1, 1, by decide⟩
  | 2 => ⟨-1, -1, by decide⟩
  | 3 => ⟨1, -1, by decide⟩

private def cut := s(corner 0, corner 3)
private def tree := lattice.deleteEdges {cut}

private lemma cycle : ¬ lattice.IsAcyclic := by
  let path : lattice.Walk (corner 0) (corner 3) :=
    .cons (v := corner 1) (by decide) (.cons (v := corner 2) (by decide)
      (.cons (by decide) .nil))
  intro ac
  have hp : path.IsPath := (Walk.isPath_def path).mpr (by decide)
  have bad := ac.eq_snd_of_adj_start hp (w := corner 3) (by decide) path.end_mem_support
  exact (show corner 3 ≠ corner 1 by decide) bad

private def height (p : Point) := p.x.natAbs + p.y.natAbs

private def rank (p : Point) :=
  4 * height p + if p = corner 3 then 3 else if p = corner 2 then 2 else
    if p = corner 1 then 1 else 0

private lemma corners (p : Point) (h : p.x.natAbs = p.y.natAbs) :
    ∃ i, p = corner i := by
  have g := p.basic
  rw [Int.gcd_def, h, Nat.gcd_self] at g
  rcases (show p.x = 1 ∨ p.x = -1 by omega) with hx | hx <;>
    rcases (show p.y = 1 ∨ p.y = -1 by omega) with hy | hy
  · exact ⟨0, Point.ext hx hy⟩
  · exact ⟨3, Point.ext hx hy⟩
  · exact ⟨1, Point.ext hx hy⟩
  · exact ⟨2, Point.ext hx hy⟩

private lemma size {p q : Point} (h : rank q ≤ rank p) : height q ≤ height p := by
  unfold rank at h
  split_ifs at h <;> omega

private lemma onlyDown (p q r : Point) (hq : tree.Adj p q) (hr : tree.Adj p r)
    (leq : rank q ≤ rank p) (ler : rank r ≤ rank p) : q = r := by
  have h₁ := size leq
  have h₂ := size ler
  unfold height at h₁ h₂
  rw [tree, deleteEdges_adj, Set.mem_singleton_iff] at hq hr
  have hq' := hq.1.2
  have hr' := hr.1.2
  by_cases h : p.x.natAbs = p.y.natAbs
  · obtain ⟨i, ei⟩ := corners p h
    obtain ⟨j, ej⟩ := corners q (by omega)
    obtain ⟨k, ek⟩ := corners r (by omega)
    subst p q r
    have check : ∀ a b c : Fin 4,
        (lattice.Adj (corner a) (corner b) ∧ s(corner a, corner b) ≠ cut) →
        (lattice.Adj (corner a) (corner c) ∧ s(corner a, corner c) ≠ cut) →
        rank (corner b) ≤ rank (corner a) → rank (corner c) ≤ rank (corner a) →
        corner b = corner c := by decide
    exact check i j k hq hr leq ler
  · have nq : p.x ≠ q.x ∨ p.y ≠ q.y := by
      by_contra! e
      exact hq.1.1 (Point.ext e.1 e.2)
    have nr : p.x ≠ r.x ∨ p.y ≠ r.y := by
      by_contra! e
      exact hr.1.1 (Point.ext e.1 e.2)
    apply Point.ext <;> omega

private lemma forest : tree.IsAcyclic := by
  intro v w cyc
  obtain ⟨p, hp, hmax⟩ := w.support.toFinset.exists_max_image rank
    ⟨v, List.mem_toFinset.mpr w.start_mem_support⟩
  have mem := List.mem_toFinset.mp hp
  let c := w.rotate p mem
  have hc : c.IsCycle := cyc.rotate mem
  have high (i : ℕ) : rank (c.getVert i) ≤ rank p :=
    hmax _ (List.mem_toFinset.mpr ((w.mem_support_rotate_iff p mem).mp (c.getVert_mem_support i)))
  exact hc.snd_ne_penultimate (onlyDown p _ _ (c.adj_snd hc.not_nil)
    (c.adj_penultimate hc.not_nil).symm (high 1) (high (c.length - 1)))

private def label (p : Point) : ℤ :=
  if p.x % 2 = 0 then p.y % 4 else if p.y % 2 = 0 then 4 + p.x % 4 else 0

private lemma invariant {u v : Point} (h : lattice.Reachable u v) : label u = label v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons a _ ih =>
    apply Eq.trans _ ih
    have := a.2
    unfold label
    split_ifs <;> omega

private def root : Fin 5 → Point
  | 0 => corner 0
  | 1 => ⟨1, 0, by decide⟩
  | 2 => ⟨-1, 0, by decide⟩
  | 3 => ⟨0, 1, by decide⟩
  | 4 => ⟨0, -1, by decide⟩

private lemma separate {G : SimpleGraph Point} (h : G ≤ lattice) :
    Function.Injective (fun i => G.connectedComponentMk (root i)) := by
  intro i j e
  have different : ∀ a b, label (root a) = label (root b) → a = b := by decide
  exact different i j (invariant ((ConnectedComponent.eq.mp e).mono h))

private lemma towards (x y : ℤ) (hy : y ≠ 0) (lt : y.natAbs < x.natAbs) :
    (x + 2 * y).natAbs < x.natAbs ∨ (x - 2 * y).natAbs < x.natAbs := by omega

private lemma smaller (p : Point) (hx : p.x ≠ 0) (hy : p.y ≠ 0)
    (ne : p.x.natAbs ≠ p.y.natAbs) : ∃ q, tree.Adj p q ∧ height q < height p := by
  have keep (q : Point) (h : lattice.Adj p q) : tree.Adj p q := by
    apply deleteEdges_adj.mpr
    refine ⟨h, ?_⟩
    rw [Set.mem_singleton_iff, cut, Sym2.eq_iff]
    rintro (⟨e, _⟩ | ⟨e, _⟩) <;> subst p <;> exact ne rfl
  have move (q : Point) (h : height q < height p) (edge :
      (q.x = p.x ∧ (q.y = p.y + 2 * p.x ∨ q.y = p.y - 2 * p.x)) ∨
      (q.y = p.y ∧ (q.x = p.x + 2 * p.y ∨ q.x = p.x - 2 * p.y))) :
      ∃ q, tree.Adj p q ∧ height q < height p :=
    ⟨q, keep q ⟨fun eq => h.ne (congrArg height eq.symm), edge⟩, h⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · rcases towards p.y p.x hx lt with e | e
    · exact move ⟨p.x, p.y + 2 * p.x, by rw [Int.gcd_add_mul_right_right, p.basic]⟩
        (Nat.add_lt_add_left e _) (.inl ⟨rfl, .inl rfl⟩)
    · exact move ⟨p.x, p.y - 2 * p.x, by rw [Int.gcd_sub_mul_right_right, p.basic]⟩
        (Nat.add_lt_add_left e _) (.inl ⟨rfl, .inr rfl⟩)
  · rcases towards p.x p.y hy lt with e | e
    · exact move ⟨p.x + 2 * p.y, p.y, by rw [Int.gcd_add_mul_right_left, p.basic]⟩
        (Nat.add_lt_add_right e _) (.inr ⟨rfl, .inl rfl⟩)
    · exact move ⟨p.x - 2 * p.y, p.y, by rw [Int.gcd_sub_mul_right_left, p.basic]⟩
        (Nat.add_lt_add_right e _) (.inr ⟨rfl, .inr rfl⟩)

private lemma covers (p : Point) : ∃ i, tree.Reachable p (root i) := by
  induction p using (measure height).wf.induction with
  | h p ih =>
    have g := p.basic
    by_cases hx : p.x = 0
    · rw [hx, Int.gcd_zero_left] at g
      rcases (show p.y = 1 ∨ p.y = -1 by omega) with hy | hy
      · exact ⟨3, (show p = root 3 from Point.ext hx hy) ▸ Reachable.refl _⟩
      · exact ⟨4, (show p = root 4 from Point.ext hx hy) ▸ Reachable.refl _⟩
    by_cases hy : p.y = 0
    · rw [hy, Int.gcd_zero_right] at g
      rcases (show p.x = 1 ∨ p.x = -1 by omega) with h | h
      · exact ⟨1, (show p = root 1 from Point.ext h hy) ▸ Reachable.refl _⟩
      · exact ⟨2, (show p = root 2 from Point.ext h hy) ▸ Reachable.refl _⟩
    by_cases e : p.x.natAbs = p.y.natAbs
    · obtain ⟨i, rfl⟩ := corners p e
      have step (j : Fin 4) (k : Fin 4) (h : j.val = k.val + 1) :
          tree.Reachable (corner j) (corner k) := by
        have all : ∀ a b : Fin 4, a.val = b.val + 1 →
            lattice.Adj (corner a) (corner b) ∧ s(corner a, corner b) ≠ cut := by decide
        exact (deleteEdges_adj.mpr (all j k h)).reachable
      refine ⟨0, ?_⟩
      have a := step 1 0 rfl
      have b := (step 2 1 rfl).trans a
      have c := (step 3 2 rfl).trans b
      fin_cases i
      · exact Reachable.refl _
      · exact a
      · exact b
      · exact c
    obtain ⟨q, edge, less⟩ := smaller p hx hy e
    obtain ⟨i, path⟩ := ih q less
    exact ⟨i, edge.reachable.trans path⟩

public theorem solution :
    (∀ G : SimpleGraph Point, G ≤ lattice → G.IsAcyclic →
      G < lattice ∧ Nonempty (Fin 5 ↪ G.ConnectedComponent)) ∧
    ∃ e ∈ lattice.edgeSet, (lattice.deleteEdges {e}).IsAcyclic ∧
      Nonempty (Fin 5 ≃ (lattice.deleteEdges {e}).ConnectedComponent) := by
  constructor
  · intro G h ac
    exact ⟨lt_of_le_of_ne h (fun e => cycle (e ▸ ac)), ⟨⟨_, separate h⟩⟩⟩
  · have sub : tree ≤ lattice := deleteEdges_le _
    refine ⟨cut, show lattice.Adj (corner 0) (corner 3) by decide, forest,
      ⟨Equiv.ofBijective _ ⟨separate sub, ?_⟩⟩⟩
    intro component
    induction component using ConnectedComponent.ind with
    | h p =>
      obtain ⟨i, path⟩ := covers p
      exact ⟨i, ConnectedComponent.eq.mpr path.symm⟩

end Bariz.Turkey.TST2018.P7
