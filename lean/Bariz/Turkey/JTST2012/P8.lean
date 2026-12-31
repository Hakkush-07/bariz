module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Bounds.Defs
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Turkey JBMO Team Selection Test 2012, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481775p2698643)

## Restatement

A connected simple graph $G$ has two nonadjacent vertices such that adding
the edge between them makes it possible to get from any vertex to any other
in at most $17$ steps. What is the largest possible diameter of $G$ before
the edge is added?

## Solution

**Answer.** $34$.

Suppose adding the edge $ab$ reduces the diameter to at most $k$. Choose
a middle vertex $c$ of a shortest path from $a$ to $b$ in $G$. Label each
vertex by its distance from $c$ in $G$.

Along every old edge the labels differ by at most one. The same is true of
$ab$ by the choice of $c$. Since we can now get from $c$ to any vertex in
at most $k$ steps, every label is at most $k$. Thus in the original graph
we can go between any two vertices via $c$ in at most $2k$ steps.

For equality take a path of $2k$ edges and join its endpoints. On the
resulting cycle of $2k+1$ edges, the shorter of the two routes between any
two vertices has length at most $k$. Taking $k=17$ gives the answer. $\square$
-/

namespace Bariz.Turkey.JTST2012.P8

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {u v : V}

private lemma split_walk (conn : G.Connected) (p : G.Walk u v) (i : ℕ)
    (hi : i ≤ p.length) : ∃ c, G.dist u c ≤ i ∧ G.dist c v ≤ p.length - i := by
  induction p generalizing i with
  | @nil x => exact ⟨x, by simp, by simp⟩
  | @cons x y z e p ih =>
    rw [Walk.length_cons] at hi ⊢
    cases i with
    | zero => exact ⟨x, by simp, by simpa using dist_le (p.cons e)⟩
    | succ i =>
      obtain ⟨c, a, b⟩ := ih i (by omega)
      refine ⟨c, ?_, by omega⟩
      have t := conn.dist_triangle (u := x) (v := y) (w := c)
      rw [dist_eq_one_iff_adj.mpr e] at t
      omega

/-- An integer label increasing by at most one per step is bounded by distance. -/
private lemma labels (conn : G.Connected) (f : V → ℕ)
    (step : ∀ x y, G.Adj x y → f x ≤ f y + 1) (x y : V) :
    f x ≤ f y + G.dist x y := by
  obtain ⟨p, len⟩ := conn.exists_walk_length_eq_dist x y
  rw [← len]
  clear len
  induction p with
  | nil => simp
  | cons e p ih =>
    have := step _ _ e
    rw [Walk.length_cons]
    omega

public theorem bound {a b : V} {k : ℕ} (conn : G.Connected)
    (short : ∀ x y, (G ⊔ edge a b).dist x y ≤ k) (x y : V) : G.dist x y ≤ 2 * k := by
  obtain ⟨p, len⟩ := conn.exists_walk_length_eq_dist a b
  obtain ⟨c, ca, cb⟩ := split_walk conn p (p.length / 2) (by omega)
  have tri := conn.dist_triangle (u := a) (v := c) (w := b)
  rw [dist_comm (u := c) (v := b)] at cb tri
  have step (s t) (h : (G ⊔ edge a b).Adj s t) : G.dist s c ≤ G.dist t c + 1 := by
    rcases (sup_adj _ _ _ _).mp h with old | new
    · have ht := conn.dist_triangle (u := s) (v := t) (w := c)
      rw [dist_eq_one_iff_adj.mpr old] at ht
      omega
    · rcases ((edge_adj _ _ _ _).mp new).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have near (z) : G.dist z c ≤ k := by
    have h := labels (conn.mono le_sup_left) (fun i => G.dist i c) step z c
    rw [dist_self, zero_add] at h
    exact h.trans (short _ _)
  have ht := conn.dist_triangle (u := x) (v := c) (w := y)
  rw [dist_comm (u := c) (v := y)] at ht
  have := near x
  have := near y
  omega

/-- Walking along the path is still an option when extra edges are available. -/
private lemma along {n : ℕ} {H : SimpleGraph (Fin (n + 1))} (sub : pathGraph (n + 1) ≤ H)
    (x y : Fin (n + 1)) (h : x.val ≤ y.val) : H.dist x y ≤ y.val - x.val := by
  have conn := (connected_pathGraph_add_one n).mono sub
  obtain ⟨i, hi⟩ := x
  obtain ⟨j, hj⟩ := y
  change i ≤ j at h
  change H.dist ⟨i, hi⟩ ⟨j, hj⟩ ≤ j - i
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    let t : Fin (n + 1) := ⟨j, by omega⟩
    have ht : H.Adj t ⟨j + 1, hj⟩ := sub (pathGraph_adj.mpr (.inl rfl))
    have tr := conn.dist_triangle (u := ⟨i, hi⟩) (v := t) (w := ⟨j + 1, hj⟩)
    rw [dist_eq_one_iff_adj.mpr ht] at tr
    have h₁ : H.dist ⟨i, hi⟩ t ≤ j - i := ih t.isLt
    omega

private lemma cycle_dist {n k : ℕ} (hn : n = 2 * k) (hk : 0 < k) :
    ∀ x y, (pathGraph (n + 1) ⊔ edge 0 (Fin.last n)).dist x y ≤ k := by
  let H := pathGraph (n + 1) ⊔ edge 0 (Fin.last n)
  have sub : pathGraph (n + 1) ≤ H := le_sup_left
  have conn := (connected_pathGraph_add_one n).mono sub
  have close : H.Adj 0 (Fin.last n) := (sup_adj _ _ _ _).mpr (.inr
    ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, by simp [Fin.ext_iff]; omega⟩))
  have ordered (x y : Fin (n + 1)) (h : x.val ≤ y.val) : H.dist x y ≤ k := by
    have direct := along sub x y h
    have lo := along sub 0 x (Nat.zero_le _)
    have hi := along sub y (Fin.last n) (Nat.le_of_lt_succ y.isLt)
    rw [dist_comm, Fin.val_zero] at lo
    rw [dist_comm, Fin.val_last] at hi
    have a := conn.dist_triangle (u := x) (v := 0) (w := Fin.last n)
    have b := conn.dist_triangle (u := x) (v := Fin.last n) (w := y)
    rw [dist_eq_one_iff_adj.mpr close] at a
    omega
  intro x y
  rcases le_total x.val y.val with h | h
  · exact ordered x y h
  · rw [dist_comm]
    exact ordered y x h

@[expose] public def Distances (k : ℕ) : Set ℕ :=
  {d | ∃ (V : Type) (G : SimpleGraph V) (a b : V), G.Connected ∧ a ≠ b ∧ ¬G.Adj a b ∧
    (∀ s t, (G ⊔ edge a b).dist s t ≤ k) ∧ ∃ x y, G.dist x y = d}

public theorem maximum (k : ℕ) (hk : 0 < k) : IsGreatest (Distances k) (2 * k) := by
  constructor
  · let n := 2 * k
    have conn := connected_pathGraph_add_one n
    refine ⟨_, _, 0, Fin.last n, conn, ?_, ?_, cycle_dist rfl hk, 0, Fin.last n, ?_⟩
    · simp [Fin.ext_iff, n]
      omega
    · rw [pathGraph_adj, Fin.val_zero, Fin.val_last]
      unfold n
      omega
    · have lo := labels conn Fin.val (fun _ _ h => by
        rcases pathGraph_adj.mp h with h | h <;> omega) (Fin.last n) 0
      rw [dist_comm, Fin.val_last, Fin.val_zero, zero_add] at lo
      have hi := along (le_refl (pathGraph (n + 1))) 0 (Fin.last n) (Nat.zero_le _)
      rw [Fin.val_last, Fin.val_zero, Nat.sub_zero] at hi
      exact le_antisymm hi lo
  · rintro _ ⟨V, G, a, b, conn, _, _, short, x, y, rfl⟩
    exact bound conn short x y

public theorem solution : IsGreatest (Distances 17) 34 := maximum 17 (by decide)

end Bariz.Turkey.JTST2012.P8
