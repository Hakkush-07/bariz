module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-!
# Turkey Olympic Revenge 2024, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3373539p31408061)

## Restatement

In a simple graph, choose two adjacent vertices $u,v$ that have a common
neighbor. Delete the edge $uv$ and add a vertex $w$ whose neighbors are
precisely the common neighbors of $u$ and $v$. Starting with the complete
graph $K_n$, where $n\ge3$, how many times at most can we perform this
operation?

Proposed by Deniz Can Karaçelebi

## Solution

**Answer.** $2^{n-1}-n$.

Count all cliques, including the empty set and the singletons. The
number of cliques never changes. Indeed, each clique containing $u,v$
is lost, but replacing these two vertices by $w$ gives a new clique.
Conversely, every clique containing $w$ arises in just this way. All
other cliques are unchanged. Hence we always have $2^n$ cliques.

The graph stays connected. The deleted edge can be replaced by a path
through a common neighbor, to which $w$ is also joined. A connected
graph on $m$ vertices has at least $m-1$ edges. Counting just these
edges, the singletons and the empty set gives $2^n\ge2m$. Thus we can
add at most $2^{n-1}-n$ vertices.

Now fix one vertex $c$ and always choose an edge not incident to $c$.
This is possible as long as such an edge exists, since $c$ remains
adjacent to every other vertex, including each new one. At the end
the graph is a star with center $c$, so its only cliques are the ones
we counted above. Hence $2^n=2m$, giving equality. $\square$
-/

namespace Bariz.Turkey.Revenge2024.P3

open Finset

/-- Only adjacencies between vertices in V are used. Labels are natural
numbers so that fresh labels are always available. -/
public structure Graph where
  V : Finset ℕ
  adj : ℕ → ℕ → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

@[expose] public def complete (n : ℕ) : Graph where
  V := range n
  adj := (· ≠ ·)
  symm := Ne.symm
  loopless _ := not_ne_iff.mpr rfl

/-- Keep all old edges except ab. The only edges at w go to old common neighbors. -/
@[expose] public def move (G : Graph) (a b w : ℕ) : Graph where
  V := insert w G.V
  adj x y := (x = w ∧ y ≠ w ∧ G.adj a y ∧ G.adj b y) ∨
    (y = w ∧ x ≠ w ∧ G.adj a x ∧ G.adj b x) ∨
    (x ≠ w ∧ y ≠ w ∧ G.adj x y ∧ (x ≠ a ∨ y ≠ b) ∧ (x ≠ b ∨ y ≠ a))
  symm := by
    rintro x y (h | h | ⟨xw, yw, h, h₁, h₂⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨yw, xw, G.symm h, h₂.symm, h₁.symm⟩)
  loopless := by
    intro x
    simp [G.loopless]
    grind

public structure Legal (G : Graph) (a b c w : ℕ) : Prop where
  ha : a ∈ G.V
  hb : b ∈ G.V
  hc : c ∈ G.V
  fresh : w ∉ G.V
  ab : G.adj a b
  ac : G.adj a c
  bc : G.adj b c

public inductive Reachable (n : ℕ) : ℕ → Graph → Prop where
  | start : Reachable n 0 (complete n)
  | step {k G a b c w} (prev : Reachable n k G) (ok : Legal G a b c w) :
      Reachable n (k + 1) (move G a b w)

variable {G : Graph} {a b c w x y n k : ℕ} {S : Finset ℕ}

lemma diff (h : G.adj x y) : x ≠ y := by rintro rfl; exact G.loopless _ h

lemma Legal.old (h : Legal G a b c w) (hx : x ∈ G.V) : x ≠ w :=
  fun eq => h.fresh (eq ▸ hx)

lemma Legal.keep (h : Legal G a b c w) (hx : x ∈ G.V) (hy : y ∈ G.V)
    (adj : G.adj x y) (h₁ : x ≠ a ∨ y ≠ b) (h₂ : x ≠ b ∨ y ≠ a) :
    (move G a b w).adj x y :=
  .inr (.inr ⟨h.old hx, h.old hy, adj, h₁, h₂⟩)

lemma Legal.new (h : Legal G a b c w) (hx : x ∈ G.V) (ax : G.adj a x)
    (bx : G.adj b x) : (move G a b w).adj w x :=
  .inl ⟨rfl, h.old hx, ax, bx⟩

lemma common (h : (move G a b w).adj w x) : G.adj a x ∧ G.adj b x := by
  simp only [move] at h
  grind

lemma unchanged (h : (move G a b w).adj x y) (hx : x ≠ w) (hy : y ≠ w) :
    G.adj x y ∧ (x ≠ a ∨ y ≠ b) ∧ (x ≠ b ∨ y ≠ a) := by
  simpa [move, hx, hy] using h

def Clique (G : Graph) (S : Finset ℕ) :=
  S ⊆ G.V ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.adj x y

open scoped Classical in
noncomputable def cliques (G : Graph) := G.V.powerset.filter (Clique G)

lemma mem_cliques : S ∈ cliques G ↔ Clique G S := by
  classical
  rw [cliques, mem_filter, mem_powerset]
  exact and_iff_right_of_imp fun h => h.1

def replacePair (a b w : ℕ) (S : Finset ℕ) :=
  if a ∈ S ∧ b ∈ S then insert w ((S.erase a).erase b) else S

def restorePair (a b w : ℕ) (S : Finset ℕ) :=
  if w ∈ S then insert a (insert b (S.erase w)) else S

lemma forward (h : Legal G a b c w) (cl : Clique G S) :
    Clique (move G a b w) (replacePair a b w S) := by
  have sub : S ⊆ (move G a b w).V := cl.1.trans (subset_insert _ _)
  unfold replacePair
  split
  next pair =>
    have join {x} (hx : x ∈ (S.erase a).erase b) : (move G a b w).adj w x := by
      obtain ⟨xb, ha⟩ := mem_erase.mp hx
      obtain ⟨xa, xs⟩ := mem_erase.mp ha
      exact h.new (cl.1 xs) (cl.2 a pair.1 x xs xa.symm) (cl.2 b pair.2 x xs xb.symm)
    constructor
    · exact insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans
        ((erase_subset _ _).trans sub))
    intro x hx y hy ne
    rcases mem_insert.mp hx with xw | hx <;> rcases mem_insert.mp hy with yw | hy
    · exact False.elim (ne (xw.trans yw.symm))
    · subst x; exact join hy
    · subst y; exact (move G a b w).symm (join hx)
    · simp only [mem_erase] at hx hy
      exact h.keep (cl.1 hx.2.2) (cl.1 hy.2.2) (cl.2 _ hx.2.2 _ hy.2.2 ne)
        (.inl hx.2.1) (.inl hx.1)
  next missing =>
    refine ⟨sub, ?_⟩
    intro x hx y hy ne
    apply h.keep (cl.1 hx) (cl.1 hy) (cl.2 _ hx _ hy ne) <;> grind

lemma no_pair (h : Legal G a b c w) (cl : Clique (move G a b w) S) :
    ¬(a ∈ S ∧ b ∈ S) := by
  rintro ⟨ha, hb⟩
  have := unchanged (cl.2 a ha b hb (diff h.ab)) (h.old h.ha) (h.old h.hb)
  simp at this

lemma backward (h : Legal G a b c w) (cl : Clique (move G a b w) S) :
    Clique G (restorePair a b w S) := by
  have sub {x} (hx : x ∈ S) (ne : x ≠ w) := (mem_insert.mp (cl.1 hx)).resolve_left ne
  unfold restorePair
  split
  next hw =>
    have join {x} (hx : x ∈ S.erase w) : G.adj a x ∧ G.adj b x := by
      obtain ⟨ne, mem⟩ := mem_erase.mp hx
      exact common (cl.2 w hw x mem ne.symm)
    constructor
    · exact insert_subset h.ha (insert_subset h.hb fun _ hx =>
        sub (mem_erase.mp hx).2 (mem_erase.mp hx).1)
    intro x hx y hy ne
    simp only [mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact False.elim (ne rfl)
    · exact h.ab
    · exact (join hy).1
    · exact G.symm h.ab
    · exact False.elim (ne rfl)
    · exact (join hy).2
    · exact G.symm (join hx).1
    · exact G.symm (join hx).2
    · exact (unchanged (cl.2 _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 ne)
        (mem_erase.mp hx).1 (mem_erase.mp hy).1).1
  next hw =>
    have away {x} (hx : x ∈ S) : x ≠ w := fun eq => hw (eq ▸ hx)
    exact ⟨fun _ hx => sub hx (away hx), fun x hx y hy ne =>
      (unchanged (cl.2 x hx y hy ne) (away hx) (away hy)).1⟩

lemma same_count (h : Legal G a b c w) :
    (cliques G).card = (cliques (move G a b w)).card := by
  apply card_bij' (fun S _ => replacePair a b w S) (fun S _ => restorePair a b w S)
  · exact fun _ hs => mem_cliques.mpr (forward h (mem_cliques.mp hs))
  · exact fun _ hs => mem_cliques.mpr (backward h (mem_cliques.mp hs))
  · intro S hs
    have fresh : w ∉ S := fun hw => h.fresh ((mem_cliques.mp hs).1 hw)
    unfold restorePair replacePair
    split_ifs <;> ext x <;> simp only [mem_insert, mem_erase] at * <;> grind
  · intro S hs
    have missing := no_pair h (mem_cliques.mp hs)
    have aw := h.old h.ha
    have bw := h.old h.hb
    have miss_a (hw : w ∈ S) (ha : a ∈ S) :=
      G.loopless a (common ((mem_cliques.mp hs).2 _ hw _ ha aw.symm)).1
    have miss_b (hw : w ∈ S) (hb : b ∈ S) :=
      G.loopless b (common ((mem_cliques.mp hs).2 _ hw _ hb bw.symm)).2
    unfold replacePair restorePair
    split_ifs <;> ext x <;> simp only [mem_insert, mem_erase] at * <;> grind

/-- A graph is connected if no cut separates two of its vertices without
also separating the ends of some edge. -/
def Connected (G : Graph) :=
  ∀ S : Finset ℕ, (∀ x ∈ G.V, ∀ y ∈ G.V, G.adj x y → (x ∈ S ↔ y ∈ S)) →
    ∀ x ∈ G.V, ∀ y ∈ G.V, x ∈ S ↔ y ∈ S

lemma still_connected (h : Legal G a b c w) (conn : Connected G) :
    Connected (move G a b w) := by
  intro S cut
  have old {x} (hx : x ∈ G.V) : x ∈ (move G a b w).V := mem_insert_of_mem hx
  have wc := cut w (mem_insert_self _ _) c (old h.hc) (h.new h.hc h.ac h.bc)
  have ac := cut a (old h.ha) c (old h.hc)
    (h.keep h.ha h.hc h.ac (.inr (diff h.bc).symm) (.inr (diff h.ac).symm))
  have bc := cut b (old h.hb) c (old h.hc)
    (h.keep h.hb h.hc h.bc (.inr (diff h.bc).symm) (.inr (diff h.ac).symm))
  have oldcut : ∀ x ∈ G.V, ∀ y ∈ G.V, G.adj x y → (x ∈ S ↔ y ∈ S) := by
    intro x hx y hy adj
    by_cases ab : x = a ∧ y = b
    · rw [ab.1, ab.2]; exact ac.trans bc.symm
    by_cases ba : x = b ∧ y = a
    · rw [ba.1, ba.2]; exact bc.trans ac.symm
    exact cut _ (old hx) _ (old hy) (h.keep hx hy adj (by grind) (by grind))
  have all (x) (hx : x ∈ (move G a b w).V) : x ∈ S ↔ c ∈ S := by
    rcases mem_insert.mp hx with xw | h'
    · exact xw ▸ wc
    · exact conn S oldcut x h' c h.hc
  exact fun x hx y hy => (all x hx).trans (all y hy).symm

lemma invariants (r : Reachable n k G) :
    G.V.card = n + k ∧ (cliques G).card = 2 ^ n ∧ Connected G := by
  induction r with
  | start =>
    refine ⟨by simp [complete], ?_, ?_⟩
    · have eq : cliques (complete n) = (range n).powerset := by
        ext S
        rw [mem_cliques, mem_powerset]
        exact ⟨fun h => h.1, fun sub => ⟨sub, fun _ _ _ _ ne => ne⟩⟩
      rw [eq, card_powerset, card_range]
    · intro S cut x hx y hy
      by_cases e : x = y
      · rw [e]
      exact cut x hx y hy e
  | step prev h ih =>
    refine ⟨?_, (same_count h).symm.trans ih.2.1, still_connected h ih.2.2⟩
    simp [move, h.fresh, ih.1, Nat.add_assoc]

lemma frontier (conn : Connected G) (sub : S ⊆ G.V) (ne : S.Nonempty)
    (proper : S ≠ G.V) : ∃ x ∈ S, ∃ y ∈ G.V, y ∉ S ∧ G.adj x y := by
  by_contra! no
  have cut : ∀ x ∈ G.V, ∀ y ∈ G.V, G.adj x y → (x ∈ S ↔ y ∈ S) := by
    intro x hx y hy adj
    exact ⟨fun xs => by_contra fun ys => no x xs y hy ys adj,
      fun ys => by_contra fun xs => no y ys x hx xs (G.symm adj)⟩
  obtain ⟨x, hx⟩ := ne
  exact proper (Subset.antisymm sub fun y hy => (conn S cut x (sub hx) y hy).mp hx)

noncomputable def inside (G : Graph) (S : Finset ℕ) := (cliques G).filter (· ⊆ S)

lemma mem_inside {T : Finset ℕ} : S ∈ inside G T ↔ Clique G S ∧ S ⊆ T := by
  simp only [inside, mem_filter, mem_cliques]

lemma single (hx : x ∈ G.V) : Clique G {x} := by
  refine ⟨singleton_subset_iff.mpr hx, ?_⟩
  simp

lemma pair (hx : x ∈ G.V) (hy : y ∈ G.V) (adj : G.adj x y) : Clique G {x,y} := by
  refine ⟨insert_subset hx (singleton_subset_iff.mpr hy), ?_⟩
  have rev := G.symm adj
  simp only [mem_insert, mem_singleton]
  grind

/-- Each new vertex reached contributes both its singleton and an edge. -/
lemma grow (conn : Connected G) (sub : S ⊆ G.V) (ne : S.Nonempty)
    (count : 2 * S.card ≤ (inside G S).card) : 2 * G.V.card ≤ (cliques G).card := by
  induction m : G.V.card - S.card using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    by_cases same : S = G.V
    · rw [← same]
      exact count.trans (card_le_card (filter_subset _ _))
    obtain ⟨x, hx, y, hy, ys, adj⟩ := frontier conn sub ne same
    have gt := card_lt_card (show S ⊂ G.V from ⟨sub, fun back => same (Subset.antisymm sub back)⟩)
    have step := card_insert_of_notMem ys
    apply ih (G.V.card - (insert y S).card) (by omega)
      (insert_subset hy sub) (insert_nonempty y S) _ rfl
    have sub' : insert {x,y} (insert {y} (inside G S)) ⊆ inside G (insert y S) := by
      refine insert_subset ?_ (insert_subset ?_ ?_)
      · exact mem_inside.mpr ⟨pair (sub hx) hy adj,
          insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))⟩
      · exact mem_inside.mpr ⟨single hy, singleton_subset_iff.mpr (mem_insert_self _ _)⟩
      intro T ht
      obtain ⟨cl, inc⟩ := mem_inside.mp ht
      exact mem_inside.mpr ⟨cl, inc.trans (subset_insert _ _)⟩
    have fresh : ({y} : Finset ℕ) ∉ inside G S :=
      fun h => ys ((mem_inside.mp h).2 (mem_singleton_self _))
    have edge : ({x,y} : Finset ℕ) ∉ insert {y} (inside G S) := by
      intro e
      rcases mem_insert.mp e with eq | h
      · have : x ∈ ({y} : Finset ℕ) := eq ▸ mem_insert_self x {y}
        exact diff adj (mem_singleton.mp this)
      · exact ys ((mem_inside.mp h).2 (by simp))
    have bound := card_le_card sub'
    rw [card_insert_of_notMem edge, card_insert_of_notMem fresh] at bound
    omega

lemma upper (hn : 3 ≤ n) (r : Reachable n k G) : k ≤ 2 ^ (n - 1) - n := by
  obtain ⟨size, count, conn⟩ := invariants r
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < G.V.card by omega)
  have start : 2 * ({x} : Finset ℕ).card ≤ (inside G {x}).card := by
    rw [card_singleton, mul_one]
    exact one_lt_card.mpr ⟨∅, mem_inside.mpr ⟨⟨empty_subset _, by simp⟩, empty_subset _⟩,
      {x}, mem_inside.mpr ⟨single hx, Subset.refl _⟩, (singleton_ne_empty _).symm⟩
  have bound := grow conn (singleton_subset_iff.mpr hx) (singleton_nonempty x) start
  have pow : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- Our strategy keeps c adjacent to every other vertex. -/
def Center (G : Graph) (c : ℕ) :=
  c ∈ G.V ∧ ∀ x ∈ G.V, x ≠ c → G.adj x c

lemma preserve_center (h : Legal G a b c w) (center : Center G c) :
    Center (move G a b w) c := by
  refine ⟨mem_insert_of_mem center.1, ?_⟩
  intro x hx ne
  rcases mem_insert.mp hx with xw | xV
  · subst x
    exact h.new center.1 h.ac h.bc
  · exact h.keep xV center.1 (center.2 _ xV ne)
      (.inr (diff h.bc).symm) (.inr (diff h.ac).symm)

/-- In a star a clique is determined by whether it contains c and
the choice of at most one other vertex. -/
lemma star_bound (hc : c ∈ G.V) (none : ∀ a ∈ G.V, a ≠ c → ∀ b ∈ G.V, b ≠ c → ¬G.adj a b) :
    (cliques G).card ≤ 2 * G.V.card := by
  let f := fun x : ℕ => if x = c then ∅ else ({x} : Finset ℕ)
  let bare := G.V.image f
  let full := G.V.image (fun x => insert c (f x))
  have cover : cliques G ⊆ bare ∪ full := by
    intro S hs
    have cl := mem_cliques.mp hs
    have small : (S.erase c).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xc, xs⟩ := mem_erase.mp hx
      obtain ⟨yc, ys⟩ := mem_erase.mp hy
      exact by_contra fun ne => none x (cl.1 xs) xc y (cl.1 ys) yc (cl.2 x xs y ys ne)
    obtain ⟨x, xv, eq⟩ : ∃ x ∈ G.V, f x = S.erase c := by
      by_cases zero : (S.erase c).card = 0
      · exact ⟨c, hc, by simp [f, card_eq_zero.mp zero]⟩
      obtain ⟨x, ex⟩ := card_eq_one.mp (show (S.erase c).card = 1 by omega)
      have mem : x ∈ S.erase c := by rw [ex]; simp
      obtain ⟨xc, xs⟩ := mem_erase.mp mem
      exact ⟨x, cl.1 xs, by simp [f, xc, ex]⟩
    by_cases cs : c ∈ S
    · exact mem_union_right _ (mem_image.mpr ⟨x, xv, by rw [eq, insert_erase cs]⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨x, xv, by rw [eq, erase_eq_of_notMem cs]⟩)
  rw [Nat.two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

lemma next_move (center : Center G c) (more : 2 * G.V.card < (cliques G).card) :
    ∃ a b w, Legal G a b c w := by
  obtain ⟨w, sub⟩ := exists_nat_subset_range G.V
  have fresh : w ∉ G.V := fun mem => (Nat.lt_irrefl _) (mem_range.mp (sub mem))
  by_contra! no
  apply more.not_ge
  apply star_bound center.1
  exact fun a ha ac b hb bc ab => no a b w
    ⟨ha, hb, center.1, fresh, ab, center.2 a ha ac, center.2 b hb bc⟩

lemma construct (hn : 3 ≤ n) (limit : k ≤ 2 ^ (n - 1) - n) :
    ∃ G, Reachable n k G ∧ Center G 0 := by
  induction k with
  | zero => exact ⟨complete n, .start, mem_range.mpr (by omega), fun _ _ ne => ne⟩
  | succ k ih =>
    obtain ⟨G, r, center⟩ := ih (by omega)
    obtain ⟨size, count, _⟩ := invariants r
    have pow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    obtain ⟨a, b, w, h⟩ := next_move center (by omega)
    exact ⟨_, .step r h, preserve_center h center⟩

public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest {k | ∃ G, Reachable n k G} (2 ^ (n - 1) - n) := by
  obtain ⟨G, r, _⟩ := construct hn (le_refl _)
  exact ⟨⟨G, r⟩, fun _ ⟨_, r⟩ => upper hn r⟩

end Bariz.Turkey.Revenge2024.P3
