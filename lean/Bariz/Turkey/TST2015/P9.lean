module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

/-!
# Turkey Team Selection Test 2015, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072731p4670818)

## Restatement

In a country with $2015$ cities, exactly one airline operates a two-way flight
between each pair of cities. The flights between any three cities belong to
at most two airlines. Find the largest $k$ for which there must be a city
with at least $k$ flights operated by the same airline.

## Solution

**Answer.** $806$.

Colour the edges of the complete graph by the airlines. We first prove that
on any set of at least two vertices, at most two colours can each connect
the whole set.

Suppose red, blue and green all do so. We induct on the number of vertices,
the case of two vertices being clear. Delete a vertex $v$. By induction,
one of the three colours, say red, now has more than one component. All
edges between two different red components have one colour. Indeed, a
vertex outside a red component sees both ends of any red edge in it in
the same colour, since no triangle has three colours. We can follow a red
path and apply this observation to each of the two components in turn.

Each component contains a red neighbour of $v$, since red originally
connected all vertices. Take a blue neighbour $x$ and a green neighbour $y$
of $v$. Every edge from the component of $x$ to any other component must be
blue, by considering $v,x$ and a red neighbour of $v$ in that other component.
Similarly all edges leaving the component of $y$ must be green. This is
impossible, whether or not $x,y$ are in the same component.

Now partition the cities into as few groups as possible, with at least
two groups and with a single colour between each pair of groups. This
is possible by taking singletons. Each colour used between groups must
connect all the groups. Otherwise we could merge the groups in a nontrivial
component of that colour, by the same path argument. Hence there are at
most two colours between groups.

Suppose every city has at most $805$ flights in each colour. Each group
then has at least $2015-2\cdot805=405$ cities. Among any three groups,
two of the connecting edges have the same colour. Each city of their
common group has at least $810$ flights of this colour, a contradiction.
With only two groups, each would have at most $805$ cities, also impossible.

Finally take five groups of $403$ cities in a cycle. Colour flights within
groups red, flights between consecutive groups blue and all remaining
flights green. No triangle has three colours, and every city has $402$ red,
$806$ blue and $806$ green flights. $\square$

## Formalization

A set is closed in a colour if it contains all neighbours of that colour
of each of its members. We express connectivity by the absence of a proper
nonempty closed set. The proof of the two-colour lemma follows Gallai's
argument with these sets. Each group is represented by a single label.
-/

namespace Bariz.Turkey.TST2015.P9

open Finset

public abbrev City := Fin 5 × Fin 403
public abbrev Flights := City → City → ℕ

@[expose] public def degree (f : Flights) (v : City) (c : ℕ) : ℕ :=
  ((univ.erase v).filter fun w => f v w = c).card

public structure Valid (f : Flights) : Prop where
  symm : ∀ x y, f x y = f y x
  triangle : ∀ x y z, f x y = f x z ∨ f x y = f y z ∨ f x z = f y z

variable {f : Flights} {S : Finset City} {v x y z : City} {a b c : ℕ}

private def Closed (f : Flights) (S : Finset City) (c : ℕ) (P : City → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, P x → f x y = c → P y

private def Connected (f : Flights) (S : Finset City) (c : ℕ) : Prop :=
  ∀ P, Closed f S c P → ∀ x ∈ S, P x → ∀ y ∈ S, P y

private lemma complement (h : Valid f) {P : City → Prop} (cl : Closed f S c P) :
    Closed f S c (fun x => ¬P x) := by
  intro x hx y hy nx e py
  exact nx (cl y hy x hx py ((h.symm y x).trans e))

-- From the outside, vertices joined by a red edge have the same colour.
private lemma slice (h : Valid f) {P : City → Prop} (cl : Closed f S c P)
    (hz : z ∈ S) (nz : ¬P z) (b : ℕ) :
    Closed f S c (fun x => P x ∧ f z x = b) := by
  rintro x hx y hy ⟨px, ex⟩ e
  have py := cl x hx y hy px e
  have ex' : f z x ≠ c := fun k => nz (cl x hx z hz px ((h.symm x z).trans k))
  have ey' : f z y ≠ c := fun k => nz (cl y hy z hz py ((h.symm y z).trans k))
  refine ⟨py, ?_⟩
  rcases h.triangle z x y with eq | eq | eq
  · exact eq.symm.trans ex
  · exact (ex' (eq.trans e)).elim
  · exact (ey' (eq.trans e)).elim

private lemma reaches_vertex (h : Valid f) (conn : Connected f S a)
    (hv : v ∈ S) {P : City → Prop} (cl : Closed f (S.erase v) a P)
    (hx : x ∈ S.erase v) (px : P x) :
    ∃ y ∈ S.erase v, P y ∧ f v y = a := by
  by_contra! bad
  have cl' : Closed f S a (fun z => z ≠ v ∧ P z) := by
    rintro z hz y hy ⟨zv, pz⟩ e
    have ez := mem_erase.mpr ⟨zv, hz⟩
    have yv : y ≠ v := by
      rintro rfl
      exact bad z ez pz ((h.symm _ _).trans e)
    exact ⟨yv, cl z ez y (mem_erase.mpr ⟨yv, hy⟩) pz e⟩
  exact (conn _ cl' x (mem_of_mem_erase hx) ⟨(mem_erase.mp hx).1, px⟩ v hv).1 rfl

-- If vx is blue, all edges from x across a red cut are blue.
private lemma forced (h : Valid f) (conn : Connected f S a) (hv : v ∈ S)
    {P : City → Prop} (cl : Closed f (S.erase v) a P)
    (hx : x ∈ S.erase v) (px : P x) (nx : f v x ≠ a)
    (hy : y ∈ S.erase v) (ny : ¬P y) : f x y = f v x := by
  have cl' := slice h (complement h cl) hx (show ¬¬P x from not_not.mpr px) (f x y)
  obtain ⟨z, hz, ⟨nz, eq⟩, ez⟩ := reaches_vertex h conn hv cl' hy ⟨ny, rfl⟩
  rcases h.triangle v x z with e | e | e
  · exact (nx (e.trans ez)).elim
  · exact eq.symm.trans e.symm
  · exact (nz (cl x hx z hz px (e.symm.trans ez))).elim

private lemma separate {P : City → Prop} (h : Valid f) (conn : Connected f S a)
    (hv : v ∈ S) (cl : Closed f (S.erase v) a P) (hx : x ∈ S.erase v)
    (hy : y ∈ S.erase v) (px : P x) (ny : ¬P y) (nx : f v x ≠ a) (ey : f v y ≠ a) :
    f v x = f v y :=
  (forced h conn hv cl hx px nx hy ny).symm.trans
    ((h.symm x y).trans (forced h conn hv (complement h cl) hy ny ey hx (not_not.mpr px)))

private lemma inherits (h : Valid f) (conn : Connected f S a) (hv : v ∈ S)
    (hx : x ∈ S.erase v) (hy : y ∈ S.erase v)
    (nx : f v x ≠ a) (ny : f v y ≠ a) (ne : f v x ≠ f v y) :
    Connected f (S.erase v) a := by
  intro P cl i hi pi j hj
  by_contra nj
  obtain ⟨Q, cq, qx, z, hz, nz⟩ :
      ∃ Q, Closed f (S.erase v) a Q ∧ Q x ∧ ∃ z ∈ S.erase v, ¬Q z := by
    by_cases px : P x
    · exact ⟨P, cl, px, j, hj, nj⟩
    · exact ⟨_, complement h cl, px, i, hi, not_not.mpr pi⟩
  by_cases qy : Q y
  · have cl' := slice h cq hz nz (f z x)
    have diff : f z y ≠ f z x := by
      intro e
      apply ne
      rw [← forced h conn hv cq hx qx nx hz nz, ← forced h conn hv cq hy qy ny hz nz,
        h.symm x z, h.symm y z, e]
    exact ne (separate h conn hv cl' hx hy ⟨qx, rfl⟩ (fun hy' => diff hy'.2) nx ny)
  · exact ne (separate h conn hv cq hx hy qx qy nx ny)

private lemma atMostTwo (h : Valid f) (sz : 1 < S.card)
    (ha : Connected f S a) (hb : Connected f S b) (hc : Connected f S c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨v, hv, w, hw, vw⟩ := one_lt_card.mp sz
    have incident (d : ℕ) (hd : Connected f S d) : ∃ u ∈ S.erase v, f v u = d := by
      have cl : Closed f (S.erase v) d (fun _ => True) := fun _ _ _ _ _ _ => trivial
      obtain ⟨u, hu, _, e⟩ := reaches_vertex h hd hv cl (mem_erase.mpr ⟨vw.symm, hw⟩) trivial
      exact ⟨u, hu, e⟩
    obtain ⟨x, hx, ex⟩ := incident a ha
    obtain ⟨y, hy, ey⟩ := incident b hb
    obtain ⟨z, hz, ez⟩ := incident c hc
    have distinct : x ≠ y := by rintro rfl; exact ab (ex.symm.trans ey)
    apply ih (S.erase v) (erase_ssubset hv) (one_lt_card.mpr ⟨x, hx, y, hy, distinct⟩)
    · exact inherits h ha hv hy hz (ey ▸ ab.symm) (ez ▸ ac.symm) (by rwa [ey, ez])
    · exact inherits h hb hv hx hz (ex ▸ ab) (ez ▸ bc.symm) (by rwa [ex, ez])
    · exact inherits h hc hv hx hy (ex ▸ ac) (ey ▸ bc) (by rwa [ex, ey])

-- The component of x is the intersection of all closed sets containing x.
private lemma component (h : Valid f) (hx : x ∈ S) (hy : y ∈ S)
    (bad : ¬Connected f S (f x y)) :
    ∃ B : Finset City, x ∈ B ∧ y ∈ B ∧ (∃ z ∈ S, z ∉ B) ∧
      ∀ u ∈ B, ∀ z ∈ S, z ∉ B → f z u = f z x := by
  classical
  let B := S.filter fun u => ∀ P, Closed f S (f x y) P → P x → P u
  have prop (t : City) (ht : t ∈ S) (nt : t ∉ B) :
      ∃ P, Closed f S (f x y) P ∧ P x ∧ ¬P t := by
    simp only [B, mem_filter, ht, true_and] at nt
    push Not at nt
    exact nt
  refine ⟨B, mem_filter.mpr ⟨hx, fun _ _ e => e⟩,
    mem_filter.mpr ⟨hy, fun _ cl e => cl x hx y hy e rfl⟩, ?_, ?_⟩
  · unfold Connected at bad
    push Not at bad
    obtain ⟨P, cl, u, hu, pu, v, hv, nv⟩ := bad
    by_cases px : P x
    · exact ⟨v, hv, fun he => nv ((mem_filter.mp he).2 P cl px)⟩
    · exact ⟨u, hu, fun he => (mem_filter.mp he).2 _ (complement h cl) px pu⟩
  · intro u hu z hz nz
    obtain ⟨P, cl, px, np⟩ := prop z hz nz
    exact ((mem_filter.mp hu).2 _ (slice h cl hz np (f z x)) ⟨px, rfl⟩).2

private def labels (p : City → City) : Finset City := univ.image p

private lemma label (p : City → City) (i : City) : p i ∈ labels p :=
  mem_image_of_mem p (mem_univ i)

private def Partition (f : Flights) (p : City → City) : Prop :=
  1 < (labels p).card ∧ ∀ i j, p i ≠ p j → f i j = f (p i) (p j)

private lemma smallest (f : Flights) :
    ∃ p, Partition f p ∧ ∀ q, Partition f q → (labels p).card ≤ (labels q).card := by
  classical
  have start : Partition f id := by
    refine ⟨?_, fun _ _ _ => rfl⟩
    simp [labels, City, Fintype.card_prod]
  have ex : ∃ n, ∃ q, Partition f q ∧ (labels q).card = n := ⟨_, _, start, rfl⟩
  obtain ⟨p, hp, eq⟩ := Nat.find_spec ex
  exact ⟨p, hp, fun q hq => eq.trans_le (Nat.find_min' ex ⟨q, hq, rfl⟩)⟩

private lemma merge (h : Valid f) {p : City → City} (part : Partition f p)
    (least : ∀ q, Partition f q → (labels p).card ≤ (labels q).card)
    (hx : x ∈ labels p) (hy : y ∈ labels p) (ne : x ≠ y) :
    Connected f (labels p) (f x y) := by
  by_contra bad
  obtain ⟨B, xb, yb, ⟨z, hz, nz⟩, same⟩ := component h hx hy bad
  let q (i : City) := if p i ∈ B then x else p i
  have size : 1 < (labels q).card := by
    obtain ⟨i, _, ei⟩ := mem_image.mp hx
    obtain ⟨j, _, ej⟩ := mem_image.mp hz
    have diff : x ≠ z := fun e => nz (e ▸ xb)
    exact one_lt_card.mpr ⟨q i, label q i, q j, label q j, by simp [q, ei, ej, xb, nz, diff]⟩
  have good : Partition f q := by
    refine ⟨size, fun i j neq => ?_⟩
    have e : p i ≠ p j := by
      intro eq
      apply neq
      simp [q, eq]
    rw [part.2 i j e]
    by_cases hi : p i ∈ B <;> by_cases hj : p j ∈ B <;> simp only [q, hi, hj, ↓reduceIte] at neq ⊢
    · exact (neq rfl).elim
    · rw [h.symm (p i), h.symm x]
      exact same _ hi _ (label p j) hj
    · exact same _ hj _ (label p i) hi
  have sub : labels q ⊆ (labels p).erase y := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    unfold q
    split
    · exact mem_erase.mpr ⟨ne, hx⟩
    · rename_i outside
      exact mem_erase.mpr ⟨fun e => outside (e ▸ yb), label p i⟩
  exact (card_erase_lt_of_mem hy).not_ge ((least q good).trans (card_le_card sub))

private def Two (f : Flights) (S : Finset City) : Prop :=
  ∃ a b, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = a ∨ f x y = b

private lemma twoColours (h : Valid f) (sz : 1 < S.card)
    (conn : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Connected f S (f x y)) : Two f S := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp sz
  by_cases single : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u v = f x y
  · exact ⟨_, f x y, fun u hu v hv e => Or.inl (single u hu v hv e)⟩
  push Not at single
  obtain ⟨u, hu, v, hv, uv, diff⟩ := single
  refine ⟨f x y, f u v, fun i hi j hj ij => ?_⟩
  by_contra! bad
  exact atMostTwo h sz (conn x hx y hy ne) (conn u hu v hv uv) (conn i hi j hj ij)
    diff.symm bad.1.symm bad.2.symm

private def group (p : City → City) (x : City) := univ.filter fun i => p i = x

private def adjacent (f : Flights) (i : City) (c : ℕ) :=
  (univ.erase i).filter fun j => f i j = c

private lemma total : (univ : Finset City).card = 2015 := by simp [City, Fintype.card_prod]

variable {p : City → City}

private lemma groupBound (part : Partition f p) (palette : Two f (labels p))
    (small : ∀ i c, degree f i c < 806) (hx : x ∈ labels p) :
    405 ≤ (group p x).card := by
  obtain ⟨a, b, colours⟩ := palette
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have sub : univ ⊆ group p (p i) ∪ adjacent f i a ∪ adjacent f i b := by
    intro j hj
    by_cases eq : p i = p j
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj, eq.symm⟩))
    have e : j ∈ univ.erase i := mem_erase.mpr ⟨fun h => eq (congrArg p h.symm), hj⟩
    rcases colours _ (label p i) _ (label p j) eq with c | c
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨e, (part.2 _ _ eq).trans c⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨e, (part.2 _ _ eq).trans c⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have k := card_union_le (group p (p i)) (adjacent f i a)
  rw [total] at h
  have ha : (adjacent f i a).card < 806 := small i a
  have hb : (adjacent f i b).card < 806 := small i b
  omega

private lemma sees (part : Partition f p) (e : p v ≠ x) :
    group p x ⊆ adjacent f v (f (p v) x) := by
  intro i hi
  obtain ⟨hi, ix⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hi⟩, ?_⟩
  · rintro rfl
    exact e ix
  · rw [part.2 _ _ (by rwa [ix]), ix]

private lemma noFork (part : Partition f p) (small : ∀ i c, degree f i c < 806)
    (large : ∀ x ∈ labels p, 405 ≤ (group p x).card)
    (hx : x ∈ labels p) (hy : y ∈ labels p) (hz : z ∈ labels p)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : f x y ≠ f x z := by
  intro eq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have d : Disjoint (group p y) (group p z) := by
    exact disjoint_left.mpr fun _ h k =>
      yz ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have sub := sees (v := i) part xz
  rw [← eq] at sub
  have bound := card_le_card (union_subset (sees (v := i) part xy) sub)
  rw [card_union_of_disjoint d] at bound
  have le : (adjacent f i (f (p i) y)).card < 806 := small _ _
  have := large _ hy
  have := large _ hz
  omega

private lemma guarantee (h : Valid f) : ∃ v c, 806 ≤ degree f v c := by
  by_contra! small
  obtain ⟨p, part, least⟩ := smallest f
  have conn (x) (hx : x ∈ labels p) (y) (hy : y ∈ labels p) (ne : x ≠ y) :=
    merge h part least hx hy ne
  have palette := twoColours h part.1 conn
  have large (x) (hx : x ∈ labels p) := groupBound part palette small hx
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp part.1
  have only (z) (hz : z ∈ labels p) : z = x ∨ z = y := by
    by_contra! e
    rcases h.triangle x y z with eq | eq | eq
    · exact noFork part small large hx hy hz xy e.1.symm e.2.symm eq
    · rw [h.symm x y] at eq
      exact noFork part small large hy hx hz xy.symm e.2.symm e.1.symm eq
    · rw [h.symm x z, h.symm y z] at eq
      exact noFork part small large hz hx hy e.1 e.2 xy eq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have sub : univ ⊆ adjacent f i (f (p i) (p j)) ∪ adjacent f j (f (p j) (p i)) := by
    intro k hk
    rcases only _ (label p k) with e | e
    · exact mem_union_right _ (sees (v := j) part xy.symm (mem_filter.mpr ⟨hk, e⟩))
    · exact mem_union_left _ (sees (v := i) part xy (mem_filter.mpr ⟨hk, e⟩))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [total] at le
  have a : (adjacent f i (f (p i) (p j))).card < 806 := small _ _
  have b : (adjacent f j (f (p j) (p i))).card < 806 := small _ _
  omega

-- The five equal groups have a cycle in one colour and its complement in another.
private def route (i j : Fin 5) : ℕ :=
  if i = j then 0 else if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 1 else 2

private def schedule (x y : City) := route x.1 y.1

private lemma valid_schedule : Valid schedule := by
  have symm : ∀ i j : Fin 5, route i j = route j i := by decide
  have triangle : ∀ i j k : Fin 5, route i j = route i k ∨
      route i j = route j k ∨ route i k = route j k := by decide
  exact ⟨fun x y => symm x.1 y.1, fun x y z => triangle x.1 y.1 z.1⟩

private lemma maxDegree (x : City) (c : ℕ) : degree schedule x c ≤ 806 := by
  let groups := univ.filter fun j => route x.1 j = c
  have le : groups.card ≤ 2 := by
    by_cases lt : c < 3
    · have h : ∀ i : Fin 5, ∀ d : Fin 3,
          (univ.filter fun j => route i j = d.val).card ≤ 2 := by decide
      exact h x.1 ⟨c, lt⟩
    · have e : groups = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have eq := (mem_filter.mp hj).2
        unfold route at eq
        split_ifs at eq <;> omega
      simp [e]
  have sub : adjacent schedule x c ⊆ groups ×ˢ (univ : Finset (Fin 403)) := by
    intro y hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, mem_univ _⟩
  have h := card_le_card sub
  rw [card_product, card_univ, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right 403 le)

public theorem solution :
    (∀ f : Flights, Valid f → ∃ v c, 806 ≤ degree f v c) ∧
    ∃ f : Flights, Valid f ∧ ∀ v c, degree f v c ≤ 806 :=
  ⟨fun _ => guarantee, schedule, valid_schedule, maxDegree⟩

end Bariz.Turkey.TST2015.P9
