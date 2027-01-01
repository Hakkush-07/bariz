module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation

/-!
# Turkey Mathematical Olympiad 2007, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h435411p2456442)

## Restatement

A country has $n\ge 3$ cities, with at most one road between any two. Deleting any
city and its incident roads leaves the country connected. For any two distinct cities
$A,B$, we may orient up to $k$ roads. Whichever directions are then assigned to the
remaining roads, every road must lie on some directed path from $A$ to $B$ visiting
each city at most once. Find the least $k$ that always suffices.

## Solution

We claim that $k=2n-3$. In the complete graph, the $n-1$ roads at $A$ must all
point outwards and the $n-1$ roads at $B$ must all point inwards. Only $AB$ is
counted twice, giving the lower bound.

Order the cities from $A$ to $B$ so that each city except $A$ has an earlier
neighbour, and each except $B$ has a later one. Here is how to do this.
Start with $A$ and keep the set $R$ of remaining cities connected. Until only
$B$ remains, some $x\in R$ other than $B$ has a neighbour outside $R$, since
deleting $B$ leaves the country connected. Among such $x$ choose one for which
the component $U$ of $B$ in $R\setminus\{x\}$ is largest. Then $x$ has a
neighbour in $U$. If any cities remain in $R\setminus(U\cup\{x\})$, one of
them must have a neighbour outside $R$, by connectivity after deleting $x$.
Taking that city in place of $x$ would keep all of $U\cup\{x\}$ connected,
a contradiction. Thus we can put $x$ next and continue.

For each city orient the road from its earliest neighbour and the road to
its latest neighbour, omitting the first choice at $A$ and the second at $B$.
A road spanning the greatest number of positions is chosen at both ends,
so at most $2n-3$ roads are used.

Every forward road extends in both directions to an increasing path from
$A$ to $B$. Now suppose $X\to Y$ goes backwards. The earliest neighbour
of $X$ must precede $Y$, and the latest neighbour of $Y$ must follow $X$.
Use these two roads on either side of $X\to Y$ and extend as before.
The two extensions are disjoint and neither revisits $X$ or $Y$. $\square$
-/

namespace Bariz.Turkey.MO2007.P6

open Finset Relation

/-- Connectivity after deleting a vertex, expressed by cuts. -/
public structure Country (n : ℕ) where
  road : Fin n → Fin n → Prop
  symm : ∀ {u v}, road u v → road v u
  simple : ∀ u, ¬road u u
  robust : ∀ z (X : Finset (Fin n)), X.Nonempty → z ∉ X →
    (∃ v, v ≠ z ∧ v ∉ X) → ∃ u ∈ X, ∃ v ∉ X, v ≠ z ∧ road u v

variable {n : ℕ} (G : Country n) (a b : Fin n)

/-- Every nonempty part away from the root has an edge to its complement in R. -/
private def Connected (R : Finset (Fin n)) : Prop :=
  b ∈ R ∧ ∀ X ⊆ R, X.Nonempty → b ∉ X → ∃ u ∈ X, ∃ v ∈ R, v ∉ X ∧ G.road u v

private lemma attach {R : Finset (Fin n)} {x y : Fin n}
    (h : Connected G b R) (hy : y ∈ R) (he : G.road x y) :
    Connected G b (insert x R) := by
  refine ⟨mem_insert_of_mem h.1, fun X sub ne hb => ?_⟩
  by_cases hX : (X ∩ R).Nonempty
  · obtain ⟨u, hu, v, hv, hn, e⟩ :=
      h.2 _ inter_subset_right hX (fun m => hb (mem_inter.mp m).1)
    exact ⟨u, (mem_inter.mp hu).1, v, mem_insert_of_mem hv,
      fun m => hn (mem_inter.mpr ⟨m, hv⟩), e⟩
  obtain ⟨w, hw⟩ := ne
  rcases mem_insert.mp (sub hw) with rfl | hr
  · exact ⟨w, hw, y, mem_insert_of_mem hy, fun m => hX ⟨y, mem_inter.mpr ⟨m, hy⟩⟩, he⟩
  · exact (hX ⟨w, mem_inter.mpr ⟨hw, hr⟩⟩).elim

private lemma removeNext (R : Finset (Fin n)) (hr : Connected G b R) (ha : a ∉ R)
    (more : ∃ v ∈ R, v ≠ b) :
    ∃ x ∈ R, x ≠ b ∧ (∃ u ∉ R, G.road u x) ∧ Connected G b (R.erase x) ∧
      ∃ v ∈ R.erase x, G.road x v := by
  classical
  let boundary := fun x => x ∈ R ∧ x ≠ b ∧ ∃ u ∉ R, G.road u x
  have start : ∃ x, boundary x := by
    obtain ⟨v, hv, hvb⟩ := more
    obtain ⟨u, hu, x, hx, hxb, e⟩ := G.robust b Rᶜ ⟨a, mem_compl.mpr ha⟩
      (by simpa using hr.1) ⟨v, hvb, by simpa using hv⟩
    exact ⟨x, by simpa using hx, hxb, u, mem_compl.mp hu, e⟩
  let options := R.powerset.filter fun U =>
    Connected G b U ∧ ∃ x, boundary x ∧ x ∉ U
  have nonempty : options.Nonempty := by
    obtain ⟨x, hx⟩ := start
    refine ⟨{b}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr.1),
      ⟨mem_singleton_self _, ?_⟩, x, hx, by simpa using hx.2.1⟩⟩
    rintro X sub ⟨v, hv⟩ h
    exact (h ((mem_singleton.mp (sub hv)) ▸ hv)).elim
  obtain ⟨U, hu, best⟩ := options.exists_max_image card nonempty
  obtain ⟨sub, con, x, hx, out⟩ := mem_filter.mp hu
  have inc := mem_powerset.mp sub
  have only : ∀ z ∈ R, z ∉ U → ∀ w ∈ U, G.road z w → z = x := by
    intro z hz hzu w hw e
    by_contra h
    exact (card_lt_card (ssubset_insert hzu)).not_ge (best (insert z U)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz inc),
        attach G b con hw e, x, hx, by simp [Ne.symm h, out]⟩))
  obtain ⟨z, hz, w, hw, hwz, e⟩ := hr.2 (R \ U) sdiff_subset
    ⟨x, mem_sdiff.mpr ⟨hx.1, out⟩⟩ (fun m => (mem_sdiff.mp m).2 con.1)
  have hwU : w ∈ U := by
    by_contra h
    exact hwz (mem_sdiff.mpr ⟨hw, h⟩)
  have eq := only z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2 w hwU e
  subst z
  have full : R.erase x = U := by
    refine Subset.antisymm (fun v hv => ?_) (fun v hv =>
      mem_erase.mpr ⟨fun eq => out (eq ▸ hv), inc hv⟩)
    by_contra h
    let X := R.erase x \ U
    obtain ⟨i, hi, j, hj, hjx, ij⟩ := G.robust x X
      ⟨v, mem_sdiff.mpr ⟨hv, h⟩⟩ (by simp [X])
      ⟨b, hx.2.1.symm, fun m => (mem_sdiff.mp m).2 con.1⟩
    obtain ⟨hiR, hiU⟩ := mem_sdiff.mp hi
    obtain ⟨hix, hir⟩ := mem_erase.mp hiR
    have hjR : j ∉ R := by
      intro jr
      exact hj (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hjx, jr⟩,
        fun ju => hix (only i hir hiU j ju ij)⟩)
    have bi : boundary i := ⟨hir, fun eq => hiU (eq.symm ▸ con.1), j, hjR, G.symm ij⟩
    exact (card_lt_card (ssubset_insert out)).not_ge (best (insert x U)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx.1 inc),
        attach G b con hwU e, i, bi, by simp [hix, hiU]⟩))
  exact ⟨x, hx.1, hx.2.1, hx.2.2, full.symm ▸ con, w, full.symm ▸ hwU, e⟩

private lemma neighbor (hn : 3 ≤ n) (v : Fin n) : ∃ u, G.road v u := by
  have size : 1 < #(univ.erase v) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #(univ.erase v) by omega)
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < #((univ.erase v).erase z) by
    rw [card_erase_of_mem hz]
    omega)
  obtain ⟨u, hu, w, _, _, h⟩ := G.robust z {v} (singleton_nonempty _)
    (fun e => (mem_erase.mp hz).1 (mem_singleton.mp e))
    ⟨t, (mem_erase.mp ht).1, fun e => (mem_erase.mp (mem_erase.mp ht).2).1
      (mem_singleton.mp e)⟩
  exact ⟨w, mem_singleton.mp hu ▸ h⟩

/-- Outside cities have rank zero. The remaining ranks can all be shifted up by one. -/
private lemma number (hn : 3 ≤ n) (R : Finset (Fin n)) (h : Connected G b R) (ha : a ∉ R) :
    ∃ r : Fin n → ℕ, (∀ v, r v = 0 ↔ v ∉ R) ∧ Set.InjOn r ↑R ∧
      (∀ v ∈ R, ∃ u, G.road u v ∧ r u < r v) ∧
      (∀ v ∈ R, v ≠ b → ∃ u, G.road v u ∧ r v < r u) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
  by_cases more : ∃ v ∈ R, v ≠ b
  · obtain ⟨x, hx, hxb, ⟨u, hu, eux⟩, con, y, hy, exy⟩ := removeNext G a b R h ha more
    obtain ⟨r, zero, inj, lo, hi⟩ := ih _ (erase_ssubset hx) con
      (fun m => ha (mem_erase.mp m).2)
    have rx := (zero x).mpr (notMem_erase _ _)
    have stay (v) (hv : v ∉ R) : r v = 0 :=
      (zero v).mpr fun m => hv (mem_erase.mp m).2
    refine ⟨fun v => if v ∈ R then r v + 1 else 0, by simp, ?_, ?_, ?_⟩
    · intro i hi j hj eq
      change i ∈ R at hi
      change j ∈ R at hj
      simp only [ite_eq_left hi, ite_eq_left hj, Nat.add_right_cancel_iff] at eq
      by_cases ix : i = x
      · subst i
        by_contra jx
        exact (zero j).mp (eq.symm.trans rx) (mem_erase.mpr ⟨Ne.symm jx, hj⟩)
      by_cases jx : j = x
      · subst j
        exact ((zero i).mp (eq.trans rx) (mem_erase.mpr ⟨ix, hi⟩)).elim
      exact inj (mem_erase.mpr ⟨ix, hi⟩) (mem_erase.mpr ⟨jx, hj⟩) eq
    · intro v hv
      by_cases vx : v = x
      · subst v
        exact ⟨u, eux, by simp [hx, hu]⟩
      obtain ⟨w, e, lt⟩ := lo v (mem_erase.mpr ⟨vx, hv⟩)
      exact ⟨w, e, by simp only [ite_eq_left hv]; split <;> omega⟩
    · intro v hv vb
      by_cases vx : v = x
      · subst v
        have ry : r y ≠ 0 := fun m => (zero y).mp m hy
        exact ⟨y, exy, by simp [hx, (mem_erase.mp hy).2, rx, Nat.pos_of_ne_zero ry]⟩
      obtain ⟨w, e, lt⟩ := hi v (mem_erase.mpr ⟨vx, hv⟩) vb
      have hw : w ∈ R := by by_contra m; have := stay w m; omega
      exact ⟨w, e, by simp [hv, hw, lt]⟩
  have single : R = {b} := by
    ext i
    exact ⟨fun hi => mem_singleton.mpr (by by_contra e; exact more ⟨i, hi, e⟩),
      fun hi => (mem_singleton.mp hi).symm ▸ h.1⟩
  subst R
  obtain ⟨u, e⟩ := neighbor G hn b
  have ub : u ≠ b := fun eq => G.simple b (eq ▸ e)
  refine ⟨fun v => if v = b then 1 else 0, by simp, ?_, ?_, ?_⟩
  · intro i hi j hj _
    exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
  · simp only [mem_singleton, forall_eq]
    exact ⟨u, G.symm e, by simp [ub]⟩
  · simp

private lemma ordering (hn : 3 ≤ n) (hab : a ≠ b) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ r a = 0 ∧ (∀ v, r v ≤ r b) ∧
      (∀ v, v ≠ a → ∃ u, G.road u v ∧ r u < r v) ∧
      (∀ v, v ≠ b → ∃ u, G.road v u ∧ r v < r u) := by
  have con : Connected G b (univ.erase a) := by
    refine ⟨by simp [Ne.symm hab], fun X sub ne hb => ?_⟩
    obtain ⟨i, hi, j, hj, ja, ij⟩ := G.robust a X ne
      (fun e => (mem_erase.mp (sub e)).1 rfl) ⟨b, hab.symm, hb⟩
    exact ⟨i, hi, j, by simp [ja], hj, ij⟩
  obtain ⟨r, zero, inj, lo, hi⟩ := number G a b hn _ con (notMem_erase _ _)
  simp only [mem_erase, mem_univ, and_true, not_not] at zero lo hi
  have ra := (zero a).mpr rfl
  have next (v) (vb : v ≠ b) : ∃ u, G.road v u ∧ r v < r u := by
    by_cases va : v = a
    · subst v
      obtain ⟨u, e⟩ := neighbor G hn a
      have ru : r u ≠ 0 := fun h => G.simple a ((zero u).mp h ▸ e)
      exact ⟨u, e, by omega⟩
    exact hi v va vb
  obtain ⟨m, _, mx⟩ := univ.exists_max_image r ⟨a, mem_univ _⟩
  have mb : m = b := by
    by_contra h
    obtain ⟨u, _, lt⟩ := next m h
    exact lt.not_ge (mx u (mem_univ _))
  subst m
  refine ⟨r, ?_, ra, fun v => mx v (mem_univ _), lo, next⟩
  intro i j eq
  by_cases ia : i = a
  · exact ia.trans ((zero j).mp (eq.symm.trans ((zero i).mpr ia))).symm
  by_cases ja : j = a
  · exact ((zero i).mp (eq.trans ((zero j).mpr ja))).trans ja.symm
  exact inj (by simp [ia]) (by simp [ja]) eq

/-- A path strictly increasing in a labelling cannot revisit a city. The labelling
may be chosen separately for each path, for example by numbering its vertices. -/
public def Climb (D : Fin n → Fin n → Prop) (w : Fin n → ℕ) :=
  ReflTransGen (fun i j => D i j ∧ w i < w j)

public def Through (D : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  D x y ∧ ∃ w : Fin n → ℕ, w x < w y ∧ Climb D w a x ∧ Climb D w y b

public structure Completion (F : Finset (Fin n × Fin n)) (D : Fin n → Fin n → Prop) : Prop where
  keeps : ∀ {x y}, (x, y) ∈ F → D x y
  roads : ∀ {x y}, D x y → G.road x y
  covers : ∀ {x y}, G.road x y → D x y ∨ D y x
  unique : ∀ {x y}, D x y → ¬D y x

public def Suffices (n k : ℕ) : Prop :=
  ∀ (G : Country n) (a b : Fin n), a ≠ b → ∃ F : Finset (Fin n × Fin n),
    #F ≤ k ∧ (∀ x y, (x, y) ∈ F → G.road x y ∧ (y, x) ∉ F) ∧
    ∀ D, Completion G F D → ∀ x y, D x y → Through a b D x y

private lemma extendLeft (r : Fin n → ℕ) (D : Fin n → Fin n → Prop)
    (prev : ∀ v, v ≠ a → ∃ u, D u v ∧ r u < r v)
    (w : Fin n → ℕ) (z : Fin n) (same : ∀ i, r i ≤ r z → w i = r i) :
    Climb D w a z := by
  by_cases eq : z = a
  · subst z; exact .refl
  obtain ⟨u, e, lt⟩ := prev z eq
  exact (extendLeft r D prev w u fun i h => same i (h.trans lt.le)).tail
    ⟨e, by rw [same u lt.le, same z le_rfl]; exact lt⟩
termination_by r z

private lemma extendRight (r : Fin n → ℕ) (D : Fin n → Fin n → Prop)
    (top : ∀ v, r v ≤ r b) (next : ∀ v, v ≠ b → ∃ u, D v u ∧ r v < r u)
    (w : Fin n → ℕ) (z : Fin n) (same : ∀ i, r z ≤ r i → w i = r i) :
    Climb D w z b := by
  by_cases eq : z = b
  · subst z; exact .refl
  obtain ⟨u, e, lt⟩ := next z eq
  exact (extendRight r D top next w u fun i h => same i (lt.le.trans h)).head
    ⟨e, by rw [same u lt.le, same z le_rfl]; exact lt⟩
termination_by r b - r z
decreasing_by have := top u; omega

/-- For a road directed backwards, jump strictly past both endpoints on each side. -/
private lemma extendRoad (r : Fin n → ℕ) (inj : Function.Injective r)
    (zero : r a = 0) (top : ∀ v, r v ≤ r b) (D : Fin n → Fin n → Prop)
    (orient : ∀ {i j}, D i j → G.road i j) (one : ∀ {i j}, D i j → ¬D j i)
    (prev : ∀ v, v ≠ a → ∃ u, D u v ∧ r u < r v ∧ ∀ t, G.road t v → r u ≤ r t)
    (next : ∀ v, v ≠ b → ∃ u, D v u ∧ r v < r u ∧ ∀ t, G.road v t → r t ≤ r u)
    (x y : Fin n) (d : D x y) : Through a b D x y := by
  have left := extendLeft a r D fun i hi => by
    obtain ⟨v, e, lt, _⟩ := prev i hi
    exact ⟨v, e, lt⟩
  have right := extendRight b r D top fun i hi => by
    obtain ⟨v, e, lt, _⟩ := next i hi
    exact ⟨v, e, lt⟩
  refine ⟨d, ?_⟩
  rcases lt_trichotomy (r x) (r y) with lt | eq | gt
  · exact ⟨r, lt, left r x fun _ _ => rfl, right r y fun _ _ => rfl⟩
  · have h := inj eq
    subst x
    exact (G.simple y (orient d)).elim
  obtain ⟨u, du, _, low⟩ := prev x (by intro e; rw [e, zero] at gt; omega)
  obtain ⟨v, dv, _, high⟩ := next y (by intro e; rw [e] at gt; exact gt.not_ge (top x))
  have uy : r u < r y := (low y (G.symm (orient d))).lt_of_ne
    fun eq => one d (inj eq ▸ du)
  have xv : r x < r v := (high x (G.symm (orient d))).lt_of_ne
    fun eq => one d ((inj eq).symm ▸ dv)
  let w := fun i => if i = x then r y else if i = y then r x else r i
  have yx : y ≠ x := fun eq => gt.ne (congrArg r eq)
  have below (i) (h : r i ≤ r u) : w i = r i := by
    have ix : i ≠ x := by intro e; rw [e] at h; omega
    have iy : i ≠ y := by intro e; rw [e] at h; omega
    simp [w, ix, iy]
  have above (i) (h : r v ≤ r i) : w i = r i := by
    have ix : i ≠ x := by intro e; rw [e] at h; omega
    have iy : i ≠ y := by intro e; rw [e] at h; omega
    simp [w, ix, iy]
  exact ⟨w, by simp [w, yx, gt],
    (left w u below).tail ⟨du, by rw [below u le_rfl]; simpa [w] using uy⟩,
    (right w v above).head ⟨dv, by rw [above v le_rfl]; simpa [w, yx] using xv⟩⟩

private lemma upper (hn : 3 ≤ n) : Suffices n (2 * n - 3) := by
  classical
  intro G a b hab
  obtain ⟨r, inj, ra, top, prev, next⟩ := ordering G a b hn hab
  let N := fun x => univ.filter (G.road x)
  have ne (x) : (N x).Nonempty := by
    obtain ⟨u, h⟩ := neighbor G hn x
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  choose lo hlo minL using fun x => (N x).exists_min_image r (ne x)
  choose hi hhi maxH using fun x => (N x).exists_max_image r (ne x)
  have el (x) := G.symm (mem_filter.mp (hlo x)).2
  have eh (x) := (mem_filter.mp (hhi x)).2
  have low (x y) (h : G.road y x) : r (lo x) ≤ r y :=
    minL x _ (mem_filter.mpr ⟨mem_univ _, G.symm h⟩)
  have high (x y) (h : G.road x y) : r y ≤ r (hi x) :=
    maxH x _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have less (x) (hx : x ≠ a) : r (lo x) < r x := by
    obtain ⟨u, e, lt⟩ := prev x hx
    exact lt_of_le_of_lt (low _ _ e) lt
  have more (x) (hx : x ≠ b) : r x < r (hi x) := by
    obtain ⟨u, e, lt⟩ := next x hx
    exact lt_of_lt_of_le lt (high _ _ e)
  let L := (univ.erase a).image fun x => (lo x, x)
  let H := (univ.erase b).image fun x => (x, hi x)
  have left (x) (hx : x ≠ a) : (lo x, x) ∈ L :=
    mem_image.mpr ⟨x, by simp [hx], rfl⟩
  have right (x) (hx : x ≠ b) : (x, hi x) ∈ H :=
    mem_image.mpr ⟨x, by simp [hx], rfl⟩
  have inc (x y) (h : (x, y) ∈ L ∪ H) : G.road x y ∧ r x < r y := by
    rcases mem_union.mp h with h | h
    · obtain ⟨v, hv, eq⟩ := mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨el _, less _ (mem_erase.mp hv).1⟩
    · obtain ⟨v, hv, eq⟩ := mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨eh _, more _ (mem_erase.mp hv).1⟩
  refine ⟨L ∪ H, ?_, fun x y h => ⟨(inc x y h).1,
    fun e => (inc x y h).2.not_ge (inc y x e).2.le⟩, ?_⟩
  · -- The longest selected road is counted twice.
    obtain ⟨v, hv, best⟩ := (univ.erase a).exists_max_image
      (fun v => r v - r (lo v)) ⟨b, by simp [hab.symm]⟩
    have lt := less v (mem_erase.mp hv).1
    have up := high (lo v) v (el v)
    have down := low (hi (lo v)) (lo v) (eh _)
    have ub : lo v ≠ b := by intro e; rw [e] at lt; exact lt.not_ge (top v)
    have wa : hi (lo v) ≠ a := by intro e; rw [e] at up; omega
    have mx : r (hi (lo v)) - r (lo (hi (lo v))) ≤ r v - r (lo v) :=
      best (hi (lo v)) (by simp [wa])
    have eq : hi (lo v) = v := inj (by omega)
    have shared : 0 < #(L ∩ H) := card_pos.mpr ⟨(lo v, v), mem_inter.mpr
      ⟨left v (mem_erase.mp hv).1, by simpa only [eq] using right _ ub⟩⟩
    have hl : #L ≤ #(univ.erase a) := card_image_le
    have hh : #H ≤ #(univ.erase b) := card_image_le
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hl hh
    have := card_union_add_card_inter L H
    omega
  · intro D c
    exact extendRoad G a b r inj ra top D c.roads c.unique
      (fun v hv => ⟨lo v, c.keeps (mem_union_left _ (left v hv)), less _ hv, low v⟩)
      (fun v hv => ⟨hi v, c.keeps (mem_union_right _ (right v hv)), more _ hv, high v⟩)

private lemma monotonePath {D : Fin n → Fin n → Prop} {w : Fin n → ℕ} {x y : Fin n}
    (path : Climb D w x y) : w x ≤ w y := by
  induction path with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans e.2.le

private def complete (n : ℕ) : Country n where
  road i j := i ≠ j
  symm := Ne.symm
  simple _ h := h rfl
  robust := by
    rintro z X ⟨u, hu⟩ _ ⟨v, hv, out⟩
    exact ⟨u, hu, v, out, hv, fun e => out (e ▸ hu)⟩

private lemma lower (hn : 3 ≤ n) {k : ℕ} (h : Suffices n k) : 2 * n - 3 ≤ k := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b]; omega
  obtain ⟨F, size, valid, paths⟩ := h (complete n) a b hab
  -- Point every free road towards its smaller endpoint.
  let D := fun x y => (x, y) ∈ F ∨ (y, x) ∉ F ∧ y < x
  have c : Completion (complete n) F D := by
    refine ⟨fun e => Or.inl e, ?_, ?_, ?_⟩
    · rintro x y (hxy | hxy)
      · exact (valid x y hxy).1
      · exact hxy.2.ne'
    · intro x y xy
      change x ≠ y at xy
      by_cases e : (x, y) ∈ F
      · exact .inl (.inl e)
      by_cases f : (y, x) ∈ F
      · exact .inr (.inl f)
      exact (lt_or_gt_of_ne xy).elim (fun l => .inr (.inr ⟨e, l⟩))
        (fun g => .inl (.inr ⟨f, g⟩))
    · rintro x y (p | ⟨p, l⟩) (q | ⟨q, g⟩)
      · exact (valid x y p).2 q
      · exact q p
      · exact p q
      · exact l.not_ge g.le
  have start (i) (ia : i ≠ a) : (a, i) ∈ F := by
    by_contra out
    have ai : a < i := lt_of_le_of_ne (Nat.zero_le i.val) ia.symm
    obtain ⟨_, w, lt, p, _⟩ := paths D c i a (.inr ⟨out, ai⟩)
    exact lt.not_ge (monotonePath p)
  have finish (i) (ib : i ≠ b) : (i, b) ∈ F := by
    by_contra out
    have lt : i < b := lt_of_le_of_ne (show i.val ≤ n - 1 by omega) ib
    obtain ⟨_, w, lt, _, p⟩ := paths D c b i (.inr ⟨out, lt⟩)
    exact lt.not_ge (monotonePath p)
  let S := (univ.erase a).image (fun i => (a, i))
  let T := ((univ.erase a).erase b).image (fun i => (i, b))
  have sub : S ∪ T ⊆ F := by
    intro e m
    rcases mem_union.mp m with m | m
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp m
      exact start _ (mem_erase.mp hi).1
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp m
      exact finish _ (mem_erase.mp hi).1
  have dis : Disjoint S T := by
    rw [disjoint_left]
    intro e he ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨j, hj, eq⟩ := mem_image.mp ht
    exact (mem_erase.mp (mem_erase.mp hj).2).1 (Prod.mk.inj eq).1
  have bound := (card_le_card sub).trans size
  rw [card_union_of_disjoint dis] at bound
  unfold S T at bound
  rw [card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).2),
    card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).1),
    card_erase_of_mem (show b ∈ univ.erase a by simp [hab.symm]),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at bound
  omega

public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    Suffices n (2 * n - 3) ∧ ∀ k, Suffices n k → 2 * n - 3 ≤ k :=
  ⟨upper hn, fun _ => lower hn⟩

end Bariz.Turkey.MO2007.P6
