module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3041988p27390238)

## Restatement

In a school with $n$ students, each student has exactly $2023$ friends,
and any two distinct students who are not friends have exactly $2022$
common friends. Find all possible positive integers $n$.

## Solution

More generally, let the two numbers be $2k+1$ and $2k$. We will show that
$$n=2k+4\quad\text{or}\quad n=2k+2r,\qquad r\ge1,\quad r\mid k.$$

Write $C_x$ for the set consisting of $x$ and all students who are not
friends with $x$. Its size $u=n-2k-1$ is odd, since counting friendships
twice gives $n(2k+1)$ even. If $y\in C_x$ and $y\ne x$, exactly one friend
of $x$ is missing from the friends of $y$. In other words,
$|C_y\setminus C_x|=1$.

The cases $u=1,3$ give $n=2k+2,2k+4$. Suppose $u\ge5$ and fix $x$.
For each $y\in C_x\setminus\{x\}$, let $w$ be the unique student of
$C_y$ outside $C_x$. Since $C_w$ differs from $C_y$ in just one student,
it contains at least $u-2$ students of $C_x$. Two distinct choices of $w$
would give disjoint subsets of $C_x$, since a student of $C_x$ cannot
have two such outsiders. This is impossible as $2(u-2)>u$.

Thus the same $w$ works for every $y$, so $C_w$ consists of $w$ and
$C_x\setminus\{x\}$. The $u+1$ students in $C_x\cup\{w\}$ are therefore
friends with everyone outside this group. Repeating this argument partitions
the school into groups of $u+1=2r$ students. Hence $2r$ divides
$n=2k+2r$, giving $r\mid k$.

Conversely, divide $2k+2r$ students into groups of $2r$, and within each
group pair them off. Each student is friends with their partner and
everyone outside their group. Two nonfriends have precisely the $2k$
students outside their group as common friends. For $n=2k+4$, seat the
students in a circle and make everyone friends except immediate neighbours.
Each pair of neighbours has $n-4=2k$ common friends.

Finally $k=1011=3\cdot337$. This gives
$\boxed{2024,2026,2028,2696,4044}$. $\square$
-/

namespace Bariz.Turkey.TST2023.P2

open Finset

/-- The degree and the common-friend count are 2k+1 and 2k. -/
public structure School (α : Type) [DecidableEq α] (k : ℕ) where
  friends : α → Finset α
  noSelf : ∀ x, x ∉ friends x
  symm : ∀ {x y}, y ∈ friends x → x ∈ friends y
  degree : ∀ x, (friends x).card = 2 * k + 1
  common : ∀ {x y}, x ≠ y → y ∉ friends x → (friends x ∩ friends y).card = 2 * k

@[expose] public def Possible (k n : ℕ) : Prop :=
  0 < n ∧ ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
    Fintype.card α = n ∧ Nonempty (School α k)

structure LocalData {α : Type} [DecidableEq α] (C : α → Finset α) (u : ℕ) : Prop where
  self : ∀ x, x ∈ C x
  symm : ∀ {x y}, y ∈ C x → x ∈ C y
  size : ∀ x, (C x).card = u
  one : ∀ {x y}, x ≠ y → y ∈ C x → (C y \ C x).card = 1

variable {α : Type} [DecidableEq α] {k n u : ℕ} {C : α → Finset α}

section
variable [Fintype α]

lemma even_students (S : School α k) : Even (Fintype.card α) := by
  let G : SimpleGraph α := ⟨fun x y => y ∈ S.friends x,
    ⟨fun _ _ h => S.symm h⟩, ⟨S.noSelf⟩⟩
  let : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (y ∈ S.friends x))
  have odd (x : α) : Odd (G.degree x) := by
    have eq : G.neighborFinset x = S.friends x := by
      ext y
      exact G.mem_neighborFinset x y
    rw [← G.card_neighborFinset_eq_degree, eq, S.degree]
    exact ⟨k, rfl⟩
  simpa [odd] using G.even_card_odd_degree_vertices

lemma complement (S : School α k) :
    LocalData (fun x => (S.friends x)ᶜ) (Fintype.card α - (2 * k + 1)) where
  self x := mem_compl.mpr (S.noSelf x)
  symm h := mem_compl.mpr (fun a => mem_compl.mp h (S.symm a))
  size x := by rw [card_compl, S.degree]
  one {x y} ne h := by
    rw [compl_sdiff_compl]
    have eq := card_sdiff_add_card_inter (S.friends x) (S.friends y)
    rw [S.degree, S.common ne (mem_compl.mp h)] at eq
    omega

lemma realize (h : LocalData C u) (size : Fintype.card α = n) (eq : u + (2 * k + 1) = n) :
    Possible k n := by
  have deg (x : α) : (C x)ᶜ.card = 2 * k + 1 := by rw [card_compl, h.size]; omega
  refine ⟨by omega, α, inferInstance, inferInstance, size,
    ⟨fun x => (C x)ᶜ, fun x a => mem_compl.mp a (h.self x), ?_, deg, ?_⟩⟩
  · exact fun a => mem_compl.mpr (fun b => mem_compl.mp a (h.symm b))
  · intro x y ne hy
    have a := card_sdiff_add_card_inter (C x)ᶜ (C y)ᶜ
    have b : y ∈ C x := by simpa using hy
    rw [compl_sdiff_compl, h.one ne b, deg] at a
    omega

end

/-- A set is closed if its students are friends with everyone outside. -/
def Closed (C : α → Finset α) (T : Finset α) := ∀ x ∈ T, C x ⊆ T

namespace LocalData

variable (h : LocalData C u) {x y z w v : α}
include h

lemma at_most_one (hy : y ∈ C x) (hw : w ∈ C y) (ew : w ∉ C x)
    (hv : v ∈ C y) (ev : v ∉ C x) : w = v := by
  have ne : x ≠ y := fun e => ew (e.symm ▸ hw)
  obtain ⟨a, ha⟩ := card_eq_one.mp (h.one ne hy)
  have f (z : α) (hz : z ∈ C y) (ez : z ∉ C x) : z = a :=
    mem_singleton.mp (ha ▸ (mem_sdiff.mpr ⟨hz, ez⟩ : z ∈ C y \ C x))
  exact (f w hw ew).trans (f v hv ev).symm

lemma overlap (hy : y ∈ C x) (hw : w ∈ C y) (ew : w ∉ C x) :
    u ≤ (C w ∩ C x).card + 2 := by
  have xy : x ≠ y := fun e => ew (e.symm ▸ hw)
  have yw : y ≠ w := fun e => ew (e ▸ hy)
  have sub : C w \ C x ⊆ (C w \ C y) ∪ (C y \ C x) := by
    intro a ha
    obtain ⟨i, j⟩ := mem_sdiff.mp ha
    by_cases b : a ∈ C y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨b, j⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨i, b⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [h.one xy hy, h.one yw hw] at le
  have eq := card_sdiff_add_card_inter (C w) (C x)
  rw [h.size] at eq
  omega

lemma same_outsider (hu : 5 ≤ u) (hy : y ∈ C x) (hw : w ∈ C y) (ew : w ∉ C x)
    (hz : z ∈ C x) (hv : v ∈ C z) (ev : v ∉ C x) : w = v := by
  by_contra ne
  have dis : Disjoint (C w ∩ C x) (C v ∩ C x) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨aw, ax⟩ := mem_inter.mp ha
    exact ne (h.at_most_one ax (h.symm aw) ew (h.symm (mem_inter.mp hb).1) ev)
  have sub : (C w ∩ C x) ∪ (C v ∩ C x) ⊆ C x := union_subset inter_subset_right inter_subset_right
  have le := card_le_card sub
  rw [card_union_of_disjoint dis, h.size] at le
  have a := h.overlap hy hw ew
  have b := h.overlap hz hv ev
  omega

lemma group (hu : 5 ≤ u) {T : Finset α} (ht : Closed C T) (hx : x ∈ T) :
    ∃ B ⊆ T, B.card = u + 1 ∧ Closed C B := by
  obtain ⟨y, hy, ne⟩ := exists_mem_ne (s := C x) (by rw [h.size]; omega) x
  obtain ⟨w, eq⟩ := card_eq_one.mp (h.one ne.symm hy)
  obtain ⟨hw, ew⟩ := mem_sdiff.mp (show w ∈ C y \ C x by rw [eq]; simp)
  have other (z : α) (hz : z ∈ C x) (nz : z ≠ x) : w ∈ C z := by
    obtain ⟨v, e⟩ := card_eq_one.mp (h.one nz.symm hz)
    obtain ⟨hv, ev⟩ := mem_sdiff.mp (show v ∈ C z \ C x by rw [e]; simp)
    rwa [h.same_outsider hu hy hw ew hz hv ev]
  have sub : insert w ((C x).erase x) ⊆ C w := by
    refine insert_subset (h.self _) ?_
    intro z hz
    exact h.symm (other _ (mem_erase.mp hz).2 (mem_erase.mp hz).1)
  have all : insert w ((C x).erase x) = C w := by
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem (fun a => ew (mem_erase.mp a).2),
      card_erase_of_mem (h.self _), h.size, h.size]
    omega
  refine ⟨insert w (C x), insert_subset (ht _ (ht _ hx hy) hw) (ht x hx),
    by rw [card_insert_of_notMem ew, h.size], ?_⟩
  intro z hz a ha
  rcases mem_insert.mp hz with rfl | hz
  · rw [← all] at ha
    exact insert_subset_insert z (erase_subset _ _) ha
  by_cases ax : a ∈ C x
  · exact mem_insert_of_mem ax
  · exact mem_insert.mpr (Or.inl (h.same_outsider hu hz ha ax hy hw ew))

lemma divides (hu : 5 ≤ u) (T : Finset α) (ht : Closed C T) : u + 1 ∣ T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    obtain ⟨B, sub, size, hb⟩ := h.group hu ht hx
    have small : T \ B ⊂ T := by
      refine ssubset_iff_of_subset sdiff_subset |>.mpr ?_
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < B.card by omega)
      exact ⟨z, sub hz, fun hz' => (mem_sdiff.mp hz').2 hz⟩
    have rem : Closed C (T \ B) := by
      intro a ha b ba
      obtain ⟨at', ab⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨ht _ at' ba, fun bb => ab (hb _ bb (h.symm ba))⟩
    rw [← card_sdiff_add_card_eq_card sub, size]
    exact dvd_add (ih _ small rem) (dvd_refl _)

end LocalData

lemma necessary (h : Possible k n) :
    n = 2 * k + 4 ∨ ∃ r : ℕ, 0 < r ∧ r ∣ k ∧ n = 2 * k + 2 * r := by
  obtain ⟨pos, α, inst, dec, card, ⟨S⟩⟩ := h
  obtain ⟨t, ht⟩ := even_students S
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  have bound := card_le_univ (S.friends x)
  rw [S.degree] at bound
  let u := Fintype.card α - (2 * k + 1)
  by_cases small : u < 5
  · rcases show u = 1 ∨ u = 3 by omega with a | a
    · exact Or.inr ⟨1, by decide, one_dvd _, by omega⟩
    · exact Or.inl (by omega)
  have dvd : u + 1 ∣ n := by
    rw [← card, ← card_univ]
    exact (complement S).divides (by omega) univ (fun _ _ => subset_univ _)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, u + 1 = 2 * r := ⟨t - k, by omega⟩
  have e : n = 2 * k + 2 * r := by omega
  rw [hr, e] at dvd
  have d := (Nat.dvd_add_left (dvd_refl (2 * r))).mp dvd
  exact Or.inr ⟨r, by omega, (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp d, e⟩

/-- Within each block the only friends are the two members of each pair. -/
lemma blocks (r b : ℕ) (_hr : 0 < r) :
    ∃ C : (Fin b × Fin r × Bool) → Finset (Fin b × Fin r × Bool), LocalData C (2 * r - 1) := by
  let mate (x : Fin b × Fin r × Bool) := (x.1, x.2.1, !x.2.2)
  have inv : Function.Involutive mate := by intro x; simp [mate]
  let C (x : Fin b × Fin r × Bool) :=
    (({x.1} : Finset (Fin b)) ×ˢ (univ : Finset (Fin r × Bool))).erase (mate x)
  have mem (x y) : y ∈ C x ↔ y ≠ mate x ∧ y.1 = x.1 := by
    simp only [C, mem_erase, mem_product, mem_singleton, mem_univ, and_true]
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨i, j, d⟩
    rw [mem]
    cases d <;> simp [mate]
  · intro x y h
    obtain ⟨ne, e⟩ := (mem x y).mp h
    exact (mem y x).mpr ⟨fun h => ne (by rw [h, inv y]), e.symm⟩
  · intro x
    have h : mate x ∈ ({x.1} : Finset (Fin b)) ×ˢ (univ : Finset (Fin r × Bool)) :=
      mem_product.mpr ⟨mem_singleton.mpr rfl, mem_univ _⟩
    unfold C
    rw [card_erase_of_mem h]
    simp [Fintype.card_prod, Nat.mul_comm]
  · intro x y xy h
    have e := ((mem x y).mp h).2
    have eq : C y \ C x = {mate x} := by
      ext z
      rw [mem_sdiff, mem, mem, mem_singleton, e]
      constructor
      · rintro ⟨⟨_, hz⟩, no⟩
        exact by_contra fun ne => no ⟨ne, hz⟩
      · rintro rfl
        exact ⟨⟨inv.injective.ne xy, rfl⟩, fun u => u.1 rfl⟩
    rw [eq, card_singleton]

/-- A bipartite cycle of nonfriendships, alternating between the two colors. -/
lemma cycle (k : ℕ) :
    ∃ C : (Fin (k + 2) × Bool) → Finset (Fin (k + 2) × Bool), LocalData C 3 := by
  let across (x : Fin (k + 2) × Bool) := (x.1, !x.2)
  let step (x : Fin (k + 2) × Bool) :=
    (if x.2 then x.1 - 1 else x.1 + 1, !x.2)
  have aa : Function.Involutive across := by intro x; simp [across]
  have ss : Function.Involutive step := by
    rintro ⟨i, b⟩
    cases b <;> simp [step]
  let C (x : Fin (k + 2) × Bool) := ({x, across x, step x} : Finset _)
  have mem (x y) : y ∈ C x ↔ y = x ∨ y = across x ∨ y = step x := by simp [C]
  have color {x y} (h : y ∈ C x) (ne : x ≠ y) : y.2 = !x.2 := by
    rcases (mem x y).mp h with rfl | rfl | rfl
    · exact (ne rfl).elim
    · rfl
    · rfl
  have self (x) : x ∈ C x := (mem x x).mpr (Or.inl rfl)
  have sym {x y} (h : y ∈ C x) : x ∈ C y := by
    rw [mem] at h ⊢
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (aa _).symm)
    · exact Or.inr (Or.inr (ss _).symm)
  have size (x) : (C x).card = 3 := by
    rcases x with ⟨i, b⟩
    unfold C
    have up : i ≠ i + 1 := Ne.symm (by simp)
    have down : i ≠ i - 1 := Ne.symm (by simp)
    rw [card_insert_of_notMem, card_pair] <;> cases b <;> simp [across, step, up, down]
  refine ⟨C, ⟨self, fun h => sym h, size, ?_⟩⟩
  intro x y ne h
  have both : C x ∩ C y = {x, y} := by
    ext z
    rw [mem_inter, show z ∈ ({x, y} : Finset _) ↔ z = x ∨ z = y by simp]
    constructor
    · rintro ⟨hx, hy⟩
      by_cases u : z = x
      · exact Or.inl u
      by_cases v : z = y
      · exact Or.inr v
      have e := color hy (Ne.symm v)
      rw [color h ne, Bool.not_not, color hx (Ne.symm u)] at e
      cases c : x.2 <;> simp [c] at e
    · rintro (rfl | rfl)
      · exact ⟨self _, sym h⟩
      · exact ⟨h, self _⟩
  rw [card_sdiff, both, size, card_pair ne]

public theorem classification (k n : ℕ) : Possible k n ↔
    n = 2 * k + 4 ∨ ∃ r : ℕ, 0 < r ∧ r ∣ k ∧ n = 2 * k + 2 * r := by
  refine ⟨necessary, ?_⟩
  rintro (rfl | ⟨r, hr, ⟨q, rfl⟩, rfl⟩)
  · obtain ⟨C, h⟩ := cycle k
    apply realize h _ (by omega)
    simp [Fintype.card_prod]
    omega
  · obtain ⟨C, h⟩ := blocks r (q + 1) hr
    apply realize h _ (by omega)
    simp [Fintype.card_prod]
    ring

lemma divisors (r : ℕ) : r ∣ 1011 ↔ r = 1 ∨ r = 3 ∨ r = 337 ∨ r = 1011 := by
  have p : Nat.Prime 337 := by norm_num
  have q : Nat.Prime 3 := by decide
  constructor
  · rintro ⟨b, hb⟩
    have e : 337 * 3 = r * b := hb
    rcases p.dvd_mul.mp (show 337 ∣ r * b from e ▸ dvd_mul_right _ _) with d | d
    · obtain ⟨a, rfl⟩ := d
      rw [mul_assoc] at e
      have v : a ∣ 3 := ⟨b, Nat.eq_of_mul_eq_mul_left p.pos e⟩
      rcases (Nat.dvd_prime q).mp v with rfl | rfl <;> omega
    · obtain ⟨a, rfl⟩ := d
      rw [mul_left_comm] at e
      have v : r ∣ 3 := ⟨a, Nat.eq_of_mul_eq_mul_left p.pos e⟩
      rcases (Nat.dvd_prime q).mp v with rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide

public theorem solution (n : ℕ) : Possible 1011 n ↔
    n = 2024 ∨ n = 2026 ∨ n = 2028 ∨ n = 2696 ∨ n = 4044 := by
  rw [classification]
  constructor
  · rintro (e | ⟨r, _, d, e⟩)
    · omega
    · rw [divisors] at d
      omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨1, by decide, by decide, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨3, by decide, by decide, rfl⟩
    · exact Or.inr ⟨337, by decide, by decide, rfl⟩
    · exact Or.inr ⟨1011, by decide, by decide, rfl⟩

end Bariz.Turkey.TST2023.P2
