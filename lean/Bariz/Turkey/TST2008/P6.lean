module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.NatInt

/-!
# Turkey Team Selection Test 2008, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h197665p1087179)

## Restatement

There are $n>2$ voters and $m>2$ candidates. Each voter ranks all the
candidates in a strict order and votes for the top $k$, where $1\le k\le m$.
All candidates tied for the most votes are winners.

Call the rule monotone if every winner $a$ remains a winner whenever the
rankings change in such a way that each voter still ranks below $a$ every
candidate previously ranked below $a$.

Determine all $k$ for which the rule is monotone.

## Solution

**Answer.** $k>m(n-1)/n$, together with $(m,n,k)=(3,4,1)$.

A voter who supported $a$ cannot stop supporting $a$. If $nk>m(n-1)$,
some candidate receives all $n$ votes, so every winner keeps all $n$ votes.
In the exceptional case each winner has at least two votes out of four.
Keeping them is enough for at least a tie.

Suppose now that $nk\le m(n-1)$ and $k\ge2$. Each voter leaves out
$s=m-k$ candidates, and $ns\ge m$. List the candidates starting with $a$
and divide the list into consecutive blocks of size $s$, allowing a shorter
last block. Assign one block to each voter, using empty blocks if necessary.
Each voter leaves out the assigned block, filling any spare places in the
block with other candidates different from $a$. Thus everyone is left out
at least once and $a$ exactly once. So $a$ wins with $n-1$ votes.

Let the voters supporting $a$ rank $a$ first and the other voter rank $a$
last. Without changing these positions, we can make everyone support a
second candidate $b$, so $a$ loses.

Finally suppose $k=1$. Divide the voters into groups of size
$t=\lceil n/3\rceil$, with the last possibly smaller. For $n=4,m\ge4$
use $t=1$ instead. In each case we have at most $m$ groups and $2t<n$.
Give each group a different first choice, with $a$ first for the first
group and last for all others. Again $a$ wins. The other $n-t$ voters can
now all give their votes to $b$ while keeping $a$ last. $\square$
-/

namespace Bariz.Turkey.TST2008.P6

open Finset

public abbrev Votes (n m : ℕ) := Fin n → Finset (Fin m)

variable {n m k : ℕ}

@[expose] public def score (R : Votes n m) (x : Fin m) :=
  (univ.filter fun i => x ∈ R i).card

/-- Distinct numerical ranks, with every approved candidate ahead of every other one. -/
public structure Profile (R : Votes n m) (k : ℕ) (p : Fin n → Fin m → ℕ) : Prop where
  size : ∀ i, (R i).card = k
  strict : ∀ i, Function.Injective (p i)
  first : ∀ i x y, x ∈ R i → y ∉ R i → p i x < p i y

@[expose] public def Monotone (n m k : ℕ) : Prop :=
  ∀ (R T : Votes n m) p q, Profile R k p → Profile T k q →
    ∀ a, (∀ x, score R x ≤ score R a) →
    (∀ i x, p i a < p i x → q i a < q i x) → ∀ b, score T b ≤ score T a

private lemma keep {R T : Votes n m} {p q} (h : Profile R k p) (g : Profile T k q)
    {a} (up : ∀ i x, p i a < p i x → q i a < q i x) : score R a ≤ score T a := by
  apply card_le_card
  intro i hi
  have ha := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra no
  have sub : T i ⊆ R i := by
    intro x hx
    by_contra miss
    exact (g.first i x a hx no).not_ge (up i x (h.first i a x ha miss)).le
  exact no ((eq_of_subset_of_card_le sub (by rw [h.size, g.size])).symm ▸ ha)

private lemma average {R : Votes n m} {p} (h : Profile R k p)
    {a} (win : ∀ x, score R x ≤ score R a) : n * k ≤ m * score R a := by
  have b := sum_le_sum (s := univ) fun x _ => win x
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at b
  unfold score at b ⊢
  simp only [card_filter] at b
  rw [sum_comm] at b
  simpa only [← card_filter, filter_mem_eq_inter, univ_inter, h.size, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] using b

private lemma enough (h : m * (n - 1) < n * k ∨ (m = 3 ∧ n = 4 ∧ k = 1)) :
    Monotone n m k := by
  intro R T p q hp hq a win up b
  have lo := (average hp win).trans (Nat.mul_le_mul_left m (keep hp hq up))
  rcases h with big | ⟨rfl, rfl, rfl⟩
  · have st : n - 1 < score T a := Nat.lt_of_mul_lt_mul_left (big.trans_le lo)
    have ub : score T b ≤ n := by
      unfold score
      simpa using card_le_univ (univ.filter fun i => b ∈ T i)
    omega
  · by_cases e : a = b
    · exact e ▸ le_rfl
    have d : Disjoint (univ.filter fun i => a ∈ T i) (univ.filter fun i => b ∈ T i) := by
      apply disjoint_left.mpr
      intro i hi hj
      exact e (card_le_one_iff.mp (hq.size i).le (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have t := card_le_univ ((univ.filter fun i => a ∈ T i) ∪ (univ.filter fun i => b ∈ T i))
    rw [card_union_of_disjoint d, Fintype.card_fin] at t
    change score T a + score T b ≤ 4 at t
    omega

/-- Put a first on each ballot supporting a, last on every other ballot. -/
private def rank (R : Votes n m) (a : Fin m) (i : Fin n) (x : Fin m) :=
  if x = a then if a ∈ R i then 0 else 2 * m + 1
  else if x ∈ R i then x.val + 1 else m + x.val + 1

private lemma realize (R : Votes n m) (a : Fin m) (size : ∀ i, (R i).card = k) :
    Profile R k (rank R a) := by
  refine ⟨size, ?_, ?_⟩
  · intro i x y e
    unfold rank at e
    split_ifs at e <;> apply Fin.ext <;> omega
  · intro i x y hx hy
    unfold rank
    split_ifs <;> grind

private lemma test (h : Monotone n m k) (R T : Votes n m) (a b : Fin m)
    (r : ∀ i, (R i).card = k) (s : ∀ i, (T i).card = k)
    (win : ∀ x, score R x ≤ score R a) (fixed : ∀ i, a ∈ T i ↔ a ∈ R i) :
    score T b ≤ score R a := by
  have up (i x) : rank R a i a < rank R a i x → rank T a i a < rank T a i x := by
    unfold rank
    simp only [fixed i, ite_true]
    split_ifs <;> omega
  have eq : score T a = score R a := by simp only [score, fixed]
  exact (h R T _ _ (realize R a r) (realize T a s) a win up b).trans_eq eq

private lemma plurality (hm : 2 < m) (hn : 2 < n) (h : Monotone n m 1) :
    m = 3 ∧ n = 4 := by
  by_contra notEx
  let t := if n = 4 then 1 else (n + 2) / 3
  have tpos : 0 < t := by unfold t; split <;> omega
  have few : 2 * t < n := by unfold t; split <;> omega
  have room : n ≤ m * t := by
    by_cases eq : n = 4
    · simp only [t, eq, ite_true, mul_one]; omega
    · have h₁ := Nat.mul_le_mul_right t (show 3 ≤ m from hm)
      unfold t at h₁ ⊢
      rw [ite_eq_right eq] at h₁ ⊢
      omega
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let f : Fin n → Fin m := fun i =>
    ⟨i.val / t, (Nat.div_lt_iff_lt_mul tpos).mpr (i.isLt.trans_le room)⟩
  let R := fun i => ({f i} : Finset (Fin m))
  let T := fun i => ({if f i = a then a else b} : Finset (Fin m))
  have bound (x) : score R x ≤ t := by
    apply le_trans (card_le_card_of_injOn (fun i => i.val % t) (t := range t) ?_ ?_)
      (card_range _).le
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ tpos)
    · intro i hi j hj eq
      have same := (mem_singleton.mp (mem_filter.mp hi).2).symm.trans
        (mem_singleton.mp (mem_filter.mp hj).2)
      have q : i.val / t = j.val / t := congrArg Fin.val same
      change i.val % t = j.val % t at eq
      apply Fin.ext
      rw [← Nat.mod_add_div i.val t, eq, q, Nat.mod_add_div]
  have big : t ≤ score R a := by
    apply le_trans (card_range t).ge
    have sub : range t ⊆ (univ.filter fun i => a ∈ R i).image Fin.val := by
      intro i hi
      have lt := mem_range.mp hi
      have e : f ⟨i, by omega⟩ = a := Fin.ext (Nat.div_eq_of_lt lt)
      exact mem_image.mpr ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr e.symm⟩,
        rfl⟩
    exact (card_le_card sub).trans card_image_le
  have ab : a ≠ b := by simp [a, b]
  have le := test h R T a b (fun _ => card_singleton _) (fun _ => card_singleton _)
    (fun x => (bound x).trans big) (by intro i; simp [R, T, ab, eq_comm])
  have tot := card_filter_add_card_filter_not (s := univ) (fun i => a ∈ R i)
  have loss : (univ.filter fun i => a ∉ R i).card ≤ score T b := by
    apply card_le_card
    intro i hi
    have ne : f i ≠ a := fun eq => (mem_filter.mp hi).2 (mem_singleton.mpr eq.symm)
    exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr (ite_eq_right ne).symm⟩
  rw [card_univ, Fintype.card_fin] at tot
  have := bound a
  unfold score at *
  omega

private lemma more (hm : 2 < m) (hn : 2 < n) (hk : 2 ≤ k) (hkm : k ≤ m)
    (h : Monotone n m k) : m * (n - 1) < n * k := by
  by_contra! bad
  let s := m - k
  have cover : m ≤ n * s := by
    unfold s
    rw [Nat.mul_sub]
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm m n] at bad
    have := Nat.mul_le_mul_right m (show 1 ≤ n by omega)
    rw [one_mul] at this
    omega
  have sp : 0 < s := Nat.pos_of_mul_pos_left (show 0 < n * s by omega)
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  let owner (x : Fin m) : Fin n :=
    ⟨x.val / s, (Nat.div_lt_iff_lt_mul sp).mpr (x.isLt.trans_le cover)⟩
  let block (i : Fin n) := univ.filter (fun x => owner x = i)
  have veto (i : Fin n) :
      ∃ D : Finset (Fin m), block i ⊆ D ∧ D.card = s ∧ (a ∈ D ↔ owner a = i) := by
    let U := if owner a = i then univ else univ.erase a
    have sub : block i ⊆ U := by
      intro x hx
      unfold U
      split
      · exact mem_univ _
      · exact mem_erase.mpr ⟨by rintro rfl; exact ‹owner a ≠ i› (mem_filter.mp hx).2, mem_univ _⟩
    have small : (block i).card ≤ s := by
      apply le_trans (card_le_card_of_injOn (fun x => x.val % s) (t := range s) ?_ ?_)
        (card_range _).le
      · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ sp)
      · intro x hx y hy e
        have eq : x.val / s = y.val / s := congrArg Fin.val
          ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        change x.val % s = y.val % s at e
        apply Fin.ext
        rw [← Nat.mod_add_div x.val s, e, eq, Nat.mod_add_div]
    have large : s ≤ U.card := by
      unfold U s
      split <;> simp; omega
    obtain ⟨D, incl, limit, size⟩ := exists_subsuperset_card_eq sub small large
    refine ⟨D, incl, size, ?_, fun e => incl (mem_filter.mpr ⟨mem_univ _, e⟩)⟩
    intro ha
    by_contra no
    have := limit ha
    simp [U, no] at this
  choose D always sz eq using veto
  let R : Votes n m := fun i => (D i)ᶜ
  have r (i) : (R i).card = k := by
    rw [show R i = (D i)ᶜ from rfl, card_compl, Fintype.card_fin, sz]
    unfold s
    omega
  have scoreA : score R a = n - 1 := by
    have seats : (univ.filter fun i => a ∈ R i) = univ.erase (owner a) := by
      ext i
      simp [R, eq, eq_comm]
    unfold score
    rw [seats, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have win (x) : score R x ≤ score R a := by
    rw [scoreA]
    have sub : (univ.filter fun i => x ∈ R i) ⊆ univ.erase (owner x) := by
      intro i hi
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact mem_compl.mp (mem_filter.mp hi).2
        (always _ (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    unfold score
    simpa using card_le_card sub
  obtain ⟨yes, ys, _, yc⟩ := exists_subsuperset_card_eq (subset_univ ({a,b} : Finset (Fin m)))
    (show ({a,b} : Finset (Fin m)).card ≤ k by rw [card_pair ab]; exact hk)
    (by simpa using hkm)
  obtain ⟨no, ns, ne, nc⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨ab.symm, mem_univ b⟩))
    (show ({b} : Finset (Fin m)).card ≤ k by rw [card_singleton]; omega)
    (by simp; omega)
  let T := fun i => if a ∈ R i then yes else no
  have ts (i) : (T i).card = k := by unfold T; split <;> assumption
  have compatible (i) : a ∈ T i ↔ a ∈ R i := by
    unfold T
    split
    · exact iff_of_true (ys (mem_insert_self _ _)) (by assumption)
    · exact iff_of_false (fun he => notMem_erase _ _ (ne he)) (by assumption)
  have lands (i) : b ∈ T i := by
    unfold T
    split
    · exact ys (mem_insert_of_mem (mem_singleton_self _))
    · exact ns (mem_singleton_self _)
  have result := test h R T a b r ts win compatible
  rw [scoreA] at result
  simp only [score, lands, filter_true, card_univ, Fintype.card_fin] at result
  omega

public theorem solution (hm : 2 < m) (hn : 2 < n) (hk : 1 ≤ k) (hkm : k ≤ m) :
    Monotone n m k ↔ m * (n - 1) < n * k ∨ (m = 3 ∧ n = 4 ∧ k = 1) := by
  refine ⟨fun h => ?_, enough⟩
  rcases hk.eq_or_lt with rfl | gt
  · exact .inr ⟨(plurality hm hn h).1, (plurality hm hn h).2, rfl⟩
  · exact .inl (more hm hn gt hkm h)

end Bariz.Turkey.TST2008.P6
