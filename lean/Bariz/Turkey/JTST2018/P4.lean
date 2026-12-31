module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Turkey JBMO Team Selection Test 2018, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2043791p14472937)

## Restatement

There are $n\ge3$ boxes arranged in a circle. Choose any subset of the boxes,
possibly empty.
For each chosen box, put one ball in that box and one in each of its two neighbours.
How many different distributions of balls are possible? The balls are identical.

## Solution

**Answer.**
$$
\begin{cases}
2^n,&3\nmid n,\\
2^n-3\cdot 2^{n/3}+2,&3\mid n.
\end{cases}
$$

Represent a choice by a cyclic string of zeros and ones. The numbers of balls are
the sums of three consecutive entries. If two choices give the same distribution,
write $d_i$ for the difference of their entries at position $i$. Then
$$
d_i+d_{i+1}+d_{i+2}=0,
$$
so subtracting consecutive equations gives $d_i=d_{i+3}$. If $3\nmid n$,
stepping by three visits every position. All differences are then equal, hence zero.

Now let $n=3k$. Write the string in $k$ rows of three entries. The differences are
constant down each column. Unless the choices coincide, these constants must
be $1,-1,0$ in some order. Thus one choice is obtained from the other by exchanging
an all-one column with an all-zero column. Conversely, such an exchange preserves
every sum of three consecutive entries.

Keep only choices in which every all-zero column precedes every all-one column.
Each distribution has exactly one such representative. Indeed, we can sort the
constant columns, and any two different representatives of the same distribution
would have these two columns in opposite orders.

For each of the three pairs of columns, $2^k$ choices have the earlier column
all ones and the later one all zeros. Only the two arrays whose rows are all
$100$ or all $110$ have been counted twice, and none three times. Thus we discard
$3\cdot2^k-2$ of the $2^n$ choices. $\square$
-/

namespace Bariz.Turkey.JTST2018.P4

open Finset

public abbrev Choice (n : ℕ) := Fin n → Fin 2

variable {n : ℕ} [NeZero n]

@[expose] public def bit (x : Choice n) (t : ℕ) : ℕ :=
  (x ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩).val

/-- Record the contents of box t+1, with cyclic indexing. -/
@[expose] public def distribution (x : Choice n) (t : ℕ) : ℕ :=
  bit x t + bit x (t + 1) + bit x (t + 2)

private lemma at_index (x : Choice n) (i : Fin n) : bit x i.val = (x i).val := by
  simp [bit, Nat.mod_eq_of_lt i.isLt]

private lemma small (x : Choice n) (t : ℕ) : bit x t ≤ 1 :=
  Nat.le_of_lt_succ (x _).isLt

private lemma ext_bits {x y : Choice n} (h : ∀ t, bit x t = bit y t) : x = y := by
  funext i
  apply Fin.ext
  simpa only [at_index] using h i.val

private def d (x y : Choice n) (t : ℕ) : ℤ := (bit x t : ℤ) - bit y t

private lemma period {x y : Choice n} (h : distribution x = distribution y) (t : ℕ) :
    d x y t = d x y (t % 3) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases lt : t < 3
    · rw [Nat.mod_eq_of_lt lt]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ t by omega)
    have a := congrFun h s
    have b := congrFun h (s + 1)
    simp only [distribution, Nat.add_assoc, Nat.reduceAdd] at a b
    rw [show (3 + s) % 3 = s % 3 by omega, ← ih s (by omega)]
    rw [show 3 + s = s + 3 by omega]
    unfold d
    omega

private lemma zero_sum {x y : Choice n} (h : distribution x = distribution y) :
    d x y 0 + d x y 1 + d x y 2 = 0 := by
  have a := congrFun h 0
  simp only [distribution, Nat.zero_add] at a
  unfold d
  omega

private lemma equal {x y : Choice n} (h : distribution x = distribution y)
    (h0 : d x y 0 = 0) (h1 : d x y 1 = 0) (h2 : d x y 2 = 0) : x = y := by
  apply ext_bits
  intro t
  have hz : d x y t = 0 := by
    rw [period h t]
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with e | e | e <;>
      rw [e] <;> assumption
  unfold d at hz
  omega

private lemma injective (hn : ¬3 ∣ n) : Function.Injective (distribution (n := n)) := by
  intro x y h
  have p (i : ℕ) : d x y i = d x y ((i + n) % 3) := by
    rw [← period h (i + n)]
    simp [d, bit]
  have a := p 0
  have b := p 1
  have s := zero_sum h
  rcases (show (0 + n) % 3 = 1 ∧ (1 + n) % 3 = 2 ∨
      (0 + n) % 3 = 2 ∧ (1 + n) % 3 = 0 by omega) with ⟨u, v⟩ | ⟨u, v⟩ <;>
    rw [u] at a <;> rw [v] at b <;> apply equal h <;> omega

/-- A constant column and an inversion of two constant columns. -/
private def Col (x : Choice n) (i v : ℕ) : Prop := ∀ t, t % 3 = i → bit x t = v

private def InvPair (x : Choice n) (i j : ℕ) : Prop := Col x i 1 ∧ Col x j 0

private def Bad (x : Choice n) : Prop := InvPair x 0 1 ∨ InvPair x 0 2 ∨ InvPair x 1 2

private lemma forced {x y : Choice n} (h : distribution x = distribution y)
    (i j : ℕ) (hi : d x y i = 1) (hj : d x y j = -1) : InvPair x i j ∧ InvPair y j i := by
  have f (t : ℕ) (ht : t % 3 = i) : bit x t = 1 ∧ bit y t = 0 := by
    have e : d x y t = 1 := by rw [period h, ht, hi]
    unfold d at e
    have := small x t
    omega
  have g (t : ℕ) (ht : t % 3 = j) : bit x t = 0 ∧ bit y t = 1 := by
    have e : d x y t = -1 := by rw [period h, ht, hj]
    unfold d at e
    have := small y t
    omega
  exact ⟨⟨fun t ht => (f t ht).1, fun t ht => (g t ht).1⟩,
    fun t ht => (g t ht).2, fun t ht => (f t ht).2⟩

private lemma canonical {x y : Choice n} (hx : ¬Bad x) (hy : ¬Bad y)
    (h : distribution x = distribution y) : x = y := by
  have bound (i : ℕ) : -1 ≤ d x y i ∧ d x y i ≤ 1 := by
    have a := small x i
    have b := small y i
    unfold d
    omega
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have s := zero_sum h
  have absent (i j : ℕ) (p : ∀ z : Choice n, InvPair z i j → Bad z) :
      ¬(d x y i = 1 ∧ d x y j = -1) ∧ ¬(d x y j = 1 ∧ d x y i = -1) :=
    ⟨fun e => hx (p x (forced h i j e.1 e.2).1), fun e => hy (p y (forced h j i e.1 e.2).2)⟩
  have p := absent 0 1 fun _ => Or.inl
  have q := absent 0 2 fun _ e => Or.inr (Or.inl e)
  have r := absent 1 2 fun _ e => Or.inr (Or.inr e)
  apply equal h <;> omega

private def priority (x : Choice n) := 2 * bit x 0 + bit x 1

private def move (x : Choice n) (i j : ℕ) : Choice n := fun t =>
  if t.val % 3 = i then 0 else if t.val % 3 = j then 1 else x t

private def marker (i t : ℕ) := if t % 3 = i then 1 else 0

private lemma once (i t : ℕ) (hi : i < 3) :
    marker i t + marker i (t + 1) + marker i (t + 2) = 1 := by
  unfold marker
  split_ifs <;> omega

private lemma improve (hn : 3 ∣ n) {x : Choice n} {i j : ℕ} (hij : i < j) (hj : j < 3)
    (h : InvPair x i j) : distribution (move x i j) = distribution x ∧
      priority (move x i j) < priority x := by
  have at_t (t : ℕ) :
      bit (move x i j) t + marker i t = bit x t + marker j t := by
    unfold marker
    simp only [bit, move, Nat.mod_mod_of_dvd t hn]
    by_cases a : t % 3 = i
    · have e := h.1 t a
      unfold bit at e
      simp [a, hij.ne, e]
    by_cases b : t % 3 = j
    · have e := h.2 t b
      unfold bit at e
      simp [b, hij.ne', e]
    simp [a, b]
  constructor
  · funext t
    have a := at_t t
    have b := at_t (t + 1)
    have c := at_t (t + 2)
    have d := once i t (by omega)
    have e := once j t hj
    unfold distribution
    omega
  · have a := at_t 0
    have b := at_t 1
    unfold marker at a b
    unfold priority
    split_ifs at a b <;> omega

private lemma representatives (hn : 3 ∣ n) :
    Nat.card (Set.range (distribution (n := n))) = Nat.card {x : Choice n // ¬Bad x} := by
  classical
  let f (x : {x : Choice n // ¬Bad x}) := distribution x.val
  have same : Set.range (distribution (n := n)) = Set.range f := by
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, least⟩ :=
        (univ.filter fun y => distribution y = distribution x).exists_min_image priority
          ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have eq := (mem_filter.mp hy).2
      have good (i j : ℕ) (hij : i < j) (hj : j < 3) : ¬InvPair y i j := by
        intro h
        have p := improve hn hij hj h
        exact p.2.not_ge (least _ (mem_filter.mpr ⟨mem_univ _, p.1.trans eq⟩))
      have h : ¬Bad y := by
        rintro (a | a | a)
        · exact good 0 1 (by decide) (by decide) a
        · exact good 0 2 (by decide) (by decide) a
        · exact good 1 2 (by decide) (by decide) a
      exact ⟨⟨y, h⟩, eq⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
  rw [same]
  exact Nat.card_range_of_injective (f := f) (fun x y h => Subtype.ext (canonical x.2 y.2 h))

/-- Fix two columns and fill the remaining one with the given string. -/
private def fill (n i j : ℕ) (w : Choice (n / 3)) (t : Fin n) : Fin 2 :=
  if t.val % 3 = i then 1 else if t.val % 3 = j then 0
  else if h : t.val / 3 < n / 3 then w ⟨t.val / 3, h⟩ else 0

private lemma fill_pair (hn : 3 ∣ n) {i j : ℕ} (ne : i ≠ j) (w : Choice (n / 3)) :
    InvPair (fill n i j w) i j := by
  constructor
  · intro t h
    simp [bit, fill, Nat.mod_mod_of_dvd _ hn, h]
  · intro t h
    simp [bit, fill, Nat.mod_mod_of_dvd _ hn, h, ne.symm]

private noncomputable def pairs (n : ℕ) [NeZero n] (i j : ℕ) : Finset (Choice n) := by
  classical
  exact univ.filter fun x => InvPair x i j

private lemma pair_iff (x : Choice n) (i j : ℕ) :
    x ∈ pairs n i j ↔ InvPair x i j := by
  classical
  simp [pairs]

private lemma pair_count (hn : 3 ∣ n) (i j k : ℕ) (ne : i ≠ j) (hk : k < 3)
    (ki : k ≠ i) (kj : k ≠ j) (cover : ∀ r : ℕ, r < 3 → r = i ∨ r = j ∨ r = k) :
    (pairs n i j).card = 2 ^ (n / 3) := by
  let idx (u : Fin (n / 3)) : Fin n := ⟨3 * u.val + k, by omega⟩
  let read (x : Choice n) (u : Fin (n / 3)) := x (idx u)
  have left (w : Choice (n / 3)) : read (fill n i j w) = w := by
    funext u
    have h : (idx u).val % 3 = k := by dsimp [idx]; omega
    have d : (idx u).val / 3 = u.val := by dsimp [idx]; omega
    simp [read, fill, h, ki, kj, d, u.isLt]
  have right (x : Choice n) (h : InvPair x i j) : fill n i j (read x) = x := by
    funext t
    have lt : t.val / 3 < n / 3 := by omega
    unfold fill
    split
    · rename_i e
      apply Fin.ext
      simpa only [at_index, Fin.val_one] using (h.1 t.val e).symm
    split
    · rename_i _ e
      apply Fin.ext
      simpa only [at_index, Fin.val_zero] using (h.2 t.val e).symm
    apply congrArg x
    apply Fin.ext
    have := cover (t.val % 3) (by omega)
    dsimp [idx]
    omega
  calc
    _ = (univ : Finset (Choice (n / 3))).card := by
      symm
      apply card_bij (fun w _ => fill n i j w)
      · exact fun w _ => (pair_iff ..).mpr (fill_pair hn ne w)
      · exact fun a _ b _ eq => (left a).symm.trans ((congrArg read eq).trans (left b))
      · exact fun x hx => ⟨read x, mem_univ _, right x ((pair_iff ..).mp hx)⟩
    _ = _ := by simp [Choice]

private lemma overlap (hn : 3 ∣ n) :
    ((pairs n 0 1 ∪ pairs n 1 2) ∩ pairs n 0 2).card = 2 := by
  let w (b : Fin 2) : Choice n := fill n 0 2 (fun _ => b)
  have mid (b : Fin 2) : Col (w b) 1 b.val := by
    intro t ht
    have small : t % n / 3 < n / 3 := by
      have := Nat.mod_lt t (NeZero.pos n)
      omega
    simp [bit, w, fill, Nat.mod_mod_of_dvd _ hn, ht, small]
  have ends (b : Fin 2) : InvPair (w b) 0 2 := fill_pair hn (by decide) _
  have same (x : Choice n) (b : Fin 2) (e : InvPair x 0 2) (m : Col x 1 b.val) : w b = x := by
    apply ext_bits
    intro t
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h | h | h
    · rw [(ends b).1 t h, e.1 t h]
    · rw [mid b t h, m t h]
    · rw [(ends b).2 t h, e.2 t h]
  suffices (pairs n 0 1 ∪ pairs n 1 2) ∩ pairs n 0 2 = {w 0, w 1} by
    have ne : w 0 ≠ w 1 := by
      intro h
      have a := mid 0 1 rfl
      rw [h, mid 1 1 rfl] at a
      contradiction
    simp [this, ne]
  ext x
  simp only [mem_inter, mem_union, pair_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a | a, e⟩
    · exact Or.inl (same x 0 e a.2).symm
    · exact Or.inr (same x 1 e a.1).symm
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨(ends 0).1, mid 0⟩, ends 0⟩
    · exact ⟨Or.inr ⟨mid 1, (ends 1).2⟩, ends 1⟩

private lemma discarded (hn : 3 ∣ n) :
    Nat.card {x : Choice n // ¬Bad x} = 2 ^ n + 2 - 3 * 2 ^ (n / 3) := by
  classical
  have eq : (univ.filter fun x : Choice n => Bad x) =
      (pairs n 0 1 ∪ pairs n 1 2) ∪ pairs n 0 2 := by
    apply Finset.ext
    intro x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, mem_union, pair_iff, Bad]
    tauto
  have dis : Disjoint (pairs n 0 1) (pairs n 1 2) := by
    apply disjoint_left.mpr
    intro x hx hy
    have a := ((pair_iff ..).mp hx).2 1 rfl
    have b := ((pair_iff ..).mp hy).1 1 rfl
    omega
  have a := pair_count hn 0 1 2 (by decide) (by decide) (by decide) (by decide) (by omega)
  have b := pair_count hn 1 2 0 (by decide) (by decide) (by decide) (by decide) (by omega)
  have c := pair_count hn 0 2 1 (by decide) (by decide) (by decide) (by decide) (by omega)
  have u := card_union_add_card_inter (pairs n 0 1 ∪ pairs n 1 2) (pairs n 0 2)
  rw [overlap hn, card_union_of_disjoint dis, a, b, c] at u
  have count := card_filter_add_card_filter_not (s := univ) (Bad (n := n))
  rw [eq, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at count
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

public theorem solution (n : ℕ) [NeZero n] (_hn : 3 ≤ n) :
    Nat.card (Set.range (distribution (n := n))) =
      if 3 ∣ n then 2 ^ n + 2 - 3 * 2 ^ (n / 3) else 2 ^ n := by
  split
  · rename_i h
    rw [representatives h, discarded h]
  · rename_i h
    rw [Nat.card_range_of_injective (injective h), Nat.card_fun, Nat.card_fin, Nat.card_fin]

end Bariz.Turkey.JTST2018.P4
