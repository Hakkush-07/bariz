module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.ByContra

/-!
# Turkey Team Selection Test 2019, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810277p12055840)

## Restatement

For $k\ge1$ let $R_{2k}=\{-k,\ldots,-1,1,\ldots,k\}$ and
$R_{2k+1}=R_{2k}\cup\{0\}$. Some pairs of marbles are joined by
a red or a white rope. Each marble receives one label from $R_n$.

A labeling is nice if the ends of every rope have different labels.
It is precise if the ends of every white rope have different labels
and the labels at the ends of every red rope have nonzero sum.

Given $n\ge3$, find the least $m$ such that every arrangement admitting
a nice labeling from $R_n$ admits a precise labeling from $R_m$.

## Solution

**Answer.** $2n-1$.

Replace the $n$ labels of a nice labeling by $0,1,\ldots,n-1$ in some
order. These are in $R_{2n-1}$, and two different nonnegative integers
cannot have sum zero.

Conversely, suppose $m<2n-1$. Arrange the marbles in $n$ rows and
$m^n+1$ columns. Join every two marbles in different rows by a white
rope if they are in the same column and a red rope otherwise.
Giving each row its own label gives a nice labeling.

In a precise labeling from $R_m$, two columns must be identical since
there are only $m^n$ possible columns. Within the first of these columns
the labels are all different. No two of them can be opposites either,
since one of the two can be replaced by its copy in the other column.
So we have $n$ different absolute values, whereas $R_m$ has at most
$n-1$. $\square$
-/

namespace Bariz.Turkey.TST2019.P6

/-- Zero belongs to the palette just when its size is odd. -/
@[expose] public def InR (n : ℕ) (x : ℤ) : Prop :=
  x.natAbs ≤ n / 2 ∧ (x = 0 → n % 2 = 1)

public inductive Color | red | white

variable {V : Type}

/-- A pair has no rope, a red rope or a white rope. -/
public structure Board (V : Type) where
  rope : V → V → Option Color
  symm : ∀ u v, rope u v = rope v u
  loopless : ∀ v, rope v v = none

@[expose] public def Nice (G : Board V) (n : ℕ) (f : V → ℤ) : Prop :=
  (∀ v, InR n (f v)) ∧ ∀ u v, G.rope u v ≠ none → f u ≠ f v

@[expose] public def Precise (G : Board V) (m : ℕ) (f : V → ℤ) : Prop :=
  (∀ v, InR m (f v)) ∧
  (∀ u v, G.rope u v = some .white → f u ≠ f v) ∧
  (∀ u v, G.rope u v = some .red → f u + f v ≠ 0)

@[expose] public def Works (n m : ℕ) : Prop :=
  2 ≤ m ∧ ∀ (V : Type) [Fintype V] (G : Board V),
    (∃ f, Nice G n f) → ∃ g, Precise G m g

/-- Index the available labels in increasing order, skipping zero for even n. -/
private def index {n : ℕ} {x : ℤ} (h : InR n x) : Fin n :=
  ⟨(x + (n / 2 : ℕ) - if n % 2 = 0 ∧ 0 < x then 1 else 0).toNat, by
    unfold InR at h
    split <;> omega⟩

private lemma index_inj {n : ℕ} {x y : ℤ} (hx : InR n x) (hy : InR n y)
    (eq : index hx = index hy) : x = y := by
  have e := congrArg Fin.val eq
  simp only [index] at e
  unfold InR at hx hy
  split_ifs at e <;> omega

private lemma upper (n : ℕ) (hn : 3 ≤ n) : Works n (2*n-1) := by
  refine ⟨by omega, ?_⟩
  rintro V _ G ⟨f, hf, nice⟩
  let g (v : V) : ℤ := (index (hf v)).val
  have diff (u v : V) (edge : G.rope u v ≠ none) : g u ≠ g v := by
    intro eq
    exact nice u v edge (index_inj (hf u) (hf v) (Fin.ext (Int.ofNat_inj.mp eq)))
  refine ⟨g, ?_, fun u v h => diff u v (by rw [h]; simp), ?_⟩
  · intro v
    have := (index (hf v)).isLt
    unfold InR g
    omega
  · intro u v h
    have ne := diff u v (by rw [h]; simp)
    unfold g at *
    omega

private def grid (n cols : ℕ) : Board (Fin n × Fin cols) where
  rope u v := if u.1 = v.1 then none else if u.2 = v.2 then some .white else some .red
  symm u v := by simp only [eq_comm]
  loopless v := by simp

private lemma byRows (n cols : ℕ) : ∃ f, Nice (grid n cols) n f := by
  let label (i : Fin n) : ℤ :=
    (i.val : ℤ) - (n / 2 : ℕ) + if n % 2 = 0 ∧ n / 2 ≤ i.val then 1 else 0
  refine ⟨fun p => label p.1, ?_, ?_⟩
  · intro p
    dsimp only [InR, label]
    split <;> omega
  · intro p q h
    have ne : p.1 ≠ q.1 := fun e => h (by simp [grid, e])
    dsimp only [label]
    split_ifs <;> omega

/-- If two columns agree, absolute values in either column are distinct. -/
private lemma columns {n cols m : ℕ} {f : Fin n × Fin cols → ℤ}
    (h : Precise (grid n cols) m f) {a b : Fin cols} (ne : a ≠ b)
    (eq : ∀ i, f (i, a) = f (i, b)) :
    Function.Injective (fun i => (f (i, a)).natAbs) := by
  intro i j same
  by_contra diff
  rcases Int.natAbs_eq_natAbs_iff.mp same with v | v
  · exact h.2.1 (i, a) (j, a) (by simp [grid, diff]) v
  · apply h.2.2 (i, a) (j, b) (by simp [grid, diff, ne])
    rw [v, eq j, neg_add_cancel]

private lemma lower {n m : ℕ} (h : Works n m) : 2*n-1 ≤ m := by
  by_contra! lt
  let C := Fintype.card (Fin n → Fin m) + 1
  obtain ⟨f, hf⟩ := h.2 _ (grid n C) (byRows n C)
  let col (j : Fin C) (i : Fin n) := index (hf.1 (i, j))
  have repeatCol : ∃ a b, a ≠ b ∧ col a = col b := by
    by_contra! bad
    have inj : Function.Injective col := fun a b e => by
      by_contra ne
      exact bad a b ne e
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at le
    unfold C at le
    omega
  obtain ⟨a, b, ne, same⟩ := repeatCol
  have inj := columns hf ne fun i => index_inj _ _ (congrFun same i)
  let pos (i : Fin n) := (f (i, a)).natAbs
  let rank (i : Fin n) : Fin (n-1) :=
    ⟨pos i - if m % 2 = 0 then 1 else 0, by
      have ok := hf.1 (i, a)
      unfold pos
      unfold InR at ok
      split <;> omega⟩
  have unique : Function.Injective rank := by
    intro i j e
    have eq := congrArg Fin.val e
    simp only [rank, pos] at eq
    have hi := hf.1 (i, a)
    have hj := hf.1 (j, a)
    unfold InR at hi hj
    apply inj
    change (f (i, a)).natAbs = (f (j, a)).natAbs
    split_ifs at eq <;> omega
  have le := Fintype.card_le_of_injective _ unique
  simp only [Fintype.card_fin] at le
  have := h.1
  omega

public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {m | Works n m} (2*n-1) :=
  ⟨upper n hn, fun _ h => lower h⟩

end Bariz.Turkey.TST2019.P6
