module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi

/-!
# Turkey JBMO Team Selection Test 2012, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481629p2697903)

## Restatement

In how many ways can we partition $\{1,2,\ldots,2012\}$ into two sets so
that no two distinct numbers in the same set have a sum that is a power of $2$?

## Solution

**Answer.** $1024$.

Colour the numbers in increasing order. To count each partition once, give
$1$ the first colour. When we come to $m$, an earlier number $i$ forces
the opposite colour precisely when $i+m$ is a power of $2$. Such a power
must lie strictly between $m$ and $2m$.

If $m$ is a power of $2$ there is no such number. Otherwise, writing
$2^k<m<2^{k+1}$, the only possibility is $i=2^{k+1}-m$. Thus each power
of $2$ after $1$ gives two choices, and all other colours are forced.
The numbers $1$ and $3$ have different colours, so both sets are nonempty.

Since $2^{10}\le2012<2^{11}$, the answer is $2^{10}=1024$.
If the two sets were ordered, the count would be $2048$. $\square$

## Formalization

A colouring is extended by the value false outside the interval.
For unordered partitions, the colour of $1$ is fixed to be false.
-/

namespace Bariz.Turkey.JTST2012.P2

public abbrev Ordered (n : ℕ) :=
  {f : ℕ → Bool // (∀ m, m = 0 ∨ n < m → f m = false) ∧
    ∀ i m k : ℕ, 0 < i → i < m → m ≤ n → i + m = 2 ^ k → f i ≠ f m}

public abbrev Partitions (n : ℕ) := {f : Ordered n // f.val 1 = false}

private def partner (m : ℕ) := 2 ^ (Nat.log 2 m + 1) - m

private lemma earlier {m : ℕ} (h : 2 ^ Nat.log 2 m < m) :
    0 < partner m ∧ partner m < m ∧ partner m + m = 2 ^ (Nat.log 2 m + 1) := by
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  unfold partner
  rw [pow_succ] at hi
  rw [pow_succ]
  omega

private lemma only_partner {i m k : ℕ} (hi : 0 < i) (him : i < m) (eq : i + m = 2 ^ k) :
    2 ^ Nat.log 2 m < m ∧ i = partner m := by
  have lo : Nat.log 2 m < k := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have up : 2 ^ k < 2 ^ (Nat.log 2 m + 2) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [pow_succ]
    omega
  have he : k = Nat.log 2 m + 1 := by
    have h := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp up
    omega
  unfold partner
  rw [he, pow_succ] at eq
  rw [pow_succ]
  omega

private def colour (g : ℕ → Bool) (m : ℕ) : Bool :=
  if _h : 2 ^ Nat.log 2 m < m then !(colour g (partner m)) else g (Nat.log 2 m)
termination_by m
decreasing_by exact (earlier _h).2.1

private lemma at_power (g : ℕ → Bool) (k : ℕ) : colour g (2 ^ k) = g k := by
  rw [colour, Nat.log_pow (by decide : 1 < 2)]
  simp

private def extend (n : ℕ) (g : ℕ → Bool) : Ordered n := by
  refine ⟨fun m => if m = 0 ∨ n < m then false else colour g m, ?_, ?_⟩
  · intro m h
    exact ite_eq_left h
  · intro i m k hi him hmn e
    obtain ⟨lt, rfl⟩ := only_partner hi him e
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), colour.eq_def g m, dite_eq_left lt]
    simp

variable {n : ℕ}

private def read (f : Ordered n) : Bool × (Fin (Nat.log 2 n) → Bool) :=
  (f.val 1, fun i => f.val (2 ^ (i.val + 1)))

private lemma unique : Function.Injective (read (n := n)) := by
  intro f g eq
  apply Subtype.ext
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases out : m = 0 ∨ n < m
    · rw [f.property.1 m out, g.property.1 m out]
    rcases (Nat.pow_log_le_self 2 (show m ≠ 0 by omega)).eq_or_lt with he | lt
    · rw [← he]
      have hm := Nat.log_mono_right (b := 2) (show m ≤ n by omega)
      cases h : Nat.log 2 m with
      | zero => exact congrArg Prod.fst eq
      | succ k => exact congrArg (fun v => v.2 ⟨k, by omega⟩) eq
    · obtain ⟨hpos, hlt, hp⟩ := earlier lt
      have hf := f.property.2 _ _ _ hpos hlt (by omega) hp
      have hg := g.property.2 _ _ _ hpos hlt (by omega) hp
      rw [ih _ hlt] at hf
      exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ hf hg

private lemma exists_colouring (hn : 0 < n) : Function.Surjective (read (n := n)) := by
  rintro ⟨b, f⟩
  let g : ℕ → Bool
    | 0 => b
    | k + 1 => if h : k < Nat.log 2 n then f ⟨k, h⟩ else false
  refine ⟨extend n g, Prod.ext ?_ ?_⟩
  · change (if 1 = 0 ∨ n < 1 then false else colour g 1) = b
    rw [ite_eq_right (by omega)]
    exact at_power g 0
  · funext i
    have ne := Nat.pow_le_of_le_log hn.ne' (Nat.succ_le_of_lt i.isLt)
    have hp : 0 < 2 ^ (i.val + 1) := Nat.pow_pos (by decide)
    simp only [read, extend, ite_eq_right (show ¬ (2 ^ (i.val + 1) = 0 ∨
      n < 2 ^ (i.val + 1)) by omega), at_power, g, dite_eq_left i.isLt]

public theorem counts (hn : 0 < n) :
    Nat.card (Partitions n) = 2 ^ Nat.log 2 n ∧
    Nat.card (Ordered n) = 2 ^ (Nat.log 2 n + 1) := by
  have bij : Function.Bijective (read (n := n)) := ⟨unique, exists_colouring hn⟩
  have fixed : Function.Bijective (fun p : Partitions n => (read p.val).2) := by
    constructor
    · intro x y eq
      exact Subtype.ext (bij.1 (Prod.ext (x.property.trans y.property.symm) eq))
    · intro f
      obtain ⟨p, hp⟩ := bij.2 (false, f)
      exact ⟨⟨p, congrArg Prod.fst hp⟩, congrArg Prod.snd hp⟩
  constructor
  · rw [Nat.card_congr (Equiv.ofBijective _ fixed), Nat.card_fun, Nat.card_fin]
    simp [Nat.card_eq_fintype_card]
  · rw [Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.card_fun, Nat.card_fin,
      pow_succ']
    simp [Nat.card_eq_fintype_card]

public theorem solution : Nat.card (Partitions 2012) = 1024 ∧ Nat.card (Ordered 2012) = 2048 := by
  have h : Nat.log 2 2012 = 10 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  simpa [h] using counts (n := 2012) (by decide)

end Bariz.Turkey.JTST2012.P2
