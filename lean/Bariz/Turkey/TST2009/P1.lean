module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2009, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h269246p1459061)

## Restatement

Find all functions $f:\mathbb Q_{>0}\to\mathbb Z$ satisfying
$$
f(1/x)=f(x),\qquad (x+1)f(x-1)=xf(x)
$$
for every rational $x>1$.

## Solution

**Answer.** $f(m/n)=c(m+n)$ for coprime positive integers $m,n$,
where $c$ is any integer.

Setting $x=2$ gives $3f(1)=2f(2)$, so $f(1)=2c$ for some integer $c$.
For a reduced fraction $m/n$ with $m>n$ we have
$$
\frac{f(m/n)}{m+n}=\frac{f((m-n)/n)}m.
$$
Thus the ratio on the left is unchanged when we subtract the denominator
from the numerator. It is also unchanged when we interchange the two,
so the Euclidean algorithm reduces it to $f(1)/2=c$.

Conversely, for $m>n$ the fractions $m/n$, $n/m$ and $(m-n)/n$ are all
reduced if any one is, and substitution verifies both equations. $\square$
-/

namespace Bariz.Turkey.TST2009.P1

private lemma euclid (P : ℕ → ℕ → Prop) (base : P 1 1)
    (flip : ∀ m n, 0 < m → 0 < n → P m n → P n m)
    (step : ∀ m n, 0 < m → 0 < n → P m n → P (m + n) n)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n) : P m n := by
  induction h : m + n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    rcases lt_trichotomy m n with lt | eq | gt
    · have a := ih (n - m + m) (by omega) _ _ (by omega) hm
        ((Nat.coprime_sub_self_left lt.le).mpr co.symm) rfl
      have b := step _ _ (by omega) hm a
      rw [Nat.sub_add_cancel lt.le] at b
      exact flip _ _ hn hm b
    · subst m
      rw [Nat.coprime_self] at co
      simpa only [co] using base
    · have a := ih (m - n + n) (by omega) _ _ (by omega) hn
        ((Nat.coprime_sub_self_left gt.le).mpr co) rfl
      have b := step _ _ (by omega) hn a
      rwa [Nat.sub_add_cancel gt.le] at b

private lemma reduced {x : ℚ} (hx : 0 < x) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ x = (m : ℚ) / n := by
  have pos := Rat.num_pos.mpr hx
  refine ⟨x.num.natAbs, x.den, by omega, x.den_pos, x.reduced, ?_⟩
  have eq : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, show (x.num.natAbs : ℤ) = x.num by omega]
  rw [eq, Rat.num_div_den]

private lemma components {m n : ℕ} (hn : 0 < n) (co : Nat.Coprime m n) :
    ((m : ℚ) / n).num = (m : ℤ) ∧ (((m : ℚ) / n).den : ℤ) = n := by
  have pos : 0 < (n : ℤ) := by exact_mod_cast hn
  have cop : Nat.Coprime (m : ℤ).natAbs (n : ℤ).natAbs := co
  simpa using And.intro (Rat.num_div_eq_of_coprime pos cop) (Rat.den_div_eq_of_coprime pos cop)

@[expose] public def Good (f : ℚ → ℤ) : Prop :=
  ∀ x : ℚ, 1 < x → f (1 / x) = f x ∧ (x + 1) * f (x - 1) = x * f x

@[expose] public def Formula (f : ℚ → ℤ) (c : ℤ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m / (n : ℚ)) = c * (m + n)

private lemma flip {f : ℚ → ℤ} (hf : Good f) (x : ℚ) (hx : 0 < x) :
    f (1 / x) = f x := by
  rcases lt_trichotomy x 1 with lt | rfl | gt
  · have h := (hf (1 / x) ((one_lt_div hx).mpr lt)).1
    simpa using h.symm
  · simp
  · exact (hf x gt).1

public theorem solution (f : ℚ → ℤ) : Good f ↔ ∃ c : ℤ, Formula f c := by
  constructor
  · intro hf
    have two := (hf 2 (by norm_num)).2
    norm_num at two
    have eq : (3 : ℤ) * f 1 = 2 * f 2 := by exact_mod_cast two
    obtain ⟨c, hc⟩ : ∃ c : ℤ, f 1 = 2 * c := ⟨f 2 - f 1, by omega⟩
    refine ⟨c, ?_⟩
    apply euclid
    · norm_num
      omega
    · intro m n hm hn h
      rw [show (n : ℚ) / m = 1 / ((m : ℚ) / n) by field_simp,
        flip hf _ (by positivity), h, add_comm]
    · intro m n hm hn h
      let x := ((m + n : ℕ) : ℚ) / n
      have gt : 1 < x := by
        unfold x
        rw [one_lt_div (by positivity), Nat.cast_add]
        exact lt_add_of_pos_left _ (by positivity)
      have step := (hf x gt).2
      have rel : x - 1 = m / (n : ℚ) := by unfold x; push_cast; field_simp; ring
      rw [rel, h] at step
      apply Int.cast_injective (α := ℚ)
      apply mul_left_cancel₀ (show x ≠ 0 by linarith)
      rw [← step]
      unfold x
      push_cast
      field_simp
  · rintro ⟨c, form⟩ x hx
    obtain ⟨m, n, hm, hn, co, rfl⟩ := reduced (show 0 < x by linarith)
    have lt : n < m := by exact_mod_cast (one_lt_div (by positivity)).mp hx
    have sub : m / (n : ℚ) - 1 = ((m - n : ℕ) : ℚ) / n := by
      rw [Nat.cast_sub lt.le]
      field_simp
    rw [sub, show 1 / ((m : ℚ) / n) = n / (m : ℚ) by field_simp,
      form m n hm hn co, form n m hn hm co.symm,
      form (m - n) n (by omega) hn ((Nat.coprime_sub_self_left lt.le).mpr co)]
    constructor
    · rw [add_comm]
    · rw [Nat.cast_sub lt.le]
      push_cast
      field_simp
      ring

public theorem examples (c : ℤ) : Good (fun x => c * (x.num + x.den)) := by
  refine (solution _).mpr ⟨c, ?_⟩
  intro m n _ hn co
  obtain ⟨a, b⟩ := components hn co
  simp only [a, b]

end Bariz.Turkey.TST2009.P1
