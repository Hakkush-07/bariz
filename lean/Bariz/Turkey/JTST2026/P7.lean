module

public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Turkey JBMO Team Selection Test 2026, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822396p37946475)

## Restatement

A set of $n$ integers is beautiful if its elements have pairwise distinct
residues modulo $n$. Find all positive integers $n$ for which there exist
integers $a_1,\ldots,a_n$ such that both $\{a_1,\ldots,a_n\}$ and
$\{a_1,2a_2,\ldots,na_n\}$ are beautiful.

## Solution

**Answer.** $n=1,2$.

Work modulo $n$, with index zero representing $n$. Both $a(i)$ and $ia(i)$
are permutations. In particular $a(0)=0$, since the product vanishes at zero and also
wherever $a(i)=0$.

Write $n=mp$ for a prime $p$. The $p$ multiples of $m$ map into themselves
under $i\mapsto ia(i)$, hence onto themselves. Also, if $a(i)$ is a multiple
of $m$, then so is $ia(i)$ and thus $i$. Therefore $a$ permutes these
multiples as well. If $p\mid m$, all their products vanish modulo $n$,
which is impossible.

Write $f(j)=a(mj)\bmod p$. Since $p\nmid m$, reducing the multiples of $m$
modulo $p$ gives all residues, so $f$ is a permutation. Dividing the products
$mj a(mj)$ by $m$ shows that $jf(j)$ is another permutation modulo $p$.
Both fix zero. Taking products over the nonzero residues and using Wilson's
theorem gives $-1=(-1)^2$ modulo $p$, forcing $p=2$.

Thus every prime divisor is $2$ and occurs only once. Both $n=1$ and $n=2$
work with $a_i=i$, since $i^2\equiv i\pmod n$ in these cases. $\square$
-/

open Function Finset

namespace Bariz.Turkey.JTST2026.P7

variable {m n p : ℕ}

/-- Index the entries by their residues. Index zero stands for the last entry. -/
@[expose] public def label (i : ZMod n) : ℤ := if i = 0 then n else i.val

@[expose] public def Beautiful (a : ZMod n → ℤ) : Prop :=
  Injective fun i => (a i : ZMod n)

/-- A permutation of the nonzero residues preserves their product. -/
lemma product [Fact p.Prime] (f : ZMod p → ZMod p) (inj : Injective f)
    (ne : ∀ x, x ≠ 0 → f x ≠ 0) :
    ∏ u : (ZMod p)ˣ, f u = -1 := by
  let g (u : (ZMod p)ˣ) := Units.mk0 (f u) (ne u u.ne_zero)
  have gi : Injective g := fun _ _ h => Units.ext (inj (congrArg Units.val h))
  let e := Equiv.ofBijective g ⟨gi, Finite.injective_iff_surjective.mp gi⟩
  change ∏ u, Units.coeHom (ZMod p) (e u) = (-1 : ZMod p)
  rw [e.prod_comp (Units.coeHom (ZMod p)), ← map_prod,
    FiniteField.prod_univ_units_id_eq_neg_one]
  rfl

/-- For prime modulus, multiplying the two permutations gives -1 = (-1)². -/
lemma prime_case [Fact p.Prime] (f : ZMod p → ZMod p) (hf : Injective f)
    (hg : Injective fun i => i * f i) : p = 2 := by
  have gn (x : ZMod p) (hx : x ≠ 0) : x * f x ≠ 0 :=
    fun e => hx (hg (e.trans (zero_mul (f 0)).symm))
  have fn (x : ZMod p) (hx : x ≠ 0) := right_ne_zero_of_mul (gn x hx)
  have eq := product (fun i => i * f i) hg gn
  rw [prod_mul_distrib, product f hf fn, show (∏ u : (ZMod p)ˣ, (u : ZMod p)) = -1 from
    product id injective_id (fun _ h => h), neg_mul_neg, one_mul] at eq
  have two : (2 : ZMod p) = 0 := by rw [one_add_one_eq_two.symm, ← sub_neg_eq_add, ← eq, sub_self]
  have dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using two)
  have hp : p.Prime := Fact.out
  exact ((Nat.dvd_prime Nat.prime_two).mp dvd).resolve_left hp.ne_one

/-- The p residues 0,m,...,(p-1)m inside the residues modulo mp. -/
def embed (m : ℕ) (i : ZMod p) : ZMod (m * p) := ↑(m * i.val)

def reduce (m p : ℕ) := ZMod.castHom (dvd_mul_left p m) (ZMod p)

lemma embed_inj [NeZero p] (hm : m ≠ 0) : Injective (embed (p := p) m) := by
  intro i j e
  have h := Nat.ModEq.mul_left_cancel' hm ((ZMod.natCast_eq_natCast_iff _ _ _).mp e)
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

lemma reduce_embed [NeZero p] (i : ZMod p) : reduce m p (embed m i) = m * i := by
  simp [embed]

lemma embed_mul [NeZero p] [NeZero m] (i : ZMod p) (x : ZMod (m * p)) :
    embed m i * x = embed m (i * reduce m p x) := by
  have h : i.val * x.val ≡ (i * reduce m p x).val [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← map_natCast (reduce m p), ZMod.natCast_zmod_val]
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.mul_left' m)
  simpa [embed, Nat.cast_mul, mul_assoc] using e

/-- Restrict to multiples of m. Multiplication by the corresponding entry
acts on their indices as i ↦ i f(i) modulo p. -/
lemma prime_divisor (hp : p.Prime) (hm : m ≠ 0) (a : ZMod (m * p) → ZMod (m * p))
    (ha : Bijective a) (hg : Injective fun i => i * a i) : p = 2 ∧ ¬ p ∣ m := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero m := ⟨hm⟩
  let f (i : ZMod p) := reduce m p (a (embed m i))
  have eq (i) : embed m i * a (embed m i) = embed m (i * f i) := embed_mul _ _
  have inj : Injective fun i => i * f i := by
    intro i j e
    exact embed_inj hm (hg ((eq i).trans ((congrArg (embed m) e).trans (eq j).symm)))
  have onto := Finite.injective_iff_surjective.mp inj
  -- Each multiple of m occurs as an entry at an index divisible by m.
  have reach (i : ZMod p) : ∃ j : ZMod p, a (embed m j) = embed m i := by
    obtain ⟨x, hx⟩ := ha.2 (embed m i)
    obtain ⟨j, hj⟩ := onto (i * reduce m p x)
    dsimp only at hj
    have mem : embed m j = x := by
      apply hg
      change embed m j * a (embed m j) = x * a x
      rw [eq, hx, mul_comm x, embed_mul, hj]
    exact ⟨j, by rw [mem, hx]⟩
  have zero : a 0 = 0 := by
    obtain ⟨x, hx⟩ := ha.2 0
    have h : x = 0 := hg (by change x * a x = 0 * a 0; rw [hx, mul_zero, zero_mul])
    exact h ▸ hx
  have unit : (m : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := reach 1
    have fj : f j = 0 := by unfold f; rw [hj, reduce_embed, h, zero_mul]
    have j0 : j = 0 := inj (by simp [fj])
    rw [j0, show embed m (0 : ZMod p) = 0 by simp [embed], zero] at hj
    exact one_ne_zero (embed_inj hm (hj.symm.trans (by simp [embed])))
  have sur : Surjective f := by
    intro y
    obtain ⟨j, hj⟩ := reach (y / m)
    exact ⟨j, by unfold f; rw [hj, reduce_embed, mul_div_cancel₀ _ unit]⟩
  exact ⟨prime_case f (Finite.injective_iff_surjective.mpr sur) inj,
    mt (ZMod.natCast_eq_zero_iff m p).mpr unit⟩

lemma label_cast [NeZero n] (i : ZMod n) : (label i : ZMod n) = i := by
  by_cases e : i = 0 <;> simp [label, e]

lemma necessary (hn : 0 < n) (a : ZMod n → ℤ) (ha : Beautiful a)
    (hg : Beautiful fun i => label i * a i) : n = 1 ∨ n = 2 := by
  let : NeZero n := ⟨hn.ne'⟩
  have divisors (p m : ℕ) (hp : p.Prime) (e : n = m * p) : p = 2 ∧ ¬ p ∣ m := by
    subst n
    unfold Beautiful at ha hg
    simp only [Int.cast_mul, label_cast] at hg
    exact prime_divisor hp (by rintro rfl; simp at hn)
      _ ⟨ha, Finite.injective_iff_surjective.mp ha⟩ hg
  by_cases one : n = 1
  · exact .inl one
  obtain ⟨p, hp, m, e⟩ := Nat.exists_prime_and_dvd one
  rw [mul_comm] at e
  obtain ⟨ep, odd⟩ := divisors p m hp e
  subst p
  by_cases hm : m = 1
  · exact .inr (by omega)
  obtain ⟨q, hq, k, eq⟩ := Nat.exists_prime_and_dvd hm
  have eq' : n = (k * 2) * q := by rw [e, eq]; ac_rfl
  have two := (divisors q _ hq eq').1
  exact (odd ⟨k, by rw [eq, two]⟩).elim

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∃ a : ZMod n → ℤ, Beautiful a ∧ Beautiful (fun i => label i * a i)) ↔ n = 1 ∨ n = 2 := by
  constructor
  · rintro ⟨a, ha, hg⟩
    exact necessary hn a ha hg
  · intro h
    let : NeZero n := ⟨hn.ne'⟩
    have sq (i : ZMod n) : i * i = i := by
      rcases h with rfl | rfl
      · exact Subsingleton.elim _ _
      · exact (by decide : ∀ x : ZMod 2, x * x = x) i
    refine ⟨label, ?_, ?_⟩ <;> simp only [Beautiful, Int.cast_mul, label_cast, sq] <;>
      exact injective_id

end Bariz.Turkey.JTST2026.P7
