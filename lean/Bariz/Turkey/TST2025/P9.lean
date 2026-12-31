module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Choose

/-!
# Turkey Team Selection Test 2025, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529903p34307569)

## Restatement

Let $n$ be a positive integer and let $a_1,\ldots,a_n$ be integers.
For each $k=1,\ldots,n$, consider the sequence $(a_i+ki)_{i=1}^n$.
What is the largest possible number of these sequences whose terms have
pairwise distinct remainders modulo $n$?

## Solution

**Answer.** $\varphi(n)$.

Taking every $a_i=1$ works for all $k$ coprime to $n$.

Call a slope $k$ good if $i\mapsto a_i+ki$ permutes the residues modulo $n$.
We use $0$ in place of $n$ for both indices and slopes. We will find a single
integer $c$ such that $k-c$ is coprime to $n$ for every good $k$.

### A nonzero power sum

Fix a prime $p\mid n$ and let $q$ be the largest power of $p$ dividing $n$.
Put $S_j=\sum_{i=0}^{n-1}i^j$. We only need one exponent $1\le j<p$ such that
$q\nmid S_j$. To find one, sum the binomial expansions
$$
n^p=\sum_{i=0}^{n-1}\big((i+1)^p-i^p\big)
=n+\sum_{j=1}^{p-1}\binom pj S_j.
$$
If $q$ divided all these $S_j$, then $pq$ would divide every summand after $n$,
since $p\mid\binom pj$. But $pq\mid n^2\mid n^p$, so this would give $pq\mid n$,
contrary to the choice of $q$.

### A missing residue class

With this exponent $j$, work modulo $q$ and form
$$
P(X)=\sum_{i=0}^{n-1}(a_i+iX)^j-S_j.
$$
The coefficient of $X^j$ is $S_j\ne0$ modulo $q$, so $P$ has degree $j<p$.
Every good $k$ is a root because permuting the residues preserves the power sum.

If the good slopes met every class modulo $p$, choose one from each class.
These $p$ roots have pairwise differences invertible modulo $q$. Thus factoring
out $X-r$ for one root $r$ leaves all the others as roots of the quotient.
Repeating gives degree at least $p$, a contradiction.

For each prime $p\mid n$, choose a class missed by all good slopes. By the Chinese
remainder theorem there is a single $c$ in all the chosen classes. Subtracting $c$
now sends the good slopes injectively into the $\varphi(n)$ units modulo $n$.
$\square$
-/

open Finset Polynomial

namespace Bariz.Turkey.TST2025.P9

variable {n p q j : ℕ}

/-- Both i and k run through all residues, with zero standing for n.
The entries of a are arbitrary integers. -/
@[expose] public def Good (a : ZMod n → ℤ) (k : ZMod n) : Prop :=
  Function.Injective fun i : ZMod n => (a i : ZMod n) + k * i

@[expose] public noncomputable def count (a : ZMod n → ℤ) : ℕ :=
  Nat.card {k : ZMod n // Good a k}

/-! ### Finding a power sum that does not vanish -/

/-- Sum the binomial expansions of (i+1)^p - i^p. -/
lemma telescope (n : ℕ) (hp : 0 < p) :
    n ^ p = ∑ j ∈ range p, (∑ i ∈ range n, i ^ j) * p.choose j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  induction n with
  | zero => simp [hp.ne']
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have expand := add_pow n 1 p
    rw [sum_range_succ] at expand
    simpa [add_comm] using expand

/-- Let q be the full power of p dividing n. If every positive power sum
up to exponent p−1 vanished modulo q, the identity above would give pq ∣ n. -/
lemma power_sum (hp : p.Prime) (hpn : p ∣ n) (hqn : q ∣ n) (maximal : ¬ q * p ∣ n) :
    ∃ j, 0 < j ∧ j < p ∧ ¬ q ∣ ∑ i ∈ range n, i ^ j := by
  by_contra! all
  have higher : q * p ∣ ∑ j ∈ (range p).erase 0, (∑ i ∈ range n, i ^ j) * p.choose j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨ne, lt⟩ := mem_erase.mp hj
    exact Nat.mul_dvd_mul (all j (Nat.pos_of_ne_zero ne) (mem_range.mp lt))
      (hp.dvd_choose_self ne (mem_range.mp lt))
  have total : q * p ∣ n ^ p := by
    apply dvd_trans _ (pow_dvd_pow n hp.two_le)
    rw [sq]
    exact Nat.mul_dvd_mul hqn hpn
  rw [telescope n hp.pos, ← add_sum_erase _ _ (mem_range.mpr hp.pos)] at total
  apply maximal
  simpa using (Nat.dvd_add_iff_left higher).mpr total

/-! ### Counting roots modulo a prime power -/

/-- The usual root bound still works over a ring with zero divisors as long
as the differences between the roots are units. -/
lemma root_bound {R ι : Type} [CommRing R] [Nontrivial R] (x : ι → R) (s : Finset ι)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    {P : R[X]} (ne : P ≠ 0) (roots : ∀ i ∈ s, P.eval (x i) = 0) :
    s.card ≤ P.natDegree := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (x i) from roots i (mem_insert_self ..))
    have nz : Q ≠ 0 := by
      intro zero
      exact ne (by rw [zero, mul_zero])
    have rest : ∀ j ∈ s, Q.eval (x j) = 0 := by
      intro j hj
      have unit := apart j (mem_insert_of_mem hj) i (mem_insert_self ..)
        (ne_of_mem_of_not_mem hj hi)
      have eval := roots j (mem_insert_of_mem hj)
      rw [eval_mul, eval_sub, eval_X, eval_C] at eval
      exact unit.mul_right_eq_zero.mp eval
    have bound := ih (fun j hj k hk => apart j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      nz rest
    rw [card_insert_of_notMem hi, (monic_X_sub_C _).natDegree_mul' nz, natDegree_X_sub_C]
    omega

/-! ### Every good slope is a root -/

variable [NeZero n]

/-- Sum over the representatives 0 through n−1, then reduce modulo q. -/
lemma sum_residues (π : ZMod n →+* ZMod q) (j : ℕ) :
    ∑ i : ZMod n, (π i) ^ j = ((∑ i ∈ range n, i ^ j : ℕ) : ZMod q) := by
  rw [Nat.cast_sum]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ ?_
  · exact fun _ _ _ _ eq => ZMod.val_injective n eq
  · exact fun i hi => ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro i _
    rw [Nat.cast_pow, ← map_natCast π, ZMod.natCast_zmod_val]

lemma linear_degree (u v : ZMod q) : (C u + C v * X).natDegree ≤ 1 := by
  rw [natDegree_C_add]
  exact (natDegree_C_mul_le v X).trans natDegree_X_le

lemma top_coeff (u v : ZMod q) (j : ℕ) :
    ((C u + C v * X) ^ j).coeff j = v ^ j := by
  simpa [coeff_add, coeff_C_mul_X] using
    (coeff_pow_of_natDegree_le (m := j) (linear_degree u v))

noncomputable def powerSumPoly (a : ZMod n → ℤ) (π : ZMod n →+* ZMod q) (j : ℕ) :
    (ZMod q)[X] :=
  (∑ i : ZMod n, (C (a i : ZMod q) + C (π i) * X) ^ j) - C (∑ i : ZMod n, (π i) ^ j)

lemma degree_bound (a : ZMod n → ℤ) (π : ZMod n →+* ZMod q) (j : ℕ) :
    (powerSumPoly a π j).natDegree ≤ j := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_sum_le_of_forall_le _ _ ?_) ?_
  · intro i _
    simpa only [mul_one] using natDegree_pow_le_of_le j (linear_degree (a i : ZMod q) (π i))
  · rw [natDegree_C]
    exact Nat.zero_le _

lemma poly_nonzero (a : ZMod n → ℤ) (π : ZMod n →+* ZMod q) (hj : 0 < j)
    (nonzero : ¬ q ∣ ∑ i ∈ range n, i ^ j) : powerSumPoly a π j ≠ 0 := by
  intro zero
  have coeff := congrArg (fun P : (ZMod q)[X] => P.coeff j) zero
  simp only [powerSumPoly, coeff_sub, finsetSum_coeff, top_coeff, coeff_C_of_ne_zero hj.ne',
    sub_zero, coeff_zero, sum_residues, ZMod.natCast_eq_zero_iff] at coeff
  exact nonzero coeff

/-- A good slope permutes the residues, so it preserves every power sum. -/
lemma good_root {a : ZMod n → ℤ} {k : ZMod n} (hk : Good a k)
    (π : ZMod n →+* ZMod q) (j : ℕ) : (powerSumPoly a π j).eval (π k) = 0 := by
  rw [powerSumPoly, eval_sub, eval_finsetSum, eval_C, sub_eq_zero]
  refine Fintype.sum_bijective (fun i : ZMod n => (a i : ZMod n) + k * i)
    (Finite.injective_iff_bijective.mp hk) _ _ ?_
  intro i
  rw [eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_X, map_add, map_intCast, map_mul,
    mul_comm (π i)]

/-- Different residues modulo p stay separated by a unit modulo every power of p. -/
lemma unit_difference {d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (π : ZMod n →+* ZMod (p ^ d)) (ρ : ZMod n →+* ZMod p) {u v : ZMod n}
    (ne : ρ u ≠ ρ v) : IsUnit (π u - π v) := by
  have nz := sub_ne_zero.mpr ne
  rw [← map_sub, ← ZMod.natCast_zmod_val (u - v), map_natCast, Ne,
    ZMod.natCast_eq_zero_iff] at nz
  rw [← map_sub, ← ZMod.natCast_zmod_val (u - v), map_natCast]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr nz

/-- For each prime divisor p of n, the good slopes miss a whole class modulo p. -/
lemma missing (a : ZMod n → ℤ) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ r : ZMod p, ∀ k, Good a k → ZMod.castHom hpn (ZMod p) k ≠ r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let d := n.factorization p
  have powers (i : ℕ) : p ^ i ∣ n ↔ i ≤ d := hp.pow_dvd_iff_le_factorization (NeZero.ne n)
  have hd : 0 < d := (powers 1).mp (by simpa using hpn)
  have hq := (powers d).mpr le_rfl
  have maximal : ¬ p ^ d * p ∣ n := by rw [← pow_succ, powers]; omega
  obtain ⟨j, pos, lt, nz⟩ := power_sum hp hpn hq maximal
  let π := ZMod.castHom hq (ZMod (p ^ d))
  have : Fact (1 < p ^ d) := ⟨Nat.one_lt_pow hd.ne' hp.one_lt⟩
  by_contra! full
  choose k good residue using full
  have apart (x y : ZMod p) (ne : x ≠ y) : IsUnit (π (k x) - π (k y)) := by
    apply unit_difference hp hd π (ZMod.castHom hpn (ZMod p))
    rwa [residue, residue]
  have bound := root_bound (fun x => π (k x)) univ (fun x _ y _ => apart x y)
    (poly_nonzero a π pos nz) (fun x _ => good_root (good x) π j)
  rw [card_univ, ZMod.card] at bound
  exact lt.not_ge (bound.trans (degree_bound a π j))

/-! ### Translating the good slopes into the units -/

lemma unit_of_nonzero (x : ZMod n)
    (h : ∀ p, p.Prime → ∀ hpn : p ∣ n, ZMod.castHom hpn (ZMod p) x ≠ 0) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun p hp dvd hpn => h p hp hpn ?_
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd

/-- All the good slopes lie in one translate of the units modulo n. -/
public theorem shifted_units (a : ZMod n → ℤ) :
    ∃ c : ZMod n, ∀ k, Good a k → IsUnit (k - c) := by
  choose! r avoided using fun p (hp : p ∈ n.primeFactors) =>
    missing a (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun p => (r p).val) id n.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hp _ hq ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr ne)
  refine ⟨c, fun k good => unit_of_nonzero _ ?_⟩
  intro p prime hpn
  have : NeZero p := ⟨prime.ne_zero⟩
  have hp := Nat.mem_primeFactors.mpr ⟨prime, hpn, NeZero.ne n⟩
  have residue : (c : ZMod p) = r p :=
    ((ZMod.natCast_eq_natCast_iff _ _ p).mpr (hc p hp)).trans (ZMod.natCast_zmod_val _)
  rw [map_sub, map_natCast, residue, sub_ne_zero]
  exact avoided p hp k good

lemma upper_bound (a : ZMod n → ℤ) : count a ≤ n.totient := by
  obtain ⟨c, shift⟩ := shifted_units a
  let toUnit (k : {k // Good a k}) := (shift k k.property).unit
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective toUnit ?_
  intro k l eq
  have same : k.val - c = l.val - c := congrArg Units.val eq
  exact Subtype.ext (sub_left_inj.mp same)

/-- For a constant sequence, every unit gives a permutation of the residues. -/
public theorem constant_attains (t : ℤ) : count (n := n) (fun _ => t) = n.totient := by
  apply le_antisymm (upper_bound _)
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  have good (u : (ZMod n)ˣ) : Good (fun _ => t) (u : ZMod n) := by
    intro i j eq
    exact u.isUnit.mul_right_inj.mp (add_left_cancel eq)
  refine Nat.card_le_card_of_injective (fun u : (ZMod n)ˣ => ⟨(u : ZMod n), good u⟩) ?_
  intro u v eq
  exact Units.ext (congrArg Subtype.val eq)

public theorem solution (n : ℕ) (hn : 0 < n) :
    IsGreatest {m | ∃ a : ZMod n → ℤ, count a = m} n.totient := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨⟨fun _ => 1, constant_attains 1⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact upper_bound a

end Bariz.Turkey.TST2025.P9
