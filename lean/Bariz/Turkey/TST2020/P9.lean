module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2020, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2030128p14305787)

## Restatement

For positive integers $a,m$, let $f(a,m)$ be the number of ordered
$10$-tuples of residues modulo $m$ satisfying
$$
x_1x_2\cdots x_{10}\equiv a\pmod m.
$$
Let $a,b$ be positive integers.

(a) Prove that there is a positive integer $c$ such that the ratio
$f(a,cn)/f(b,cn)$ is the same for all positive integers $n$.

(b) Find all pairs $(a,b)$ for which the least such $c$ is $27$.

## Solution

**Answer.** $(9u,u),(9u,3u)$ and their reversals, where $3\nmid u$.

The tuple $(a,1,\ldots,1)$ shows that $f(a,m)>0$. Fix the first
nine entries and let $X$ be their product. The congruence
$Xx_{10}\equiv a\pmod m$ has $g=\gcd(X,m)$ solutions if $g\mid a$, and
none otherwise. In particular $f(a,p^j)$ depends only on $v_p(a)$ for
each prime $p$.

Put $t=v_p(a)$. We claim that
$$
f(a,p^{j+1})=p^9 f(a,p^j)\quad(j>t),
\qquad f(a,p^{t+1})<p^9 f(a,p^t).
$$
Indeed, each choice of the first nine entries modulo $p^j$ has $p^9$
lifts. If $p^j\nmid X$, the gcd stays unchanged. If $p^j\mid X$ and
$j>t$, the contribution stays zero. Finally if $p^j\mid X$ and $j=t$,
the contribution either stays $p^j$ or drops to zero. It does drop for
the all-zero lift, proving the strict inequality.

By the Chinese remainder theorem $f(a,m)$ is multiplicative in $m$.
If $v_p(a)=v_p(b)$, the factors at $p$ cancel in the ratio. Otherwise
write $t=\max(v_p(a),v_p(b))$. The claim shows that the local ratio is
constant from exponent $t+1$ onwards, but differs at $t$. Consequently
$c$ works if and only if $p^{t+1}\mid c$ for every prime where the two
exponents differ. Indeed, if the exponent of such a prime in $c$ is too
small, vary this exponent from $t$ to $t+1$ while keeping the others fixed.

Thus $(ab)^2$ always works. In fact the least possible $c$ is the
product of these prime powers $p^{t+1}$. It equals $27$ precisely
when the only differing prime is $3$ and its larger exponent is $2$.
This gives the stated pairs. $\square$
-/

namespace Bariz.Turkey.TST2020.P9

open Finset

variable {a b m n p j c : ℕ}

@[expose] public def f (a m : ℕ) :=
  (univ.filter fun x : Fin 10 → Fin m => (∏ i, (x i).val) ≡ a [MOD m]).card

/-- Compare with n=1 by cross multiplication. The counts are positive. -/
@[expose] public def Stable (a b c : ℕ) : Prop :=
  0 < c ∧ ∀ n : ℕ, 0 < n → f a (c * n) * f b c = f a c * f b (c * n)

private lemma positive (a : ℕ) (hm : 0 < m) : 0 < f a m := by
  let x : Fin 10 → Fin m := fun i =>
    if i = 0 then ⟨a % m, Nat.mod_lt _ hm⟩ else ⟨1 % m, Nat.mod_lt _ hm⟩
  refine card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [Fin.prod_univ_succ]
  simp only [x, Fin.succ_ne_zero, ↓reduceIte]
  have one : (∏ _ : Fin 9, 1 % m) ≡ 1 [MOD m] := by
    simpa using (Nat.ModEq.prod (s := (univ : Finset (Fin 9))) (f := fun _ => 1 % m)
      (g := fun _ => 1) (n := m) (fun _ _ => Nat.mod_mod _ _))
  simpa using (show a % m ≡ a [MOD m] from Nat.mod_mod _ _).mul one

/-- Apply the Chinese remainder theorem to each coordinate. -/
private lemma multiplicative (a : ℕ) (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    f a (m * n) = f a m * f a n := by
  let split : Fin (m * n) ≃ Fin m × Fin n :=
    { toFun := fun z => (⟨z.val % m, Nat.mod_lt _ hm⟩, ⟨z.val % n, Nat.mod_lt _ hn⟩)
      invFun := fun z => ⟨Nat.chineseRemainder co z.1.val z.2.val,
        Nat.chineseRemainder_lt_mul co _ _ hm.ne' hn.ne'⟩
      left_inv := by
        intro z
        apply Fin.ext
        apply Nat.ModEq.eq_of_lt_of_lt _ (Fin.isLt _) z.isLt
        rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
        have h := (Nat.chineseRemainder co (z.val % m) (z.val % n)).property
        exact ⟨h.1.trans (Nat.mod_mod _ _), h.2.trans (Nat.mod_mod _ _)⟩
      right_inv := by
        intro z
        have h := (Nat.chineseRemainder co z.1.val z.2.val).property
        exact Prod.ext (Fin.ext (Eq.trans h.1 (Nat.mod_eq_of_lt z.1.isLt)))
          (Fin.ext (Eq.trans h.2 (Nat.mod_eq_of_lt z.2.isLt))) }
  let e : (Fin 10 → Fin (m * n)) ≃ (Fin 10 → Fin m) × (Fin 10 → Fin n) :=
    (Equiv.piCongrRight (fun _ => split)).trans
      (Equiv.arrowProdEquivProdArrow _ (fun _ => Fin m) (fun _ => Fin n))
  unfold f
  rw [← card_product]
  apply card_nbij' e e.symm
  · intro x hx
    have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (Nat.ModEq.prod (fun _ _ => Nat.mod_mod _ _)).trans h.1⟩,
      mem_filter.mpr ⟨mem_univ _, (Nat.ModEq.prod (fun _ _ => Nat.mod_mod _ _)).trans h.2⟩⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_univ _, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨?_, ?_⟩⟩
    · exact (Nat.ModEq.prod fun i _ => (Nat.chineseRemainder co (x i).val (y i).val).2.1).trans
        (mem_filter.mp hx).2
    · exact (Nat.ModEq.prod fun i _ => (Nat.chineseRemainder co (x i).val (y i).val).2.2).trans
        (mem_filter.mp hy).2
  · exact fun _ _ => e.symm_apply_apply _
  · exact fun _ _ => e.apply_symm_apply _

private lemma representatives {d g : ℕ} (hd : 0 < d) (z : ℕ) :
    (∑ y : Fin (g * d), if y.val ≡ z [MOD d] then 1 else 0) = g := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  let r : Fin d := ⟨z % d, Nat.mod_lt _ hd⟩
  have count (x : Fin g) :
      (∑ y : Fin d, if (finProdFinEquiv (x,y)).val ≡ z [MOD d] then 1 else 0) = 1 := by
    have eq (y : Fin d) : (finProdFinEquiv (x,y)).val ≡ z [MOD d] ↔ y = r := by
      change y.val + d * x.val ≡ z [MOD d] ↔ y = r
      simp [Nat.ModEq, Nat.mod_eq_of_lt y.isLt, Fin.ext_iff, r]
    simp_rw [eq]
    simp
  simp_rw [count]
  simp

private def contribution (a m x : ℕ) :=
  if m.gcd x ∣ a then m.gcd x else 0

private lemma linear (a x : ℕ) (hm : 0 < m) :
    (∑ y : Fin m, if x * y.val ≡ a [MOD m] then 1 else 0) = contribution a m x := by
  let g := m.gcd x
  have gm : g ∣ m := Nat.gcd_dvd_left _ _
  have gx : g ∣ x := Nat.gcd_dvd_right _ _
  unfold contribution
  split
  · next sol =>
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨s, hs⟩ := sol
    let z := (x : ZMod m)⁻¹.val * s
    have hz : x * z ≡ a [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, hs]
      unfold z
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
        ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec]
    have eq (y : Fin m) : x * y.val ≡ a [MOD m] ↔ y.val ≡ z [MOD m / g] := by
      refine ⟨fun h => (h.trans hz.symm).cancel_left_div_gcd hm, ?_⟩
      intro h
      have e := (h.mul_left' g).mul_left (x / g)
      rw [Nat.mul_div_cancel' gm, ← mul_assoc, ← mul_assoc, Nat.div_mul_cancel gx] at e
      exact e.trans hz
    simp_rw [eq]
    have hd := Nat.div_pos (Nat.le_of_dvd hm gm) (Nat.gcd_pos_of_pos_left x hm)
    have e := representatives (g := g) hd z
    rw [Nat.mul_div_cancel' gm] at e
    exact e
  · next bad =>
    apply sum_eq_zero
    intro y _
    exact ite_eq_right (fun h => bad ((h.dvd_iff gm).mp (dvd_mul_of_dvd_left gx _)))

private def value (x : Fin 9 → Fin m) := ∏ i, (x i).val

private lemma count (a : ℕ) (hm : 0 < m) :
    f a m = ∑ x : Fin 9 → Fin m, contribution a m (value x) := by
  unfold f
  rw [card_filter, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 10 => Fin m)),
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro x _
  rw [← linear _ _ hm]
  apply sum_congr rfl
  intro y _
  simp only [Fin.prod_univ_succ (n := 9), Fin.consEquiv_apply, Fin.cons_zero,
    Fin.cons_succ, value, mul_comm y.val]
  rfl

private lemma repeat_sum (a p : ℕ) (hm : 0 < m) :
    (∑ x : Fin 9 → Fin (p * m), contribution a m (value x)) = p ^ 9 * f a m := by
  let e : (Fin 9 → Fin p) × (Fin 9 → Fin m) ≃ (Fin 9 → Fin (p * m)) :=
    (Equiv.arrowProdEquivProdArrow (Fin 9) (fun _ => Fin p) (fun _ => Fin m)).symm.trans
      (Equiv.piCongrRight (fun _ => finProdFinEquiv))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have eq (x : Fin 9 → Fin p) (y : Fin 9 → Fin m) :
      contribution a m (value (e (x,y))) = contribution a m (value y) := by
    have cong : value (e (x,y)) ≡ value y [MOD m] := by
      apply Nat.ModEq.prod
      intro i _
      change (y i).val + m * (x i).val ≡ (y i).val [MOD m]
      simp [Nat.ModEq]
    unfold contribution
    rw [Nat.gcd_comm m, cong.gcd_eq, Nat.gcd_comm]
  simp_rw [eq, ← count _ hm]
  simp

/-- A lift can only lower the contribution once the target is nonzero modulo the new
prime power. If it was already nonzero before lifting, the contribution stays the same. -/
private lemma step (hp : p.Prime) (x j : ℕ) (nd : ¬p ^ (j + 1) ∣ a) :
    contribution a (p ^ (j + 1)) x ≤ contribution a (p ^ j) x ∧
    (¬p ^ j ∣ a → contribution a (p ^ (j + 1)) x = contribution a (p ^ j) x) := by
  by_cases all : p ^ (j + 1) ∣ x
  · unfold contribution
    rw [Nat.gcd_eq_left all, ite_eq_right nd,
      Nat.gcd_eq_left ((pow_dvd_pow p (Nat.le_succ j)).trans all)]
    exact ⟨Nat.zero_le _, fun e => (ite_eq_right e).symm⟩
  · have same : (p ^ (j + 1)).gcd x = (p ^ j).gcd x := by
      apply Nat.dvd_antisymm
      · have gx := Nat.gcd_dvd_right (p ^ (j + 1)) x
        obtain ⟨i, hi, ei⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ (j + 1)) x)
        have lt : i ≤ j := by
          by_contra! h
          apply all
          rw [ei] at gx
          exact (pow_dvd_pow p h).trans gx
        exact Nat.dvd_gcd (ei ▸ pow_dvd_pow p lt) gx
      · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (Nat.le_succ j)))
          (Nat.gcd_dvd_right _ _)
    simp [contribution, same]

private lemma lifting (hp : p.Prime) (ha : a ≠ 0) (j : ℕ) :
    (a.factorization p < j → f a (p ^ (j + 1)) = p ^ 9 * f a (p ^ j)) ∧
    (a.factorization p = j → f a (p ^ (j + 1)) < p ^ 9 * f a (p ^ j)) := by
  have eq : p ^ 9 * f a (p ^ j) =
      ∑ x : Fin 9 → Fin (p ^ (j + 1)), contribution a (p ^ j) (value x) := by
    rw [pow_succ' p j]
    exact (repeat_sum a p (pow_pos hp.pos j)).symm
  rw [count _ (pow_pos hp.pos (j + 1)), eq]
  have dv := fun i => hp.pow_dvd_iff_le_factorization (k := i) ha
  constructor
  · intro h
    exact sum_congr rfl fun x _ => (step hp (value x) j (by rw [dv]; omega)).2
      (by rw [dv]; omega)
  · intro h
    have nd : ¬p ^ (j + 1) ∣ a := by rw [dv]; omega
    refine sum_lt_sum (fun x _ => (step hp (value x) j nd).1) ?_
    let z : Fin 9 → Fin (p ^ (j + 1)) := fun _ => ⟨0, pow_pos hp.pos _⟩
    refine ⟨z, mem_univ _, ?_⟩
    have zero : value z = 0 := prod_eq_zero (mem_univ (0 : Fin 9)) rfl
    rw [zero, contribution, contribution, Nat.gcd_zero_right, Nat.gcd_zero_right,
      ite_eq_right nd, ite_eq_left ((dv j).mpr h.ge)]
    exact pow_pos hp.pos _

private lemma same_order (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (same : a.factorization p = b.factorization p) (j : ℕ) :
    f a (p ^ j) = f b (p ^ j) := by
  rw [count _ (pow_pos hp.pos _), count _ (pow_pos hp.pos _)]
  apply sum_congr rfl
  intro x _
  obtain ⟨i, _, e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ j) (value x))
  simp only [contribution, e, hp.pow_dvd_iff_le_factorization ha,
    hp.pow_dvd_iff_le_factorization hb, same]

private def Same (a b x y : ℕ) := f a x * f b y = f a y * f b x

private lemma Same.trans {x y z : ℕ} (h : Same a b x y) (k : Same a b y z)
    (hy : 0 < y) : Same a b x z := by
  unfold Same at *
  apply mul_right_cancel₀ (positive b hy).ne'
  calc
    _ = (f a x * f b y) * f b z := by ring
    _ = (f a y * f b z) * f b x := by rw [h]; ring
    _ = _ := by rw [k]; ring

private lemma local_step (a b : ℕ) (hp : p.Prime) (hm : 0 < m)
    (e : m.factorization p = j) :
    Same a b (m * p) m ↔ Same a b (p ^ (j + 1)) (p ^ j) := by
  subst j
  let d := m / p ^ m.factorization p
  have hd : 0 < d := Nat.ordCompl_pos p hm.ne'
  have co : p.Coprime d := Nat.coprime_ordCompl hp hm.ne'
  have old (x : ℕ) : f x m = f x (p ^ m.factorization p) * f x d :=
    (congrArg (f x) (Nat.ordProj_mul_ordCompl_eq_self m p).symm).trans
      (multiplicative x (pow_pos hp.pos _) hd (co.pow_left _))
  have new (x : ℕ) : f x (m * p) = f x (p ^ (m.factorization p + 1)) * f x d := by
    have eq : m * p = p ^ (m.factorization p + 1) * d := by
      rw [pow_succ', mul_assoc, show p ^ m.factorization p * d = m from
        Nat.ordProj_mul_ordCompl_eq_self m p, mul_comm]
    rw [eq, multiplicative _ (pow_pos hp.pos _) hd (co.pow_left _)]
  unfold Same
  rw [new, new, old, old, mul_mul_mul_comm (f a _) (f a d),
    mul_mul_mul_comm (f a (p ^ m.factorization p)) (f a d)]
  exact mul_left_inj' (mul_pos (positive a hd) (positive b hd)).ne'

private lemma jump (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (ea : a.factorization p = j) (eb : b.factorization p < j) :
    ¬ Same a b (p ^ (j + 1)) (p ^ j) := by
  have lt := (lifting hp ha j).2 ea
  have eq := (lifting hp hb j).1 eb
  unfold Same
  rw [eq, mul_left_comm (f a (p ^ j)), ← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right lt (positive b (pow_pos hp.pos j))).ne

/-- The ratio is constant exactly when the multiplier contains enough copies of
every prime at which the targets have unequal valuations. -/
private lemma criterion (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) :
    Stable a b c ↔ ∀ p : ℕ, p.Prime → a.factorization p ≠ b.factorization p →
      max (a.factorization p) (b.factorization p) < c.factorization p := by
  constructor
  · rintro ⟨_, h⟩ p hp ne
    let t := max (a.factorization p) (b.factorization p)
    by_contra! le
    let u := p ^ (t - c.factorization p)
    have hu : 0 < u := pow_pos hp.pos _
    have val : (c * u).factorization p = t := by
      rw [Nat.factorization_mul hc.ne' hu.ne', Finsupp.add_apply]
      unfold u
      rw [Nat.factorization_pow_self hp]
      exact Nat.add_sub_of_le le
    have pair : Same a b ((c * u) * p) (c * u) := by
      rw [mul_assoc]
      exact Same.trans (y := c) (h _ (mul_pos hu hp.pos)) (h u hu).symm hc
    have at_t := (local_step a b hp (mul_pos hc hu) val).mp pair
    rcases ne.lt_or_gt with lt | gt
    · have top : b.factorization p = t := (max_eq_right lt.le).symm
      have bad : Same b a (p ^ (t + 1)) (p ^ t) := by
        unfold Same at *
        rw [mul_comm, ← at_t, mul_comm]
      exact jump hp hb ha top (lt.trans_eq top) bad
    · have top : a.factorization p = t := (max_eq_left gt.le).symm
      exact jump hp ha hb top (gt.trans_eq top) at_t
  · intro h
    refine ⟨hc, ?_⟩
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases one : n = 1
      · simp [one]
      obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd one
      obtain ⟨u, rfl⟩ := d
      have hu : 0 < u := Nat.pos_of_mul_pos_left hn
      have small := ih u (by nlinarith [hp.two_le]) hu
      have m := mul_pos hc hu
      rw [mul_comm p u, ← mul_assoc]
      refine Same.trans ?_ small m
      apply (local_step a b hp m rfl).mpr
      by_cases e : a.factorization p = b.factorization p
      · unfold Same
        rw [same_order hp ha hb e, same_order hp ha hb e, mul_comm]
      · have lt := (h p hp e).trans_le
          ((Nat.factorization_le_iff_dvd hc.ne' m.ne').mpr (dvd_mul_right c u) p)
        obtain ⟨la, lb⟩ := max_lt_iff.mp lt
        unfold Same
        rw [(lifting hp ha _).1 la, (lifting hp hb _).1 lb]
        ring

/-- A single choice that works for any two positive targets. -/
public theorem sufficient (ha : 0 < a) (hb : 0 < b) : Stable a b ((a * b) ^ 2) := by
  apply (criterion ha.ne' hb.ne' (pow_pos (mul_pos ha hb) 2)).mpr
  intro p _ ne
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
  omega

private def Agree (a b : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≠ 3 → a.factorization p = b.factorization p

private lemma three_only (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Stable a b (3 ^ k) ↔ Agree a b ∧
      (a.factorization 3 = b.factorization 3 ∨
        max (a.factorization 3) (b.factorization 3) < k) := by
  rw [criterion ha.ne' hb.ne' (by positivity)]
  constructor
  · intro h
    constructor
    · intro p hp ne
      by_contra diff
      have lt := h p hp diff
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization,
        Finsupp.single_eq_of_ne ne, smul_zero] at lt
      omega
    · by_cases eq : a.factorization 3 = b.factorization 3
      · exact Or.inl eq
      have lt := h 3 Nat.prime_three eq
      rw [Nat.factorization_pow_self Nat.prime_three] at lt
      exact Or.inr lt
  · rintro ⟨other, at3⟩ p hp ne
    have eq : p = 3 := by
      by_contra diff
      exact ne (other p hp diff)
    subst p
    rw [Nat.factorization_pow_self Nat.prime_three]
    exact at3.resolve_left ne

private lemma off_three {u : ℕ} (hu : 0 < u) (k : ℕ) (ne : p ≠ 3) :
    (3 ^ k * u).factorization p = u.factorization p := by
  rw [Nat.factorization_mul (by positivity) hu.ne', Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.prime_three.factorization, Finsupp.single_eq_of_ne ne, smul_zero,
    zero_add]

@[expose] public def Larger (a b : ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ ¬3 ∣ u ∧ a = 9 * u ∧ (b = u ∨ b = 3 * u)

private lemma larger_iff (ha : 0 < a) (hb : 0 < b) :
    Larger a b ↔ Agree a b ∧ a.factorization 3 = 2 ∧ b.factorization 3 < 2 := by
  constructor
  · rintro ⟨u, hu, nd, rfl, values⟩
    have va : (9 * u).factorization 3 = 2 := by
      rw [Nat.factorization_mul (by decide) hu.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
      exact Nat.factorization_pow_self (n := 2) Nat.prime_three
    refine ⟨?_, va, ?_⟩
    · intro p _ ne
      rw [show 9 = (3 : ℕ) ^ 2 by decide, off_three hu _ ne]
      rcases values with rfl | rfl
      · rfl
      · simpa using (off_three hu 1 ne).symm
    · rcases values with rfl | rfl
      · rw [Nat.factorization_eq_zero_of_not_dvd nd]; decide
      · rw [Nat.factorization_mul (by decide) hu.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd nd, Nat.prime_three.factorization_self]
        decide
  · rintro ⟨agree, va, vb⟩
    let u := a / 3 ^ a.factorization 3
    have hu := Nat.ordCompl_pos 3 ha.ne'
    have nd : ¬3 ∣ u := Nat.prime_three.coprime_iff_not_dvd.mp
      (Nat.coprime_ordCompl Nat.prime_three ha.ne')
    have ea : 3 ^ 2 * u = a := by rw [← va]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
    refine ⟨u, hu, nd, ea.symm, ?_⟩
    have eb : b = 3 ^ b.factorization 3 * u := by
      apply Nat.eq_of_factorization_eq hb.ne' (mul_pos (by positivity) hu).ne'
      intro p
      by_cases eq : p = 3
      · subst p
        rw [Nat.factorization_mul (by positivity) hu.ne', Finsupp.add_apply,
          Nat.factorization_pow_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd nd,
          add_zero]
      rw [off_three hu _ eq]
      by_cases hp : p.Prime
      · exact (agree p hp eq).symm.trans
          ((congrArg (fun t : ℕ => t.factorization p) ea.symm).trans (off_three hu 2 eq))
      rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
    rcases (show b.factorization 3 = 0 ∨ b.factorization 3 = 1 by omega) with h | h
    · exact Or.inl (by simpa [h] using eb)
    · exact Or.inr (by simpa [h] using eb)

private lemma least_iff (ha : 0 < a) (hb : 0 < b) :
    IsLeast {c | Stable a b c} 27 ↔ Larger a b ∨ Larger b a := by
  rw [larger_iff ha hb, larger_iff hb ha]
  constructor
  · rintro ⟨good, least⟩
    obtain ⟨agree, bound⟩ := (three_only ha hb 3).mp good
    have small : ¬Stable a b (3 ^ 2) := fun h => (by decide : ¬27 ≤ 3 ^ 2) (least h)
    rw [three_only ha hb 2] at small
    have ne : a.factorization 3 ≠ b.factorization 3 := fun h => small ⟨agree, .inl h⟩
    have lower : 2 ≤ max (a.factorization 3) (b.factorization 3) :=
      le_of_not_gt fun h => small ⟨agree, .inr h⟩
    have upper := bound.resolve_left ne
    have sym : Agree b a := fun p hp ne => (agree p hp ne).symm
    rcases lt_or_ge (a.factorization 3) (b.factorization 3) with h | h
    · exact Or.inr ⟨sym, by omega, by omega⟩
    · exact Or.inl ⟨agree, by omega, by omega⟩
  · intro pair
    have agree : Agree a b := pair.elim And.left
      (fun h p hp ne => (h.1 p hp ne).symm)
    have hi : max (a.factorization 3) (b.factorization 3) = 2 := by
      rcases pair with h | h <;> omega
    have ne : a.factorization 3 ≠ b.factorization 3 := by rcases pair with h | h <;> omega
    refine ⟨(three_only ha hb 3).mpr ⟨agree, Or.inr (by omega)⟩, ?_⟩
    intro c h
    have hc := h.1
    have lt := (criterion ha.ne' hb.ne' hc).mp h 3 Nat.prime_three ne
    exact Nat.le_of_dvd hc ((Nat.prime_three.pow_dvd_iff_le_factorization
      (k := 3) hc.ne').mpr (by omega))

public theorem solution (ha : 0 < a) (hb : 0 < b) :
    (∃ c, Stable a b c) ∧ (IsLeast {c | Stable a b c} 27 ↔ Larger a b ∨ Larger b a) :=
  ⟨⟨_, sufficient ha hb⟩, least_iff ha hb⟩

end Bariz.Turkey.TST2020.P9
