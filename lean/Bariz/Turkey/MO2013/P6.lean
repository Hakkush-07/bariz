module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Mathematical Olympiad 2013, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564745p3301784)

## Restatement

Let $P_1,\ldots,P_n$ be distinct points in the plane, where $n$ is a positive
integer. All pairwise distances are integers. For every $i$, arrange the
distances $P_iP_1,\ldots,P_iP_n$ in nondecreasing order. If the resulting
list is the same for every $i$, find all possible values of $n$.

## Solution

**Answer.** $1,2,3,4,6$.

Suppose $n\ge2$. Take the centroid as origin and denote the complex coordinates
of the points by $z_i$. We have
$$
\sum_j |z_i-z_j|^2=n|z_i|^2+\sum_j |z_j|^2.
$$
As the left side is independent of $i$, all the points lie on a circle
centered at the origin. The square of its radius, say $R$, is rational since
the sum above is $2nR$.

Choose a positive integer $k$ for which $S=\sum_j z_j^k\ne0$. Such a $k$
exists. Otherwise the sum of $f(z_j)$ over all $j$ would vanish for every
polynomial $f$ with $f(0)=0$, contradicting the choice
$f(X)=X\prod_{j\ne1}(X-z_j)$.

For any two points $z_i,z_j$ at distance $d$, the number
$$
\frac{z_i}{z_j}+\frac{z_j}{z_i}=2-\frac{d^2}{R}
$$
determines the two ratios up to order. In particular it determines the sum
of their $k$th powers. Hence, writing $w_i=z_i^k$, the quantity
$$
\sum_j\left(\frac{w_i}{w_j}+\frac{w_j}{w_i}\right)
=w_i\sum_j\frac1{w_j}+\frac{S}{w_i}
$$
is independent of $i$. Multiplying by $w_i$ gives a quadratic with nonzero
constant term, so there are at most two classes of points with equal $k$th
power. All classes have the same size, since the distances determine which
ratios have $k$th power $1$.

We claim that each class contains at most three points. For any two distinct
points in one class the ratios above are roots of unity. Thus $m=d^2/R$ is
a rational algebraic integer, so $m\in\{1,2,3,4\}$. For any two distances
$d,e$ in this class, the product of the corresponding integers is a square,
since its square root $de/R$ is rational. Therefore if two different distances
occur from a fixed point, their integers must be $1$ and $4$. The latter
chord is a diameter, so by Pythagoras the chord joining the other two
points has integer $3$, an impossibility. Thus all other points of a class
are equidistant from a fixed one. A circle contains at most two such points,
proving the claim.

For $n=1,2,3,4$ take a point, a unit segment, a unit equilateral triangle
and a $3\times4$ rectangle, respectively. For $n=6$ take an equiangular
hexagon with sides alternately $3$ and $5$. Its short diagonals have length
$7$ and its long ones have length $8$, giving the same distances at each
vertex. $\square$

## Formalization

The plane is identified with $\mathbb C$. Equality of two sorted distance
lists is expressed by a permutation matching their entries.
-/

namespace Bariz.Turkey.MO2013.P6

open Finset Complex
open scoped ComplexConjugate

@[expose] public def Possible (n : ℕ) : Prop :=
  ∃ (p : Fin n → ℂ) (d : Fin n → Fin n → ℕ), Function.Injective p ∧
    (∀ i j, ‖p i - p j‖ = d i j) ∧
    ∀ i j, ∃ e : Equiv.Perm (Fin n), ∀ t, d i t = d j (e t)

variable {n : ℕ}

private lemma center {p : Fin n → ℂ} {d : Fin n → Fin n → ℕ} (hn : 1 < n)
    (inj : Function.Injective p) (dist : ∀ i j, ‖p i - p j‖ = d i j)
    (rows : ∀ i j, ∃ e : Equiv.Perm (Fin n), ∀ t, d i t = d j (e t)) :
    ∃ (z : Fin n → ℂ) (r : ℚ), Function.Injective z ∧ 0 < r ∧
      (∀ i, normSq (z i) = r) ∧ (∀ i j, normSq (z i - z j) = (d i j : ℝ) ^ 2) := by
  let a : Fin n := ⟨0, by omega⟩
  let g := (∑ i, p i) / n
  let z := fun i => p i - g
  have hz : Function.Injective z := fun i j h => inj (sub_left_inj.mp h)
  have nn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have zero : ∑ i, z i = 0 := by
    simp only [z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, g]
    field_simp
    ring
  have sq (i j) : normSq (z i - z j) = (d i j : ℝ) ^ 2 := by
    rw [normSq_eq_norm_sq, show z i - z j = p i - p j by unfold z; ring, dist]
  let s := ∑ t, (d a t : ℚ) ^ 2
  have total (i) : (s : ℝ) = n * normSq (z i) + ∑ j, normSq (z j) := by
    obtain ⟨e, he⟩ := rows a i
    calc
      (s : ℝ) = ∑ t, normSq (z i - z (e t)) := by
        unfold s
        push_cast
        exact sum_congr rfl fun t _ => by rw [he, sq]
      _ = ∑ j, normSq (z i - z j) := Equiv.sum_comp e (fun j => normSq (z i - z j))
      _ = _ := by
        simp only [normSq_sub, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← re_sum, ← map_sum, zero]
        simp
  have pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have eq (i) : normSq (z i) = normSq (z a) := by
    apply mul_left_cancel₀ pos.ne'
    linarith [total i, total a]
  have radius : (s : ℝ) = 2 * n * normSq (z a) := by
    rw [total a, sum_congr rfl (fun i _ => eq i), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have nonzero : 0 < normSq (z a) := by
    let b : Fin n := ⟨1, hn⟩
    by_contra! bad
    have az := le_antisymm bad (normSq_nonneg _)
    have bz := (eq b).trans az
    exact (show a ≠ b by unfold a b; simp)
      (hz ((normSq_eq_zero.mp az).trans (normSq_eq_zero.mp bz).symm))
  have value : ((s / (2 * n) : ℚ) : ℝ) = normSq (z a) := by
    push_cast
    rw [div_eq_iff (by positivity)]
    linarith
  refine ⟨z, s / (2 * n), hz, ?_, fun i => (eq i).trans value.symm, sq⟩
  exact_mod_cast (value.symm ▸ nonzero : 0 < ((s / (2 * n) : ℚ) : ℝ))

private lemma isolate {z : Fin n → ℂ} (inj : Function.Injective z)
    (s : Finset (Fin n)) (f : Fin n → ℂ) (h : ∀ k : ℕ, ∑ i ∈ s, f i * z i ^ k = 0) :
    ∀ i ∈ s, f i = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have vanish (k : ℕ) : ∑ i ∈ s, (f i * (z i - z a)) * z i ^ k = 0 := by
      have e := h (k + 1)
      have g := h k
      rw [sum_insert ha] at e g
      simp_rw [show ∀ i, f i * (z i - z a) * z i ^ k =
        f i * z i ^ (k + 1) - f i * z i ^ k * z a from fun i => by ring]
      rw [sum_sub_distrib, ← sum_mul]
      linear_combination e - z a * g
    have rest (i) (hi : i ∈ s) : f i = 0 := by
      have ne : i ≠ a := by rintro rfl; contradiction
      exact (mul_eq_zero.mp (ih _ vanish i hi)).resolve_right (sub_ne_zero.mpr (inj.ne ne))
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have e := h 0
      rw [sum_insert ha, sum_eq_zero (fun j hj => by rw [rest j hj, zero_mul])] at e
      simpa using e
    · exact rest i hi

variable {z : Fin n → ℂ} {r : ℚ} {d : Fin n → Fin n → ℕ} {k : ℕ}

private noncomputable def level (x y : ℂ) := x / y + y / x

private lemma ratio {x y : ℂ} (hx : normSq x = r) (hy : normSq y = r) (hr : 0 < r)
    {a : ℕ} (h : normSq (x - y) = (a : ℝ) ^ 2) :
    level x y = 2 - ((a : ℚ) ^ 2 / r : ℚ) := by
  have u : x * conj x = r := by rw [mul_conj, hx, ofReal_ratCast]
  have v : y * conj y = r := by rw [mul_conj, hy, ofReal_ratCast]
  have w : (x - y) * (conj x - conj y) = (a : ℂ) ^ 2 := by
    rw [← map_sub, mul_conj, h]
    push_cast
    rfl
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have nx : x ≠ 0 := left_ne_zero_of_mul (u ▸ nz)
  have ny : y ≠ 0 := left_ne_zero_of_mul (v ▸ nz)
  unfold level
  push_cast
  field_simp
  linear_combination -x * y * w - (x ^ 2 - x * y) * v - (y ^ 2 - x * y) * u

private lemma ratio_eq {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (h : level a b = level c d) :
    a / b = c / d ∨ a / b = d / c := by
  rw [div_eq_div_iff hb hd, div_eq_div_iff hb hc, ← sub_eq_zero, ← sub_eq_zero (a := a * c),
    ← mul_eq_zero]
  unfold level at h
  field_simp at h
  linear_combination h

private lemma powers {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (h : level a b = level c d) (k : ℕ) :
    level (a ^ k) (b ^ k) = level (c ^ k) (d ^ k) := by
  unfold level
  rw [← div_pow, ← div_pow, ← div_pow, ← div_pow]
  rcases ratio_eq ha hb hc hd h with e | e
  · rw [← inv_div a b, e, inv_div]
  · rw [← inv_div a b, e, inv_div, add_comm]

private lemma same {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : level x y = 2 ↔ x = y := by
  constructor
  · intro e
    unfold level at e
    field_simp at e
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination e
  · rintro rfl
    norm_num [level, div_self hx]

private lemma integer {q : ℚ} (h : IsIntegral ℤ (q : ℂ)) : ∃ m : ℤ, q = (m : ℚ) := by
  have i : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom Rat.cast_injective).mp h
  obtain ⟨m, hm⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp i
  exact ⟨m, hm.symm⟩

private lemma chord {x y : ℂ} (hx : normSq x = r) (hy : normSq y = r) (hr : 0 < r)
    {a : ℕ} (h : normSq (x - y) = (a : ℝ) ^ 2) (ne : x ≠ y)
    (hk : 0 < k) (eq : x ^ k = y ^ k) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ 4 ∧ (a : ℚ) ^ 2 / r = m := by
  have pr : 0 < (r : ℝ) := by exact_mod_cast hr
  have nx : x ≠ 0 := normSq_pos.mp (hx.symm ▸ pr)
  have ny : y ≠ 0 := normSq_pos.mp (hy.symm ▸ pr)
  have i : IsIntegral ℤ (x / y) :=
    IsIntegral.of_pow hk (by rw [div_pow, eq, div_self (pow_ne_zero k ny)]; exact isIntegral_one)
  have j : IsIntegral ℤ (y / x) :=
    IsIntegral.of_pow hk (by rw [div_pow, eq, div_self (pow_ne_zero k ny)]; exact isIntegral_one)
  have l : IsIntegral ℤ (level x y) := i.add j
  rw [ratio hx hy hr h] at l
  have integ : IsIntegral ℤ (2 : ℂ) := by simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 2)
  obtain ⟨m, e⟩ := integer (q := (a : ℚ) ^ 2 / r) (by simpa using integ.sub l)
  have top : (a : ℝ) ^ 2 ≤ 4 * (r : ℝ) := by
    have plus := normSq_nonneg (x + y)
    rw [normSq_add] at plus
    rw [normSq_sub] at h
    linarith
  have low := normSq_pos.mpr (sub_ne_zero.mpr ne)
  rw [h] at low
  have lower : (0 : ℤ) < m := by
    have p : (0 : ℚ) < m := e ▸ div_pos (by exact_mod_cast low) hr
    exact_mod_cast p
  have upper : (m : ℚ) ≤ 4 := by
    rw [← e, div_le_iff₀ hr]
    exact_mod_cast top
  exact ⟨m, lower, by exact_mod_cast upper, e⟩

private lemma compatible {a b : ℕ} {m l : ℤ} (hm : 1 ≤ m) (hm' : m ≤ 4)
    (hl : 1 ≤ l) (hl' : l ≤ 4) (u : (a : ℚ) ^ 2 / r = m) (v : (b : ℚ) ^ 2 / r = l) :
    m = l ∨ m = 1 ∧ l = 4 ∨ m = 4 ∧ l = 1 := by
  let q : ℚ := (a : ℚ) * b / r
  have sq : q ^ 2 = (m * l : ℤ) := by
    rw [Int.cast_mul, ← u, ← v]
    unfold q
    ring
  have integral : IsIntegral ℤ (q : ℂ) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [← Rat.cast_pow, sq, Rat.cast_intCast]
    exact isIntegral_intCast _
  obtain ⟨k, e⟩ := integer integral
  rw [e, ← Int.cast_pow] at sq
  have kl := Int.cast_injective (α := ℚ) sq
  have hi : k ^ 2 ≤ 16 := by nlinarith
  have opts : m * l = 0 ∨ m * l = 1 ∨ m * l = 4 ∨ m * l = 9 ∨ m * l = 16 := by
    have low : -4 ≤ k := by nlinarith
    have top : k ≤ 4 := by nlinarith
    rw [← kl]
    interval_cases k <;> norm_num
  interval_cases m <;> omega

private lemma diameter {x y w : ℂ} (hx : normSq x = r) (hy : normSq y = r)
    (hw : normSq w = r) (hr : 0 < r)
    {a b c : ℕ} (ha : normSq (x - y) = (a : ℝ) ^ 2) (hb : normSq (x - w) = (b : ℝ) ^ 2)
    (hc : normSq (y - w) = (c : ℝ) ^ 2)
    (e : (a : ℚ) ^ 2 / r = 1) (f : (b : ℚ) ^ 2 / r = 4) : False := by
  have pr : 0 < (r : ℝ) := by exact_mod_cast hr
  have nx : x ≠ 0 := normSq_pos.mp (hx.symm ▸ pr)
  have nw : w ≠ 0 := normSq_pos.mp (hw.symm ▸ pr)
  have antipodal : -x = w := by
    apply (same (neg_ne_zero.mpr nx) nw).mp
    have h := ratio hx hw hr hb
    rw [f] at h
    unfold level at h ⊢
    rw [neg_div, div_neg]
    norm_num at h
    linear_combination -h
  subst w
  have g : (c : ℚ) ^ 2 / r = 3 := by
    have u := ratio hx hy hr ha
    have v := ratio hy hw hr hc
    rw [e] at u
    unfold level at u v
    rw [neg_div, div_neg] at v
    apply Rat.cast_injective (α := ℂ)
    norm_num at u v ⊢
    linear_combination v + u
  have bad := compatible (m := 1) (l := 3) (by decide) (by decide) (by decide) (by decide)
    (show (a : ℚ) ^ 2 / r = ((1 : ℤ) : ℚ) by simpa using e)
    (show (c : ℚ) ^ 2 / r = ((3 : ℤ) : ℚ) by simpa using g)
  omega

private noncomputable def groupAt (w : Fin n → ℂ) (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun j => w i = w j

private lemma member {w : Fin n → ℂ} {i j : Fin n} : j ∈ groupAt w i ↔ w i = w j := by
  simp [groupAt]

private lemma small (inj : Function.Injective z) (hr : 0 < r) (rad : ∀ i, normSq (z i) = r)
    (sq : ∀ i j, normSq (z i - z j) = (d i j : ℝ) ^ 2) (hk : 0 < k) (a : Fin n) :
    (groupAt (fun i => z i ^ k) a).card ≤ 3 := by
  classical
  let s := groupAt (fun i => z i ^ k) a
  have nz (i) : z i ≠ 0 := normSq_pos.mp (by rw [rad]; exact_mod_cast hr)
  by_cases h : s.card ≤ 1
  · exact h.trans (by decide)
  obtain ⟨b, hb, ne⟩ := exists_mem_ne (not_le.mp h) a
  obtain ⟨m, hm, hm', u⟩ :=
    chord (rad a) (rad b) hr (sq a b) (inj.ne ne.symm) hk (member.mp hb)
  let f := fun i => z a / z i
  have fi : Function.Injective f := by
    intro i j e
    have := (div_eq_div_iff (nz i) (nz j)).mp e
    exact inj (mul_left_cancel₀ (nz a) this.symm)
  have sub : s.image f ⊆ {1, z a / z b, z b / z a} := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    by_cases ai : a = i
    · simp [f, ai, div_self (nz i)]
    obtain ⟨l, hl, hl', v⟩ :=
      chord (rad a) (rad i) hr (sq a i) (inj.ne ai) hk (member.mp hi)
    have eq : m = l := by
      rcases compatible hm hm' hl hl' u v with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact (diameter (rad a) (rad b) (rad i) hr (sq a b) (sq a i) (sq b i)
          (by simpa using u) (by simpa using v)).elim
      · exact (diameter (rad a) (rad i) (rad b) hr (sq a i) (sq a b) (sq i b)
          (by simpa using v) (by simpa using u)).elim
    have sameLevel : level (z a) (z i) = level (z a) (z b) := by
      rw [ratio (rad a) (rad i) hr (sq a i), ratio (rad a) (rad b) hr (sq a b), v, u, eq]
    simp only [mem_insert, mem_singleton]
    exact .inr (ratio_eq (nz a) (nz i) (nz a) (nz b) sameLevel)
  rw [← card_image_of_injective s fi]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))

private lemma equal_size {w : Fin n → ℂ} (nz : ∀ i, w i ≠ 0)
    (rows : ∀ i j, ∃ e : Equiv.Perm (Fin n), ∀ t, level (w i) (w t) = level (w j) (w (e t)))
    (i j : Fin n) : (groupAt w i).card = (groupAt w j).card := by
  obtain ⟨e, he⟩ := rows i j
  have matching (t) : t ∈ groupAt w i ↔ e t ∈ groupAt w j := by
    rw [member, member, ← same (nz i) (nz t), ← same (nz j) (nz (e t)), he]
  refine card_bij (fun t _ => e t) (fun t ht => (matching t).mp ht)
    (fun _ _ _ _ h => e.injective h) ?_
  intro x hx
  obtain ⟨t, rfl⟩ := e.surjective x
  exact ⟨t, (matching t).mpr hx, rfl⟩

private lemma at_most_two {S T : ℂ} (hs : S ≠ 0) {x y z : ℂ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (ne : x ≠ y)
    (e : x * T + S / x = y * T + S / y) (f : x * T + S / x = z * T + S / z) :
    x = z ∨ y = z := by
  have pair (u : ℂ) (hu : u ≠ 0) (neq : x ≠ u)
      (h : x * T + S / x = u * T + S / u) : x * u * T = S := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr neq)
    field_simp at h
    linear_combination h
  by_cases eq : x = z
  · exact .inl eq
  have t : T ≠ 0 := right_ne_zero_of_mul ((pair y hy ne e) ▸ hs)
  exact .inr (mul_left_cancel₀ hx (mul_right_cancel₀ t
    ((pair y hy ne e).trans (pair z hz eq f).symm)))

private lemma sizes {w : Fin n → ℂ} (nz : ∀ i, w i ≠ 0) (hs : ∑ i, w i ≠ 0)
    (rows : ∀ i j, ∃ e : Equiv.Perm (Fin n), ∀ t, level (w i) (w t) = level (w j) (w (e t)))
    (a : Fin n) : n = (groupAt w a).card ∨ n = 2 * (groupAt w a).card := by
  let T := ∑ i, (w i)⁻¹
  let S := ∑ i, w i
  have sum (i) : (∑ t, level (w i) (w t)) = w i * T + S / w i := by
    simp only [level, div_eq_mul_inv, T, S, sum_add_distrib, mul_sum, sum_mul]
  have eq (j) : w a * T + S / w a = w j * T + S / w j := by
    obtain ⟨e, he⟩ := rows a j
    rw [← sum a, ← sum j, ← Equiv.sum_comp e (fun t => level (w j) (w t))]
    exact sum_congr rfl fun t _ => he t
  by_cases all : ∀ j, w a = w j
  · have e : groupAt w a = univ := by ext j; simp [member, all j]
    exact .inl (by rw [e, card_univ, Fintype.card_fin])
  push Not at all
  obtain ⟨b, ne⟩ := all
  have cover : groupAt w a ∪ groupAt w b = univ := by
    ext j
    simp only [mem_union, member, mem_univ, iff_true]
    exact at_most_two hs (nz a) (nz b) (nz j) ne (eq b) (eq j)
  have disj : Disjoint (groupAt w a) (groupAt w b) := disjoint_left.mpr fun _ hi hj =>
    ne ((member.mp hi).trans (member.mp hj).symm)
  have h := congrArg Finset.card cover
  rw [card_union_of_disjoint disj, card_univ, Fintype.card_fin, equal_size nz rows b a] at h
  exact .inr (by omega)

private lemma necessary (hn : 1 < n) (p : Possible n) :
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  obtain ⟨p, d, inj, dist, rows⟩ := p
  obtain ⟨z, r, fi, hr, rad, sq⟩ := center hn inj dist rows
  let a : Fin n := ⟨0, by omega⟩
  have nz (i) : z i ≠ 0 := normSq_pos.mp (by rw [rad]; exact_mod_cast hr)
  have nonzero : ∃ k : ℕ, 0 < k ∧ ∑ i, z i ^ k ≠ 0 := by
    by_contra! bad
    apply nz a
    apply isolate fi univ z _ a (mem_univ _)
    intro k
    simpa only [pow_succ', Nat.add_one] using bad (k + 1) (by omega)
  obtain ⟨k, hk, hs⟩ := nonzero
  have eq (i j) : ∃ e : Equiv.Perm (Fin n), ∀ t,
      level (z i ^ k) (z t ^ k) = level (z j ^ k) (z (e t) ^ k) := by
    obtain ⟨e, he⟩ := rows i j
    refine ⟨e, fun t => powers (nz i) (nz t) (nz j) (nz (e t)) ?_ k⟩
    rw [ratio (rad i) (rad t) hr (sq i t), ratio (rad j) (rad (e t)) hr (sq j (e t)), he]
  have := sizes (fun i => pow_ne_zero k (nz i)) hs eq a
  have := small fi hr rad sq hk a
  omega

-- Read cyclic distances forwards from even vertices and backwards from odd ones.
private def orderAt [NeZero n] (i j : Fin n) : Fin n :=
  if i.val % 2 = 0 then j - i else i - j

private lemma realize [NeZero n] (D : ℕ) (x y : Fin n → ℤ) (d : Fin n → ℕ)
    (h : ∀ i j, (x i - x j) ^ 2 + D * (y i - y j) ^ 2 = 4 * (d (orderAt i j) : ℤ) ^ 2 ∧
      (d (orderAt i j) = 0 → i = j)) : Possible n := by
  let p : Fin n → ℂ := fun i => ⟨x i / 2, y i * Real.sqrt D / 2⟩
  have dist (i j) : ‖p i - p j‖ = d (orderAt i j) := by
    have eq : (x i - (x j : ℝ)) ^ 2 + D * (y i - (y j : ℝ)) ^ 2 =
        4 * (d (orderAt i j) : ℝ) ^ 2 := by exact_mod_cast (h i j).1
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im]
    simp only [p]
    linear_combination eq / 4 +
      ((y i : ℝ) - y j) ^ 2 / 4 * Real.sq_sqrt (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  refine ⟨p, fun i j => d (orderAt i j), ?_, dist, ?_⟩
  · intro i j eq
    have e := dist i j
    rw [eq, sub_self, norm_zero] at e
    exact (h i j).2 (by exact_mod_cast e.symm)
  · have inj (i : Fin n) : Function.Injective (orderAt i) := by
      intro a b eq
      unfold orderAt at eq
      split at eq
      · exact sub_left_inj.mp eq
      · exact sub_right_inj.mp eq
    let e (i : Fin n) := Equiv.ofBijective (orderAt i) (Finite.injective_iff_bijective.mp (inj i))
    intro i j
    refine ⟨(e i).trans (e j).symm, fun t => ?_⟩
    change d (e i t) = d (e j ((e j).symm (e i t)))
    rw [Equiv.apply_symm_apply]

public theorem solution (n : ℕ) (hn : 0 < n) :
    Possible n ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · intro p
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
    · exact .inl h.symm
    · exact .inr (necessary h p)
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact realize 3 ![0] ![0] ![0] (by decide +kernel)
  · exact realize 3 ![0, 2] ![0, 0] ![0, 1] (by decide +kernel)
  · exact realize 3 ![0, 2, 1] ![0, 0, 1] ![0, 1, 1] (by decide +kernel)
  · -- A 3 by 4 rectangle, using the horizontal and vertical axes separately.
    exact realize 1 ![0, 6, 6, 0] ![0, 0, 8, 8] ![0, 3, 5, 4] (by decide +kernel)
  · exact realize 3 ![0, 6, 11, 8, -2, -5] ![0, 0, 5, 8, 8, 5] ![0, 3, 7, 8, 7, 5]
      (by decide +kernel)

end Bariz.Turkey.MO2013.P6
