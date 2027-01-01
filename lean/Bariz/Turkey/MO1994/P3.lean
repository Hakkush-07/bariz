module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Turkey Mathematical Olympiad 1994, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112311p638052)

## Restatement

Draw $n$ blue lines in the plane, no two parallel and no three
concurrent. Call their pairwise intersections blue points. Join
each pair of blue points that do not already lie on a common blue
line by a red line. A red line meeting a blue line away from the blue points
gives a purple point. What is the maximum number of distinct purple points?

## Solution

The answer is $15\binom n5$. Indeed, a red line is specified by
two disjoint pairs of blue lines. A purple point on it must lie
on a fifth blue line. Given five lines we may choose the fifth
in five ways and split the other four into two pairs in three ways.

We show that all these choices can give different points. Take
blue lines $y=tx-t^2$ with distinct real parameters. The lines
with parameters $a,b$ meet at $(a+b,ab)$, which lies on no third
blue line. Fix the fifth parameter $e$. The signed vertical
difference from its line at this blue point is
$A=(a-e)(b-e)$. Write $B=(c-e)(d-e)$ for the other pair.
If $A\ne B$, the red line meets the fifth line at abscissa
$$
x=\frac{(a+b)B-(c+d)A}{B-A}.
$$

It suffices to show that none of the equalities we want to avoid
is a polynomial identity after clearing denominators. We can then
avoid all of them at once, since a finite product of nonzero
polynomials is nonzero and cannot vanish everywhere over the reals.

To test an identity we may let parameters coincide. Set $e=a=0$
and keep $c,d$ nonzero. The denominator is nonzero and $x=b$.
For any other line with parameter $j$, we may first interchange
$a,b$ so that $b$ and $j$ label different lines. Choosing their
values to be different now gives $x\ne e+j$, so the intersection
need not be a blue point.

Now suppose two choices on the same fifth line give identical
fractions. If the second pairing uses $a$, the same substitution
makes its abscissa the partner of $a$. This forces that partner
to be $b$. The argument works just as well if it uses $b$.
If it uses neither, take $b=2$, one of its four parameters equal
to $2$ and the other three equal to $1$, keeping $c,d$ nonzero.
Its abscissa is then $1$, a contradiction. Thus it contains the
pair $\{a,b\}$ and similarly $\{c,d\}$. Finally a coincidence on
different fifth lines would be a blue point, already excluded.
This proves attainability. $\square$

## Formalization

Choose axes for which no blue line is vertical. A drawing records
five different indices, the first for the fifth line and the
others for the two pairs. The equation for collinearity uses
vertical differences from the fifth line and works for vertical
red lines as well.
-/

namespace Bariz.Turkey.MO1994.P3

open Finset

noncomputable section

variable {n : ℕ}

private abbrev Draw (n : ℕ) := Fin 5 ↪ Fin n

private def key (f : Draw n) : Fin n × Sym2 (Sym2 (Fin n)) :=
  (f 0, s(s(f 1, f 2), s(f 3, f 4)))

/-- The eight orderings of two unordered pairs. -/
private def order : Fin 8 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![0, 1, 2, 4, 3], ![0, 2, 1, 3, 4], ![0, 2, 1, 4, 3],
    ![0, 3, 4, 1, 2], ![0, 3, 4, 2, 1], ![0, 4, 3, 1, 2], ![0, 4, 3, 2, 1]]

private lemma orders : ∀ i, Function.Injective (order i) := by decide

private def relabel (f : Draw n) (i : Fin 8) : Draw n :=
  ⟨fun j => f (order i j), f.injective.comp (orders i)⟩

private lemma relabel_inj (f : Draw n) : Function.Injective (relabel f) := by
  intro i j h
  have ho : Function.Injective order := by decide
  apply ho
  funext k
  exact f.injective (congrArg (fun g : Draw n => g k) h)

private lemma key_relabel (f : Draw n) (i : Fin 8) : key (relabel f i) = key f := by
  have app (j : Fin 5) : relabel f i j = f (order i j) := rfl
  simp only [key, Prod.mk.injEq, Sym2.eq_iff, app, f.injective.eq_iff]
  clear app
  revert i
  decide

private lemma sameDraw (f g : Draw n) (h₀ : g 0 = f 0) (h₁ : g 1 = f 1)
    (h₂ : g 2 = f 2) (h₃ : g 3 = f 3) (h₄ : g 4 = f 4) : f = g := by
  apply Function.Embedding.ext
  intro i
  symm
  fin_cases i <;> assumption

private lemma eight (f : Draw n) : #{g | key g = key f} = 8 := by
  classical
  have permutations : (univ.filter fun g => key g = key f) = univ.image (relabel f) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      simp only [key, Prod.mk.injEq, Sym2.eq_iff] at h
      rcases h with ⟨h₀, h | h⟩ <;> rcases h with ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨c, d⟩ | ⟨c, d⟩⟩
      · exact ⟨0, sameDraw (relabel f 0) g h₀ a b c d⟩
      · exact ⟨1, sameDraw (relabel f 1) g h₀ a b c d⟩
      · exact ⟨2, sameDraw (relabel f 2) g h₀ a b c d⟩
      · exact ⟨3, sameDraw (relabel f 3) g h₀ a b c d⟩
      · exact ⟨4, sameDraw (relabel f 4) g h₀ a b c d⟩
      · exact ⟨5, sameDraw (relabel f 5) g h₀ a b c d⟩
      · exact ⟨6, sameDraw (relabel f 6) g h₀ a b c d⟩
      · exact ⟨7, sameDraw (relabel f 7) g h₀ a b c d⟩
    · rintro ⟨i, rfl⟩
      exact key_relabel f i
  rw [permutations, card_image_of_injective _ (relabel_inj f), card_univ, Fintype.card_fin]

private lemma numberOfKeys (n : ℕ) : Nat.card (Set.range (key (n := n))) = 15 * n.choose 5 := by
  classical
  have total : #(univ : Finset (Draw n)) = ∑ _ ∈ univ.image (key (n := n)), 8 := by
    refine (card_eq_sum_card_image key univ).trans (sum_congr rfl ?_)
    intro k hk
    obtain ⟨f, _, rfl⟩ := mem_image.mp hk
    exact eight f
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose] at total
  rw [← Fintype.coe_image_univ]
  change Nat.card ↥(univ.image (key (n := n))) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  apply Nat.mul_right_cancel (m := 8) (by decide)
  rw [← total, Nat.mul_comm (15 * n.choose 5), ← Nat.mul_assoc]
  rfl

/-- A family of blue lines with its pairwise intersections. -/
public structure Arrangement (n : ℕ) where
  m : Fin n → ℝ
  b : Fin n → ℝ
  slopes : Function.Injective m
  meet : Fin n → Fin n → ℝ × ℝ
  first : ∀ i j, (meet i j).2 = m i * (meet i j).1 + b i
  second : ∀ i j, (meet i j).2 = m j * (meet i j).1 + b j
  third : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (meet i j).2 ≠ m k * (meet i j).1 + b k

namespace Arrangement

variable (L : Arrangement n)

@[expose] public def height (e : Fin n) (P : ℝ × ℝ) := P.2 - (L.m e * P.1 + L.b e)

/-- Collinearity of U,V with the point of abscissa x on line e. -/
@[expose] public def through (e : Fin n) (U V : ℝ × ℝ) (x : ℝ) : Prop :=
  x * (L.height e V - L.height e U) = U.1 * L.height e V - V.1 * L.height e U

@[expose] public def hit (f : Fin 5 ↪ Fin n) (P : ℝ × ℝ) : Prop :=
  L.height (f 0) P = 0 ∧ (∀ j, j ≠ f 0 → L.height j P ≠ 0) ∧
    L.through (f 0) (L.meet (f 1) (f 2)) (L.meet (f 3) (f 4)) P.1

@[expose] public def purple : Set (ℝ × ℝ) := {P | ∃ f : Fin 5 ↪ Fin n, L.hit f P}

private lemma symmetric {i j a b : Fin n} (h : s(i, j) = s(a, b)) :
    L.meet i j = L.meet a b := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  by_cases eq : i = j
  · rw [eq]
  have ne := sub_ne_zero.mpr (L.slopes.ne eq)
  have x : (L.meet i j).1 = (L.meet j i).1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (L.m i - L.m j) * _ = 0 from ?_)).resolve_left ne
    linear_combination L.second i j - L.first i j + L.second j i - L.first j i
  exact Prod.ext x (by rw [L.first, L.second j i, x])

private lemma sameLine {f g : Draw n} (same : key f = key g) {Q : ℝ × ℝ} (h : L.hit g Q) :
    L.hit f Q := by
  obtain ⟨e, pairs⟩ := Prod.mk.inj same
  unfold hit
  rw [e]
  refine ⟨h.1, h.2.1, ?_⟩
  rcases Sym2.eq_iff.mp pairs with ⟨ab, cd⟩ | ⟨ab, cd⟩ <;>
    rw [L.symmetric ab, L.symmetric cd]
  · exact h.2.2
  unfold through
  have eq := h.2.2
  unfold through at eq
  linear_combination -eq

private lemma unique {f : Draw n} {P Q : ℝ × ℝ} (hp : L.hit f P) (hq : L.hit f Q) :
    P = Q := by
  let U := L.meet (f 1) (f 2)
  let V := L.meet (f 3) (f 4)
  let e := f 0
  have nz : L.height e U ≠ 0 :=
    sub_ne_zero.mpr (L.third _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)))
  have ne : U ≠ V := by
    have h := L.third (f 1) (f 2) (f 3) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
    change U.2 ≠ L.m (f 3) * U.1 + L.b (f 3) at h
    intro eq
    rw [eq] at h
    exact h (L.first _ _)
  have den : L.height e V ≠ L.height e U := by
    intro bad
    have h : L.through e U V P.1 := hp.2.2
    unfold through at h
    rw [bad, sub_self, mul_zero, ← sub_mul] at h
    have x := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right nz)
    unfold height at bad
    rw [x] at bad
    exact ne (Prod.ext x (sub_left_inj.mp bad).symm)
  have x : P.1 = Q.1 :=
    mul_right_cancel₀ (sub_ne_zero.mpr den) (hp.2.2.trans hq.2.2.symm)
  refine Prod.ext x ?_
  rw [sub_eq_zero.mp hp.1, sub_eq_zero.mp hq.1, x]

private lemma upper : ∃ r : L.purple → Set.range (key (n := n)), Function.Injective r := by
  choose f hf using (fun P : L.purple => show ∃ f, L.hit f P from P.property)
  refine ⟨fun P => ⟨key (f P), f P, rfl⟩, ?_⟩
  intro P Q eq
  exact Subtype.ext (L.unique (hf P) (L.sameLine (congrArg Subtype.val eq) (hf Q)))

end Arrangement

/- A finite family of nonzero polynomials can be kept nonzero simultaneously. -/

open MvPolynomial

private def Generic (P : (Fin n → ℝ) → Prop) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ ∀ t, eval t p ≠ 0 → P t

private lemma Generic.exists {P : (Fin n → ℝ) → Prop} (h : Generic P) : ∃ t, P t := by
  obtain ⟨p, hp, good⟩ := h
  by_contra! bad
  exact hp (MvPolynomial.funext fun t => by
    rw [map_zero]
    exact of_not_not fun ne => bad t (good t ne))

private lemma Generic.and {P Q : (Fin n → ℝ) → Prop} (hp : Generic P) (hq : Generic Q) :
    Generic (fun t => P t ∧ Q t) := by
  obtain ⟨p, p0, good⟩ := hp
  obtain ⟨q, q0, ok⟩ := hq
  refine ⟨p * q, mul_ne_zero p0 q0, fun t h => ?_⟩
  rw [map_mul] at h
  exact ⟨good t (left_ne_zero_of_mul h), ok t (right_ne_zero_of_mul h)⟩

private lemma Generic.always {P : (Fin n → ℝ) → Prop} (h : ∀ t, P t) : Generic P :=
  ⟨1, one_ne_zero, fun t _ => h t⟩

private lemma Generic.all {ι : Type} [Finite ι] {P : (Fin n → ℝ) → ι → Prop}
    (each : ∀ i, Generic fun t => P t i) : Generic fun t => ∀ i, P t i := by
  classical
  let := Fintype.ofFinite ι
  choose p nonzero good using each
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i), fun t ht i => ?_⟩
  rw [map_prod] at ht
  exact good i t (Finset.prod_ne_zero_iff.mp ht i (mem_univ i))

private lemma avoid (p : MvPolynomial (Fin n) ℝ) {F : (Fin n → ℝ) → ℝ}
    (eq : ∀ t, eval t p = F t) (witness : ∃ t, F t ≠ 0) : Generic fun t => F t ≠ 0 := by
  refine ⟨p, ?_, fun t h => by simpa only [eq t] using h⟩
  obtain ⟨t, ht⟩ := witness
  intro h
  exact ht (by rw [← eq, h, map_zero])

private def den {R : Type} [CommRing R] (f : Draw n) (t : Fin n → R) :=
  (t (f 3) - t (f 0)) * (t (f 4) - t (f 0)) -
    (t (f 1) - t (f 0)) * (t (f 2) - t (f 0))

private def num {R : Type} [CommRing R] (f : Draw n) (t : Fin n → R) :=
  (t (f 1) + t (f 2)) * ((t (f 3) - t (f 0)) * (t (f 4) - t (f 0))) -
    (t (f 3) + t (f 4)) * ((t (f 1) - t (f 0)) * (t (f 2) - t (f 0)))

private lemma excludeBlue (f : Draw n) (j : Fin n) :
    ∃ t : Fin n → ℝ, den f t ≠ 0 ∧ num f t - (t (f 0) + t j) * den f t ≠ 0 := by
  by_cases h : j = f 2
  · subst j
    refine ⟨fun i => if i = f 0 ∨ i = f 2 then 0 else if i = f 1 then 2 else 1, ?_⟩
    norm_num [num, den, f.injective.eq_iff]
  refine ⟨fun i => if i = f 0 ∨ i = f 1 then 0 else if i = f 2 then 2 else 1, ?_⟩
  norm_num [num, den, f.injective.eq_iff, h]
  split <;> norm_num

private def paired (g : Draw n) (a b : Fin n) :=
  s(a, b) = s(g 1, g 2) ∨ s(a, b) = s(g 3, g 4)

/-- Test a proposed identity by setting the fifth parameter and a to zero. -/
private lemma partner (g : Draw n) (a b : Fin n) (ab : a ≠ b) (be : b ≠ g 0)
    (test : ∀ t : Fin n → ℝ, t (g 0) = 0 → t a = 0 → t b = 2 →
      (∀ i, i ≠ g 0 → i ≠ a → t i ≠ 0) → 2 * den g t = num g t) : paired g a b := by
  let t : Fin n → ℝ := fun i => if i = g 0 ∨ i = a then 0 else if i = b then 2 else 1
  have te : t (g 0) = 0 := by simp [t]
  have nz (i) (ie : i ≠ g 0) (ia : i ≠ a) : t i ≠ 0 := by
    simp only [t, ie, ia, or_self, ite_false]
    split <;> norm_num
  have get (i) (hi : t i = 2) : i = b := by
    unfold t at hi
    split_ifs at hi <;> first | assumption | norm_num at hi
  have h := test t te (by simp [t]) (by simp [t, be, ab.symm]) nz
  simp only [den, num, te, sub_zero] at h
  have first (u v w z : Fin n) (wu : w ≠ u) (zu : z ≠ u) (we : w ≠ g 0) (ze : z ≠ g 0)
      (eq : 2 * (t w * t z - t u * t v) =
        (t u + t v) * (t w * t z) - (t w + t z) * (t u * t v)) (ua : u = a) :
      v = b := by
    have zero : t u = 0 := by simp [t, ua]
    rw [zero, zero_mul, zero_add, sub_zero, mul_zero, sub_zero] at eq
    exact get v (mul_right_cancel₀
      (mul_ne_zero (nz w we (ua ▸ wu)) (nz z ze (ua ▸ zu))) eq.symm)
  have flips (u v w z : Fin n) (eq : 2 * (t w * t z - t u * t v) =
      (t u + t v) * (t w * t z) - (t w + t z) * (t u * t v)) (ua : u = a ∨ v = a)
      (diff : w ≠ u ∧ z ≠ u ∧ w ≠ v ∧ z ≠ v ∧ w ≠ g 0 ∧ z ≠ g 0) :
      s(a, b) = s(u, v) := by
    rcases diff with ⟨wu, zu, wv, zv, we, ze⟩
    rcases ua with hu | hv
    · exact Sym2.eq_iff.mpr (.inl ⟨hu.symm, (first u v w z wu zu we ze eq hu).symm⟩)
    rw [mul_comm (t u) (t v), add_comm (t u) (t v)] at eq
    exact Sym2.eq_iff.mpr (.inr ⟨hv.symm, (first v u w z wv zv we ze eq hv).symm⟩)
  by_cases left : g 1 = a ∨ g 2 = a
  · exact .inl (flips _ _ _ _ h left (by norm_num [g.injective.eq_iff]))
  by_cases right : g 3 = a ∨ g 4 = a
  · exact .inr (flips (g 3) (g 4) (g 1) (g 2) (by linear_combination -h) right
      (by norm_num [g.injective.eq_iff]))
  obtain ⟨a₁, a₂⟩ := not_or.mp left
  obtain ⟨a₃, a₄⟩ := not_or.mp right
  exfalso
  by_cases use : g 1 = b ∨ g 2 = b ∨ g 3 = b ∨ g 4 = b
  · rcases use with rfl | rfl | rfl | rfl <;>
      norm_num [t, g.injective.eq_iff, a₁, a₂, a₃, a₄] at h
  push Not at use
  obtain ⟨b₁, b₂, b₃, b₄⟩ := use
  let r : Fin n → ℝ := fun i =>
    if i = g 0 ∨ i = a then 0 else if i = b ∨ i = g 1 then 2 else 1
  have eq := test r (by simp [r]) (by simp [r]) (by simp [r, be, ab.symm]) (by
    intro i ie ia
    simp only [r, ie, ia, or_self, ite_false]
    split <;> norm_num)
  norm_num [den, num, r, g.injective.eq_iff, a₁, a₂, a₃, a₄, b₂, b₃, b₄] at eq

private lemma separate {f g : Draw n} (e : f 0 = g 0) (ne : key f ≠ key g) :
    ∃ t : Fin n → ℝ, num f t * den g t - num g t * den f t ≠ 0 := by
  by_contra! identity
  have h₁ : paired g (f 1) (f 2) := by
    apply partner g _ _ (f.injective.ne (by decide)) (e ▸ f.injective.ne (by decide))
    intro t te ta tb nz
    have h := identity t
    have m := mul_ne_zero
      (nz (f 3) (e ▸ f.injective.ne (by decide)) (f.injective.ne (by decide)))
      (nz (f 4) (e ▸ f.injective.ne (by decide)) (f.injective.ne (by decide)))
    apply mul_left_cancel₀ m
    unfold num den at *
    rw [e, te, ta, tb] at h
    rw [te]
    linear_combination h
  have h₂ : paired g (f 3) (f 4) := by
    apply partner g _ _ (f.injective.ne (by decide)) (e ▸ f.injective.ne (by decide))
    intro t te ta tb nz
    have h := identity t
    have m := mul_ne_zero
      (nz (f 1) (e ▸ f.injective.ne (by decide)) (f.injective.ne (by decide)))
      (nz (f 2) (e ▸ f.injective.ne (by decide)) (f.injective.ne (by decide)))
    apply mul_left_cancel₀ m
    unfold num den at *
    rw [e, te, ta, tb] at h
    rw [te]
    linear_combination -h
  have different : s(f 1, f 2) ≠ s(f 3, f 4) := by norm_num [Sym2.eq_iff, f.injective.eq_iff]
  apply ne
  refine Prod.ext e (Sym2.eq_iff.mpr ?_)
  unfold paired at h₁ h₂
  grind

private lemma parameters (n : ℕ) : ∃ t : Fin n → ℝ,
    (∀ i j, i ≠ j → t i ≠ t j) ∧
    (∀ f : Draw n, den f t ≠ 0) ∧
    (∀ f : Draw n, ∀ j, num f t - (t (f 0) + t j) * den f t ≠ 0) ∧
    (∀ f g : Draw n, f 0 = g 0 → key f ≠ key g →
      num f t * den g t - num g t * den f t ≠ 0) := by
  apply Generic.exists
  refine Generic.and (Generic.all fun i => Generic.all fun j => ?_) ?_
  · by_cases eq : i = j
    · exact Generic.always fun _ h => (h eq).elim
    have h := avoid (X i - X j) (F := fun t : Fin n → ℝ => t i - t j)
      (by simp) ⟨fun x => if x = i then 1 else 0, by simp [Ne.symm eq]⟩
    obtain ⟨p, nz, test⟩ := h
    exact ⟨p, nz, fun t ok _ => sub_ne_zero.mp (test t ok)⟩
  refine Generic.and (Generic.all fun f => ?_) ?_
  · obtain ⟨t, h, _⟩ := excludeBlue f (f 0)
    exact avoid (den f X) (by simp [den]) ⟨t, h⟩
  refine Generic.and (Generic.all fun f => Generic.all fun j => ?_) ?_
  · obtain ⟨t, _, h⟩ := excludeBlue f j
    exact avoid (num f X - (X (f 0) + X j) * den f X) (by simp [num, den]) ⟨t, h⟩
  refine Generic.all fun f => Generic.all fun g => ?_
  by_cases e : f 0 = g 0
  · by_cases same : key f = key g
    · exact Generic.always fun _ _ h => (h same).elim
    have h := avoid (num f X * den g X - num g X * den f X)
      (F := fun t : Fin n → ℝ => num f t * den g t - num g t * den f t)
      (by simp [num, den]) (separate e same)
    obtain ⟨p, nz, good⟩ := h
    exact ⟨p, nz, fun t ht _ _ => good t ht⟩
  exact Generic.always fun _ h => (e h).elim

private def tangents (t : Fin n → ℝ) (inj : Function.Injective t) : Arrangement n where
  m := t
  b i := -(t i) ^ 2
  slopes := inj
  meet i j := (t i + t j, t i * t j)
  first i j := by dsimp; ring
  second i j := by dsimp; ring
  third i j k _ ik jk := by
    intro eq
    dsimp at eq
    apply mul_ne_zero (sub_ne_zero.mpr (inj.ne ik)) (sub_ne_zero.mpr (inj.ne jk))
    linear_combination eq

private lemma lower (n : ℕ) :
    ∃ L : Arrangement n, Nat.card (Set.range (key (n := n))) ≤ Nat.card L.purple := by
  obtain ⟨t, distinct, nz, blue, separatePairs⟩ := parameters n
  have inj : Function.Injective t := fun i j h => of_not_not (fun ne => distinct i j ne h)
  let L := tangents t inj
  let x := fun f : Draw n => num f t / den f t
  let P := fun f : Draw n => (x f, t (f 0) * x f - t (f 0) ^ 2)
  have hit (f : Draw n) : L.hit f (P f) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [Arrangement.height, P, L, tangents, sub_eq_add_neg]
    · intro j ne h
      have eq : t (f 0) * x f - t (f 0) ^ 2 - (t j * x f + -(t j) ^ 2) = 0 := h
      have diff : x f = t (f 0) + t j := by
        apply sub_eq_zero.mp
        have nj := sub_ne_zero.mpr (inj.ne ne)
        apply (mul_eq_zero.mp (show (t j - t (f 0)) * _ = 0 from ?_)).resolve_left nj
        linear_combination -eq
      exact blue f j (sub_eq_zero.mpr ((div_eq_iff (nz f)).mp diff))
    · have gap (i j : Fin n) :
          L.height (f 0) (L.meet i j) = (t i - t (f 0)) * (t j - t (f 0)) := by
        simp only [L, tangents, Arrangement.height]
        ring
      unfold Arrangement.through
      rw [gap, gap]
      exact div_mul_cancel₀ (num f t) (nz f)
  have unique (f g : Draw n) (eq : P f = P g) : key f = key g := by
    have same : f 0 = g 0 := by
      by_contra ne
      exact (hit g).2.1 (f 0) ne (eq ▸ (hit f).1)
    by_contra different
    have eqx : num f t / den f t = num g t / den g t := congrArg Prod.fst eq
    exact separatePairs f g same different
      (sub_eq_zero.mpr ((div_eq_div_iff (nz f) (nz g)).mp eqx))
  obtain ⟨r, hr⟩ := L.upper
  let := Finite.of_injective r hr
  choose rep hrep using (fun k : Set.range (key (n := n)) => k.property)
  refine ⟨L, Nat.card_le_card_of_injective
    (fun k => (⟨P (rep k), rep k, hit _⟩ : L.purple)) ?_⟩
  intro k l eq
  exact Subtype.ext ((hrep k).symm.trans ((unique _ _ (congrArg Subtype.val eq)).trans (hrep l)))

public theorem solution (n : ℕ) :
    IsGreatest {m : ℕ | ∃ L : Arrangement n, Nat.card L.purple = m} (15 * n.choose 5) := by
  rw [← numberOfKeys]
  have bound (L : Arrangement n) : Nat.card L.purple ≤ Nat.card (Set.range (key (n := n))) := by
    obtain ⟨r, hr⟩ := L.upper
    exact Nat.card_le_card_of_injective r hr
  constructor
  · obtain ⟨L, h⟩ := lower n
    exact ⟨L, (bound L).antisymm h⟩
  · rintro m ⟨L, rfl⟩
    exact bound L

end

end Bariz.Turkey.MO1994.P3
