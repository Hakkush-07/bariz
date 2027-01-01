module

public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Team Selection Test 2011, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419821p2370460)

## Restatement

Let $p$ be a prime and $n$ a positive integer. How many functions
$f:\mathbb Z/p^n\mathbb Z\to\mathbb Z/p^n\mathbb Z$ satisfy
$$f(a)+f(b)=f(a+b+pab)$$
for all $a,b\in\mathbb Z/p^n\mathbb Z$?

## Solution

The answer is $p^n$. Write $a*b=a+b+pab$. This operation is commutative, has
identity $0$ and is associative, since
$$(a*b)*c=a+b+c+p(ab+bc+ca)+p^2abc.$$
Also $1+pa$ is a unit modulo $p^n$, so $a$ has inverse $-a/(1+pa)$.

Thus we are counting homomorphisms from an abelian group of order $p^n$
to a cyclic group of the same order. By the structure theorem for finite
abelian groups, the first group is a product of cyclic groups. For each
factor of order $d$, its generator can be sent to any solution of $dx=0$
in $\mathbb Z/p^n\mathbb Z$. There are exactly $d$ choices since $d\mid p^n$.
Multiplying over the factors gives $p^n$. $\square$
-/

namespace Bariz.Turkey.TST2011.P9

private structure Circle (p n : ℕ) where
  val : ZMod (p ^ n)

variable {p n : ℕ}

private lemma unit (x : ZMod (p ^ n)) : IsUnit (1 + p * x) := by
  apply IsNilpotent.isUnit_one_add
  exact ⟨n, by rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩

private lemma ext {a b : Circle p n} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  exact congrArg Circle.mk h

private instance : Mul (Circle p n) :=
  ⟨fun a b ↦ ⟨a.val + b.val + p * a.val * b.val⟩⟩

private instance : One (Circle p n) := ⟨⟨0⟩⟩

private lemma mul_val (a b : Circle p n) :
    (a * b).val = a.val + b.val + p * a.val * b.val := rfl

private lemma one_val : (1 : Circle p n).val = 0 := rfl

private noncomputable instance : CommGroup (Circle p n) where
  inv a := ⟨-a.val * ↑(unit a.val).unit⁻¹⟩
  mul_assoc _ _ _ := by apply ext; simp only [mul_val]; ring
  one_mul _ := by apply ext; simp only [mul_val, one_val]; ring
  mul_one _ := by apply ext; simp only [mul_val, one_val]; ring
  mul_comm _ _ := by apply ext; simp only [mul_val]; ring
  inv_mul_cancel a := by
    apply ext
    simp only [mul_val, one_val]
    linear_combination -a.val * (unit a.val).mul_val_inv

private noncomputable def congruence :
    {f : ZMod (p ^ n) → ZMod (p ^ n) //
      ∀ a b, f a + f b = f (a + b + p * a * b)} ≃
      (Circle p n →* Multiplicative (ZMod (p ^ n))) where
  toFun f := MonoidHom.mk' (fun a ↦ .ofAdd (f.val a.val))
    (fun a b ↦ congrArg Multiplicative.ofAdd (f.property a.val b.val).symm)
  invFun g := ⟨fun a ↦ (g ⟨a⟩).toAdd, fun a b ↦
    congrArg Multiplicative.toAdd (g.map_mul ⟨a⟩ ⟨b⟩).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- A cyclic group of order N contains a primitive d-th root for each d dividing N.
private lemma enough (N : ℕ) : HasEnoughRootsOfUnity (Multiplicative (ZMod N)) N where
  prim := by
    refine ⟨.ofAdd 1, ?_⟩
    simpa only [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] using
      IsPrimitiveRoot.orderOf (Multiplicative.ofAdd (1 : ZMod N))
  cyc := by
    have : IsCyclic (Multiplicative (ZMod N))ˣ :=
      isCyclic_of_injective (Units.coeHom _) Units.val_injective
    infer_instance

public theorem solution (hp : p.Prime) (_hn : 0 < n) :
    Nat.card {f : ZMod (p ^ n) → ZMod (p ^ n) //
      ∀ a b, f a + f b = f (a + b + p * a * b)} = p ^ n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : Circle p n ≃ ZMod (p ^ n) := ⟨Circle.val, Circle.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Finite (Circle p n) := Finite.of_equiv _ e.symm
  have size : Nat.card (Circle p n) = p ^ n := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have dvd : Monoid.exponent (Circle p n) ∣ p ^ n := size ▸ Group.exponent_dvd_nat_card
  have := enough (p ^ n)
  have := HasEnoughRootsOfUnity.of_dvd (Multiplicative (ZMod (p ^ n))) dvd
  exact (Nat.card_congr congruence).trans <|
    (Nat.card_congr MonoidHom.toHomUnitsMulEquiv.toEquiv).trans <|
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Circle p n)
        (Multiplicative (ZMod (p ^ n)))).trans size

end Bariz.Turkey.TST2011.P9
