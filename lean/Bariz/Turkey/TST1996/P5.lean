module

public import Mathlib.Data.Set.Disjoint
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1996, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433853p2451152)

## Restatement

For integers $a,b$, let
$$S_{a,b}=\{n^2+an+b\mid n\in\mathbb Z\}.$$
Find the maximum number of pairwise disjoint sets of this form.

## Solution

The maximum is $2$. Indeed, every element of $S_{1,0}$ is even
and every element of $S_{1,1}$ is odd.

A shift of $n$ puts any such set in one of the forms
$$A_k=\{n^2+k\},\qquad B_k=\{n^2+n+k\}.$$
Every $A_k$ meets every $B_l$, by taking $n=k-l$ in both.
Two sets $B_k,B_l$ meet whenever $l-k$ is even, since consecutive
values of $n^2+n$ differ by $2n$.

Two sets $A_k,A_l$ meet whenever $l-k$ is odd or divisible by $4$, by
$$(n+1)^2-n^2=2n+1,\qquad (n+1)^2-(n-1)^2=4n.$$
Thus disjoint $A$ sets have offsets differing by $2$ modulo $4$.
Three offsets cannot have this property pairwise. Nor can three offsets
have pairwise opposite parities for the $B$ sets. $\square$
-/

namespace Bariz.Turkey.TST1996.P5

public def S (a b : ℤ) : Set ℤ := Set.range fun n : ℤ ↦ n ^ 2 + a * n + b

private lemma normalize (a b : ℤ) :
    ∃ e k : ℤ, (e = 0 ∨ e = 1) ∧ ∀ x : ℤ, x ^ 2 + e * x + k ∈ S a b := by
  let q := a / 2
  refine ⟨a - 2 * q, q ^ 2 - a * q + b, by unfold q; omega, fun x ↦ ⟨x - q, ?_⟩⟩
  ring

private def color (e k : ℤ) : Fin 2 :=
  ⟨((if e = 0 then k / 2 else k) % 2).toNat, by omega⟩

private lemma meet {e f k l : ℤ} (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (eq : color e k = color f l) :
    ∃ x y : ℤ, x ^ 2 + e * x + k = y ^ 2 + f * y + l := by
  have h := congrArg Fin.val eq
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · change (k / 2 % 2).toNat = (l / 2 % 2).toNat at h
    rcases (show (∃ t : ℤ, l = k + 4 * t) ∨ (∃ t : ℤ, l = k + 2 * t + 1) by
      by_cases even : 2 ∣ l - k
      · exact Or.inl ⟨(l - k) / 4, by omega⟩
      · exact Or.inr ⟨(l - k) / 2, by omega⟩) with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t + 1, t - 1, by ring⟩
    · exact ⟨t + 1, t, by ring⟩
  · exact ⟨k - l, k - l, by ring⟩
  · exact ⟨l - k, l - k, by ring⟩
  · change (k % 2).toNat = (l % 2).toNat at h
    obtain ⟨t, rfl⟩ : ∃ t : ℤ, l = k + 2 * t := ⟨(l - k) / 2, by omega⟩
    exact ⟨t, t - 1, by ring⟩

public theorem solution : IsGreatest {m : ℕ | ∃ a b : Fin m → ℤ,
    ∀ i j, i ≠ j → Disjoint (S (a i) (b i)) (S (a j) (b j))} 2 := by
  constructor
  · refine ⟨fun _ ↦ 1, fun i ↦ i.val, fun i j ne ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    have dx := Int.two_dvd_mul_add_one x
    have dy := Int.two_dvd_mul_add_one y
    simp only [sq, one_mul] at h
    rw [mul_add, mul_one] at dx dy
    omega
  · rintro m ⟨a, b, dis⟩
    choose e k he hmem using fun i ↦ normalize (a i) (b i)
    have inj : Function.Injective fun i ↦ color (e i) (k i) := by
      intro i j h
      by_contra ne
      obtain ⟨x, y, eq⟩ := meet (he i) (he j) h
      exact Set.disjoint_left.mp (dis i j ne) (hmem i x) (eq.symm ▸ hmem j y)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end Bariz.Turkey.TST1996.P5
