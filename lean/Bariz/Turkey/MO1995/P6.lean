module

public import Mathlib.Data.PNat.Factors
import Mathlib.Data.Multiset.Filter
import Mathlib.Order.Hom.Basic

/-!
# Turkey Mathematical Olympiad 1995, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112711p640342)

## Restatement

Find all surjections $f$ from the positive integers to the positive
integers such that, for all positive integers $m,n$,
$$f(m)\mid f(n)\quad\Longleftrightarrow\quad m\mid n.$$

## Solution

Choose any permutation $\sigma$ of the primes. Replacing every prime
factor by its image, with the same multiplicity, gives
$$f\left(\prod_p p^{e_p}\right)=\prod_p\sigma(p)^{e_p}.$$
This preserves divisibility in both directions, and using $\sigma^{-1}$
gives the inverse.

Conversely, the condition forces injectivity by mutual divisibility.
The longest chain of proper divisibilities ending at $n$ has length
equal to the number of prime factors of $n$ counted with multiplicity.
Indeed, each step adds at least one factor, and we may start at $1$
and add one at a time. The bijection and its inverse preserve these
lengths. In particular $f$ permutes the primes, say by $\sigma$.

The only prime that can divide $f(p^r)$ is $\sigma(p)$, so preservation
of the length gives $f(p^r)=\sigma(p)^r$. Comparing $p^r\mid n$ with
$\sigma(p)^r\mid f(n)$ for every $r$ gives the stated formula. $\square$
-/

namespace Bariz.Turkey.MO1995.P6

open Multiset

private abbrev M := Multiset Nat.Primes

private def factors : ℕ+ ≃ M := PNat.factorMultisetEquiv

private lemma divides {m n : ℕ+} : factors m ≤ factors n ↔ m ∣ n :=
  @PNat.factorMultiset_le_iff m n

private lemma length_le (e : M ≃o M) (s : M) : card s ≤ card (e s) := by
  induction s using Multiset.induction_on with
  | empty => exact Nat.zero_le _
  | cons p s ih =>
    have := card_lt_card (e.lt_iff_lt.mpr (lt_cons_self s p))
    rw [card_cons]
    omega

private lemma length_eq (e : M ≃o M) (s : M) : card (e s) = card s := by
  have h := length_le e.symm (e s)
  rw [e.symm_apply_apply] at h
  exact le_antisymm h (length_le e s)

private lemma permutes (e : M ≃o M) : ∃ σ : Equiv.Perm Nat.Primes,
    ∀ p : Nat.Primes, e {p} = {σ p} := by
  have single (p : Nat.Primes) : ∃ q : Nat.Primes, e {p} = {q} :=
    card_eq_one.mp (length_eq e {p})
  choose g hg using single
  have inj : Function.Injective g := by
    intro p q h
    exact singleton_inj.mp (e.injective (by rw [hg, hg, h]))
  have surj : Function.Surjective g := by
    intro q
    obtain ⟨p, h⟩ := card_eq_one.mp ((length_eq e.symm {q}).trans (card_singleton q))
    exact ⟨p, singleton_inj.mp (by rw [← hg, ← h, e.apply_symm_apply])⟩
  exact ⟨Equiv.ofBijective g ⟨inj, surj⟩, hg⟩

private lemma classify (e : M ≃o M) : ∃ σ : Equiv.Perm Nat.Primes,
    ∀ s : M, e s = s.map σ := by
  obtain ⟨σ, h⟩ := permutes e
  have power (p : Nat.Primes) (r : ℕ) :
      e (replicate r p) = replicate r (σ p) := by
    refine eq_replicate.mpr ⟨(length_eq e _).trans (card_replicate _ _), ?_⟩
    intro q hq
    obtain ⟨t, rfl⟩ := σ.surjective q
    rw [← singleton_le, ← h, e.le_iff_le, singleton_le] at hq
    exact congrArg σ (eq_of_mem_replicate hq)
  refine ⟨σ, fun s ↦ Multiset.ext.mpr fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := σ.surjective q
  rw [count_map_eq_count' σ s σ.injective]
  have eq (r : ℕ) : r ≤ count (σ p) (e s) ↔ r ≤ count p s := by
    rw [le_count_iff_replicate_le, le_count_iff_replicate_le, ← power, e.le_iff_le]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

public theorem solution (f : ℕ+ → ℕ+) :
    (Function.Surjective f ∧ ∀ m n : ℕ+, f m ∣ f n ↔ m ∣ n) ↔
      ∃ σ : Equiv.Perm Nat.Primes, ∀ n : ℕ+,
        (f n).factorMultiset = Multiset.map σ n.factorMultiset := by
  change _ ↔ ∃ σ : Equiv.Perm Nat.Primes, ∀ n, factors (f n) = (factors n).map σ
  constructor
  · rintro ⟨surj, h⟩
    let g : M → M := fun s ↦ factors (f (factors.symm s))
    have ord (s t : M) : g s ≤ g t ↔ s ≤ t := by
      unfold g
      rw [divides, h, ← divides, factors.apply_symm_apply, factors.apply_symm_apply]
    have onto : Function.Surjective g :=
      factors.surjective.comp (surj.comp factors.symm.surjective)
    obtain ⟨σ, rule⟩ := classify (OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g ord) onto)
    refine ⟨σ, fun n ↦ ?_⟩
    have eq : factors (f (factors.symm (factors n))) = (factors n).map σ := rule (factors n)
    rwa [factors.symm_apply_apply] at eq
  · rintro ⟨σ, rule⟩
    constructor
    · intro n
      refine ⟨factors.symm ((factors n).map σ.symm), factors.injective ?_⟩
      rw [rule, factors.apply_symm_apply, map_map, σ.self_comp_symm, map_id]
    · intro m n
      rw [← divides, ← divides, rule, rule, map_le_map_iff σ.injective]

end Bariz.Turkey.MO1995.P6
