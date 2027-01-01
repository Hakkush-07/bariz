module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Turkey Team Selection Test 1998, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h449176p2527946)

## Restatement

Let $n$ be a positive integer and let $f$ be a polynomial in $n$ variables
with integer coefficients and total degree less than $n$. Prove that the
number of integer tuples
$(x_1,\ldots,x_n)$ with $0\le x_i<13$ and $f(x_1,\ldots,x_n)\equiv0\pmod{13}$
is divisible by $13$.

## Solution

Reduce the coefficients modulo $13$ and work in $\mathbb F_{13}$. By Fermat's
little theorem the number in question is congruent to
$$
\sum_{x\in\mathbb F_{13}^n} (1-f(x)^{12}).
$$
Each monomial in the summand has degree less than $12n$, so some variable
has exponent $e<12$. Summing over that variable gives zero. Indeed, for
$e=0$ the sum is $13$, and for $1\le e<12$ multiplying all field elements
by a generator of $\mathbb F_{13}^\times$ multiplies the sum by a factor
different from $1$ while leaving its value unchanged. Thus the entire
sum vanishes. $\square$

## Formalization

We identify the allowed coordinates with their residue classes. After checking
that reduction preserves the degree bound we apply the Chevalley–Warning theorem.
-/

namespace Bariz.Turkey.TST1998.P6

open MvPolynomial

public theorem solution {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (h : f.totalDegree < n) :
    13 ∣ Fintype.card {x : Fin n → ZMod 13 //
      eval x (MvPolynomial.map (Int.castRingHom (ZMod 13)) f) = 0} := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply char_dvd_card_solutions
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (Finset.sup_mono (support_map_subset _ f)) h

end Bariz.Turkey.TST1998.P6
