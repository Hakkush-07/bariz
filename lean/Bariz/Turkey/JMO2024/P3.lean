module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Fin.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Junior Mathematical Olympiad 2024, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3466029p33505451)

## Restatement

Let $n\ge 2$ be an integer and let $a_1,\ldots,a_n$ be distinct positive
real numbers. A country has $n$ cities $C_1,\ldots,C_n$. Between any two
cities $C_i,C_j$ there are flights in both directions, each costing $a_i+a_j$.
A traveler pays strictly more for each flight than for the preceding one.
What is the maximum number of flights the traveler can take?

## Solution

**Answer.** $2n-3$.

The same answer holds for any distinct real weights, even if some are zero or
negative.
Number the cities in order of increasing $a_i$, using ranks $0,1,\ldots,n-1$.
In comparing consecutive flights $i \to j \to k$, the middle city's weight cancels.
$$
a_i+a_j < a_j+a_k \iff i < k \iff i+j < j+k.
$$
Thus the sums of the endpoint ranks strictly increase along the route. Since the two
endpoints are distinct, these sums range from $0+1=1$ to $(n-2)+(n-1)=2n-3$.
This gives at most $2n-3$ flights.

To attain the bound, visit the pairs $(k+1,k)$ in order for $k=0,\ldots,n-2$.
For example, with four cities the route is $1,0,2,1,3,2$. Within each pair the rank
sum is $2k+1$. From that pair to the next, the traveler goes from $k$ to $k+2$,
giving $2k+2$. Thus the rank sums run through $1,2,\ldots,2n-3$ in order. $\square$
-/

namespace Bariz.Turkey.JMO2024.P3

variable {n m : ℕ}

/-- A route with $m$ flights lists $m+1$ cities. Flight $i$ goes from stop $i$ to stop $i+1$.
Only consecutive cities must differ. -/
@[expose] public def ValidRoute (a : Fin n → ℝ) (r : Fin (m + 1) → Fin n) : Prop :=
  (∀ i : Fin m, r i.castSucc ≠ r i.succ) ∧
    StrictMono (fun i : Fin m => a (r i.castSucc) + a (r i.succ))

/-- Here the route lists ranks. Add them as natural numbers so the sum cannot wrap around. -/
def rankSum (r : Fin (m + 1) → Fin n) (i : Fin m) : ℕ :=
  (r i.castSucc).val + (r i.succ).val

/-- If `city` takes each rank to its city, we can compare consecutive fares by ranks alone. -/
lemma valid_iff_rank_sums {a : Fin n → ℝ} (city : Equiv.Perm (Fin n))
    (sorted : StrictMono (a ∘ city)) (r : Fin (m + 1) → Fin n) :
    ValidRoute a (city ∘ r) ↔
      (∀ i : Fin m, r i.castSucc ≠ r i.succ) ∧ StrictMono (rankSum r) := by
  unfold ValidRoute
  apply and_congr
  · simp
  · cases m with
    | zero => simp [StrictMono]
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ, Fin.strictMono_iff_lt_succ]
      apply forall_congr'
      intro t
      let i := r t.castSucc.castSucc
      let j := r t.castSucc.succ
      let k := r t.succ.succ
      let b := a ∘ city
      change b i + b j < b j + b k ↔ i.val + j.val < j.val + k.val
      rw [add_comm (b i), add_lt_add_iff_left, add_comm i.val, add_lt_add_iff_left]
      exact sorted.lt_iff_lt

lemma flight_bound (r : Fin (m + 1) → Fin n)
    (different : ∀ i : Fin m, r i.castSucc ≠ r i.succ) (increasing : StrictMono (rankSum r)) :
    m ≤ 2 * n - 3 := by
  -- Each flight uses a different integer in the interval [1, 2n - 3].
  have bounds (i : Fin m) : rankSum r i ∈ Finset.Icc 1 (2 * n - 3) := by
    have := different i
    rw [Finset.mem_Icc, rankSum]
    omega
  have count : (Finset.univ : Finset (Fin m)).card ≤ (Finset.Icc 1 (2 * n - 3)).card :=
    Finset.card_le_card_of_injOn (rankSum r) (fun i _ => bounds i) increasing.injective.injOn
  simpa using count

/-- At stops $2k$ and $2k+1$ visit ranks $k+1$ and $k$, respectively. -/
def zigzag (hn : 2 ≤ n) (i : Fin (2 * n - 3 + 1)) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val / 2 + 1 else i.val / 2, by split <;> omega⟩

lemma zigzag_flight (hn : 2 ≤ n) (i : Fin (2 * n - 3)) :
    zigzag hn i.castSucc ≠ zigzag hn i.succ ∧ rankSum (zigzag hn) i = i.val + 1 := by
  simp only [rankSum, zigzag, Fin.val_castSucc, Fin.val_succ, ne_eq, Fin.mk.injEq]
  split_ifs <;> omega

/-- Only the ordering of the city weights matters. -/
public theorem max_flights (hn : 2 ≤ n) (a : Fin n → ℝ) (distinct : Function.Injective a) :
    IsGreatest {m : ℕ | ∃ r : Fin (m + 1) → Fin n, ValidRoute a r} (2 * n - 3) := by
  let city := Tuple.sort a
  have sorted : StrictMono (a ∘ city) :=
    (Tuple.monotone_sort a).strictMono_of_injective (distinct.comp city.injective)
  constructor
  · -- Visit the cities in zigzag order to attain the bound.
    refine ⟨city ∘ zigzag hn, (valid_iff_rank_sums city sorted _).mpr ?_⟩
    refine ⟨fun i => (zigzag_flight hn i).1, ?_⟩
    intro i j hij
    rw [(zigzag_flight hn i).2, (zigzag_flight hn j).2]
    exact Nat.succ_lt_succ hij
  · -- Convert an arbitrary route back to ranks.
    rintro m ⟨route, valid⟩
    let r := city.symm ∘ route
    have recover : city ∘ r = route := funext fun i => city.apply_symm_apply (route i)
    rw [← recover, valid_iff_rank_sums city sorted] at valid
    exact flight_bound r valid.1 valid.2

public theorem solution (hn : 2 ≤ n) (a : Fin n → ℝ)
    (distinct : Function.Injective a) (_positive : ∀ i, 0 < a i) :
    IsGreatest {m : ℕ | ∃ r : Fin (m + 1) → Fin n, ValidRoute a r} (2 * n - 3) :=
  max_flights hn a distinct

end Bariz.Turkey.JMO2024.P3
