module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Turkey Team Selection Test 2012, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471790p2641363)

## Restatement

For a positive integer $n$ and a rational number $r$, put
$$
S_r(n)=1^r+2^r+\cdots+n^r.
$$
Find all triples $(a,b,c)$ with $a,b$ positive rationals and $c$ a positive
integer such that $S_a(n)=S_b(n)^c$ for every positive integer $n$.

## Solution

**Answer.** $(r,r,1)$ for every positive rational $r$, and $(3,1,2)$.

For $r>0$, compare the area under $y=x^r$ on $[0,n]$ with the sums of
rectangles of width $1$, using the two endpoints of each interval. We get
$$
S_r(n)-n^r\le\frac{n^{r+1}}{r+1}\le S_r(n).
$$
Thus $S_r(n)/n^{r+1}$ tends to $1/(r+1)$. Since $S_a(n)=S_b(n)^c$,
$$
n^{(b+1)c-(a+1)}
=\frac{S_a(n)/n^{a+1}}{(S_b(n)/n^{b+1})^c}
\longrightarrow\frac{(b+1)^c}{a+1}.
$$
A power of $n$ has a finite positive limit only if its exponent is zero.
It follows that $a+1=(b+1)c=(b+1)^c$.

If $c=1$ then $a=b$. Otherwise $(b+1)^{c-1}=c$ is an integer, so $b+1$
must itself be an integer by writing it in lowest terms. Thus $c\ge2^{c-1}$,
which is impossible for $c\ge3$ by induction. Hence $c=2$, $b=1$ and $a=3$.

Finally, $S_1(n)=n(n+1)/2$ and the difference of its squares at $n$ and
$n-1$ is $n^3$. This verifies the remaining triple as well. $\square$
-/

namespace Bariz.Turkey.TST2012.P7

open Finset Filter Topology

@[expose] public noncomputable def S (r : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((i + 1 : ℕ) : ℝ) ^ r

private theorem normalized {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => S r n / (n : ℝ) ^ (r + 1)) atTop (𝓝 (1 / (r + 1))) := by
  have hi : Tendsto (fun n : ℕ => 1 / (r + 1) + 1 / (n : ℝ)) atTop (𝓝 (1 / (r + 1))) := by
    simpa using (tendsto_const_nhds (x := 1 / (r + 1))).add tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : MonotoneOn (fun x : ℝ => x ^ r) (Set.Icc 0 (0 + (n : ℝ))) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy hr.le
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  · have lo := h.integral_le_sum
    rw [integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity), sub_zero] at lo
    simp only [zero_add] at lo
    rw [le_div_iff₀ (by positivity)]
    simpa only [S, div_eq_inv_mul, mul_one] using lo
  · have up := h.sum_le_integral
    rw [integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity), sub_zero] at up
    simp only [zero_add] at up
    have hs : S r n = ∑ i ∈ range (n + 1), (i : ℝ) ^ r := by
      rw [sum_range_succ', Nat.cast_zero, Real.zero_rpow hr.ne', add_zero]
      rfl
    rw [div_le_iff₀ (by positivity), hs, sum_range_succ]
    refine (add_le_add_left up _).trans_eq ?_
    rw [Real.rpow_add hpos, Real.rpow_one]
    field_simp

private theorem power_limit {d L : ℝ} (pos : 0 < L)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ d) atTop (𝓝 L)) :
    d = 0 ∧ L = 1 := by
  have twice : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have h' := h.comp twice
  simp only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow
    (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)] at h'
  have eq := tendsto_nhds_unique h' (h.const_mul (2 ^ d))
  have hd : d = 0 := by
    apply (Real.rpow_right_inj (x := 2) (by norm_num) (by norm_num)).mp
    rw [Real.rpow_zero]
    exact mul_right_cancel₀ pos.ne' (by rw [one_mul]; exact eq.symm)
  rw [hd] at h
  simp only [Real.rpow_zero] at h
  exact ⟨hd, tendsto_nhds_unique h tendsto_const_nhds⟩

private theorem parameters {a b : ℝ} {c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n : ℕ, 0 < n → S a n = S b n ^ c) :
    a + 1 = (b + 1) * c ∧ a + 1 = (b + 1) ^ c := by
  have lim := (normalized ha).div ((normalized hb).pow c) (by positivity)
  have h' : Tendsto (fun n : ℕ => (n : ℝ) ^ ((b + 1) * c - (a + 1)))
      atTop (𝓝 ((1 / (a + 1)) / (1 / (b + 1)) ^ c)) := by
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hS : 0 < S b n := sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr hn.ne')
    simp only [Pi.div_apply]
    rw [h n hn, Real.rpow_sub hn', Real.rpow_mul_natCast hn'.le, div_pow]
    field_simp
  obtain ⟨exp, coeff⟩ := power_limit (by positivity) h'
  rw [div_pow, one_pow, div_eq_one_iff_eq (by positivity), div_eq_div_iff
    (by positivity) (by positivity), one_mul, one_mul] at coeff
  exact ⟨(sub_eq_zero.mp exp).symm, coeff.symm⟩

private theorem rational_root {x : ℚ} (hx : 1 < x) {k : ℕ} (hk : k ≠ 0)
    (eq : x ^ k = ↑(k + 1 : ℕ)) : k = 1 ∧ x = 2 := by
  have den : x.den = 1 := by
    have h := congrArg Rat.den eq
    rw [Rat.den_pow, Rat.den_natCast] at h
    exact (Nat.pow_eq_one.mp h).resolve_right hk
  have two : 2 ≤ x := by
    rw [← Rat.intCast_num_of_den_eq_one den] at hx ⊢
    have : (1 : ℤ) < x.num := by exact_mod_cast hx
    exact_mod_cast (show (2 : ℤ) ≤ x.num by omega)
  have small : 2 ^ k ≤ k + 1 := by
    have h := (pow_le_pow_left₀ (by norm_num) two k).trans_eq eq
    exact_mod_cast h
  have large (n : ℕ) (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [pow_succ]; omega
  have : k = 1 := by
    by_contra h
    exact (large k (by omega)).not_ge small
  subst k
  simpa using eq

private theorem cubes (n : ℕ) : S 3 n = S 1 n ^ 2 := by
  have sum (k : ℕ) : S 1 k = k * ((k : ℝ) + 1) / 2 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      unfold S at ih ⊢
      rw [sum_range_succ, ih, Real.rpow_one, Nat.cast_add, Nat.cast_one]
      ring
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have step : S 3 (n + 1) = S 3 n + ((n : ℝ) + 1) ^ (3 : ℕ) := by
      unfold S
      rw [sum_range_succ, ← Real.rpow_natCast]
      norm_num
    rw [step, ih, sum, sum, Nat.cast_succ]
    ring

public theorem solution {a b : ℚ} {c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ n : ℕ, 0 < n → S a n = S b n ^ c) ↔
      (a = b ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 2) := by
  constructor
  · intro h
    obtain ⟨e, f⟩ := parameters (a := a) (b := b) (by exact_mod_cast ha) (by exact_mod_cast hb) h
    have u : a + 1 = (b + 1) * c := by exact_mod_cast e
    have v : a + 1 = (b + 1) ^ c := by exact_mod_cast f
    cases c with
    | zero => omega
    | succ k =>
      by_cases hk : k = 0
      · subst k
        exact Or.inl ⟨by simpa using u, rfl⟩
      · rw [pow_succ'] at v
        obtain ⟨rfl, eb⟩ := rational_root (show 1 < b + 1 by linarith) hk
          (mul_left_cancel₀ (by positivity) (v.symm.trans u))
        norm_num at u
        exact Or.inr ⟨by linarith, by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) n _
    · rw [pow_one]
    · simpa using cubes n

end Bariz.Turkey.TST2012.P7
