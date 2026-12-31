module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Turkey Olympic Revenge 2025, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3635506p35695156)

## Restatement

Let $\sigma(m)$ be the sum of the positive integer divisors of $m$. Find all
polynomials $P$ with positive integer coefficients for which there exist a
polynomial $Q\not\equiv\pm1$ with integer coefficients and a polynomial $R$
with positive integer coefficients such that
$$
\sigma(P(n))\mid Q(n)^{R(n)}-1
$$
for every positive integer $n$.

Proposed by bin_sherlo

## Solution

**Answer.** All positive constants. Indeed, if $P=c$, take $Q=\sigma(c)+1$ and $R=1$.

Suppose that $P$ is nonconstant. We first find a fixed prime $p$ and a positive
integer $d$ such that $v_p(P(n))$ can take every value $dt$ with $t\ge1$.

**Choosing the prime.** Arbitrarily large primes divide values of $P$. In fact,
put $a=P(1)$ and $n=1+aB!$. Then $P(n)=a(1+kB!)$ for some positive integer $k$,
and every prime divisor of $1+kB!$ exceeds $B$.

Among nonzero integer polynomials $F$ such that arbitrarily large primes divide
both $F(n)$ and $P(n)$ for some positive $n$, take one of least degree.
Clearly $F$ is nonconstant. Divide out as many factors of $F$ from $P$ as possible
over the rationals and clear denominators, obtaining
$$
bP=F^dG,\qquad cG=HF+S,\qquad 0\ne S,\quad\deg S<\deg F,
$$
where $b,c$ are nonzero integers and the polynomials have integer coefficients.

By minimality, neither $S$ nor $F'$ shares arbitrarily large prime divisors with
$P$ at the same argument. So we can choose a prime $p$ and $x>0$ with
$p\mid P(x),F(x)$ but $p\nmid bS(x)F'(x)$. Thus $p\nmid G(x)$ and $d>0$.

Starting at $x$, if $p^j\mid F(y)$ for $j\ge1$, then
$$
\frac{F(y+up^j)}{p^j}\equiv\frac{F(y)}{p^j}+uF'(y)\pmod p.
$$
Since $y\equiv x\pmod p$, we can make the right side zero to continue lifting
or one to stop. Hence for every $t\ge1$ we can get $v_p(F(y))=t$, giving
$v_p(P(y))=dt$.

**Forcing divisors of $\sigma$.** Take a prime $\ell>\max(p,d)$ and a prime
divisor $q$ of $1+p+\dots+p^{\ell-1}$. We have $p^\ell\equiv1\pmod q$.
If $p\equiv1\pmod q$, then $q=\ell$, which is impossible since $1<p<\ell$.
Thus $p$ has order $\ell$ modulo $q$, so $q>\ell$.

Fix positive integers $a,k$. Since $\gcd(d,\ell q^k)=1$, choose $t>0$ with
$\ell q^k\mid dt+1$. Having found $y$ with $v_p(P(y))=dt$, choose $n>0$ by
the Chinese remainder theorem so that
$$
n\equiv y\pmod{p^{dt+1}},\qquad n\equiv a\pmod{q^k}.
$$
Then $v_p(P(n))=dt$ as well. Raising a number congruent to one modulo $q^j$
to the $q$th power gives one modulo $q^{j+1}$ for $j\ge1$, by the binomial
theorem. Starting with $p^\ell$, we obtain
$$
q^k\mid p^{dt+1}-1,\qquad
q^k\mid \frac{p^{dt+1}-1}{p-1}=\sigma(p^{dt})\mid\sigma(P(n)).
$$

**Finishing.** We now have $Q(a)^{R(n)}\equiv1\pmod{q^k}$, so $Q(a)$ is
invertible modulo $q^k$. Its order divides both $R(n)$ and
$\varphi(q^k)=q^{k-1}(q-1)$. Since $R(n)\equiv R(a)\pmod{q^k}$,
$$
Q(a)^{(q-1)R(a)}\equiv1\pmod{q^k}.
$$
This holds for every $k$, so $Q(a)^{(q-1)R(a)}=1$. Thus $Q(a)=\pm1$ for all
positive integers $a$. Consequently $Q^2-1$ has infinitely many roots, forcing
$Q\equiv\pm1$, a contradiction. $\square$
-/

namespace Bariz.Turkey.Revenge2025.P2

open Polynomial
open scoped ArithmeticFunction.sigma

@[expose] public def PositiveCoefficients (P : ℕ[X]) : Prop :=
  ∀ i ≤ P.natDegree, 0 < P.coeff i

@[expose] public def Admissible (P : ℕ[X]) : Prop :=
  PositiveCoefficients P ∧ ∃ (Q : ℤ[X]) (R : ℕ[X]),
    Q ≠ 1 ∧ Q ≠ -1 ∧ PositiveCoefficients R ∧
    ∀ n : ℕ, 0 < n → (σ 1 (P.eval n) : ℤ) ∣ Q.eval (n : ℤ) ^ R.eval n - 1

/-! ### Prime divisors of a nonconstant polynomial -/

private def Frequent (P F : ℤ[X]) : Prop :=
  ∀ B : ℕ, ∃ p n : ℕ, p.Prime ∧ B < p ∧ 0 < n ∧
    (p : ℤ) ∣ P.eval n ∧ (p : ℤ) ∣ F.eval n

private lemma eval_diff (F : ℤ[X]) {x y m : ℤ} (h : m ∣ x - y) :
    m ∣ F.eval x - F.eval y := by
  obtain ⟨u, hu⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add y (x - y)
  rw [add_sub_cancel] at hu
  rw [← hu, add_sub_cancel_right]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _)
    (dvd_mul_of_dvd_right h _)

private lemma map_eval_nat (P : ℕ[X]) (x : ℕ) :
    (P.map (Nat.castRingHom ℤ)).eval (x : ℤ) = ↑(P.eval x) :=
  eval_map_apply (Nat.castRingHom ℤ) x

private lemma schur (P : ℕ[X]) (hP : P.natDegree ≠ 0) (hp : 0 < P.eval 1) :
    Frequent (P.map (Nat.castRingHom ℤ)) (P.map (Nat.castRingHom ℤ)) := by
  intro B
  let a := P.eval 1
  let n := 1 + a * B.factorial
  have ha : 0 < a := hp
  have hn : a < n := by
    have := Nat.le_mul_of_pos_right a (Nat.factorial_pos B)
    omega
  have hP0 : P ≠ 0 := by rintro rfl; simp at hp
  have hle : a < P.eval n := by
    rw [eval_eq_sum_range]
    refine lt_of_lt_of_le (hn.trans_le (Nat.le_self_pow hP n)) ?_
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree)))
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP0))
  have hd : a * B.factorial ∣ P.eval n - a := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hle.le]
    exact (show ((a * B.factorial : ℕ) : ℤ) ∣ ↑(P.eval n) - ↑(P.eval 1) by
      rw [← map_eval_nat, ← map_eval_nat]
      apply eval_diff
      simp [n])
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  obtain ⟨p, hprime, hdiv⟩ := Nat.exists_prime_and_dvd
    (show 1 + B.factorial * k ≠ 1 by
      have := Nat.mul_pos (Nat.factorial_pos B) (Nat.pos_of_ne_zero hk0)
      omega)
  have big : B < p := by
    by_contra! h
    have := (Nat.dvd_add_left (dvd_mul_of_dvd_left (hprime.dvd_factorial.mpr h) k)).mp hdiv
    exact hprime.not_dvd_one this
  have ep : P.eval n = a * (1 + B.factorial * k) := by
    rw [mul_add, mul_one, ← mul_assoc, ← hk]
    omega
  have hv : (p : ℤ) ∣ (P.map (Nat.castRingHom ℤ)).eval (n : ℤ) := by
    rw [map_eval_nat, Int.natCast_dvd_natCast, ep]
    exact dvd_mul_of_dvd_right hdiv _
  exact ⟨p, n, hprime, big, by omega, hv, hv⟩

/-- Clear denominators while dividing a polynomial by F. -/
private lemma divide (F : ℤ[X]) (hF : F.natDegree ≠ 0) (G : ℤ[X]) :
    ∃ (a : ℤ) (Q S : ℤ[X]), a ≠ 0 ∧ C a * G = Q * F + S ∧ S.natDegree < F.natDegree := by
  by_cases h : G.natDegree < F.natDegree
  · exact ⟨1, 0, G, one_ne_zero, by simp, h⟩
  have hg : G ≠ 0 := by rintro rfl; simp at h; omega
  have hf : F ≠ 0 := by rintro rfl; simp at hF
  let T := C G.leadingCoeff * X ^ (G.natDegree - F.natDegree)
  let S := C F.leadingCoeff * G - T * F
  have cf := leadingCoeff_ne_zero.mpr hf
  have cg := leadingCoeff_ne_zero.mpr hg
  have ht : T ≠ 0 := mul_ne_zero (C_ne_zero.mpr cg) (pow_ne_zero _ X_ne_zero)
  have lt : S.natDegree < G.natDegree := by
    by_cases hz : S = 0
    · rw [hz, natDegree_zero]; omega
    rw [natDegree_lt_iff_degree_lt hz, ← natDegree_C_mul (p := G) cf,
      ← degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr cf) hg)]
    apply degree_sub_lt_left _ (mul_ne_zero (C_ne_zero.mpr cf) hg)
    · simp only [T, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, one_mul, mul_comm]
    · rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr cf) hg),
        degree_eq_natDegree (mul_ne_zero ht hf), natDegree_C_mul cf, natDegree_mul ht hf]
      simp only [T, natDegree_C_mul cg, natDegree_X_pow, Nat.sub_add_cancel (le_of_not_gt h)]
  obtain ⟨a, Q, R, ha, e, hr⟩ := divide F hF S
  refine ⟨a * F.leadingCoeff, Q + C a * T, R, mul_ne_zero ha cf, ?_, hr⟩
  rw [map_mul]
  unfold S at e
  rw [mul_sub] at e
  rw [add_mul, add_right_comm, ← e]
  ring
termination_by G.natDegree

private lemma remove_factors (F P : ℤ[X]) (hF : F.natDegree ≠ 0) (hP : P ≠ 0) :
    ∃ (G S : ℤ[X]) (a b : ℤ) (d : ℕ) (Q : ℤ[X]), a ≠ 0 ∧
      C a * P = F ^ d * G ∧ S ≠ 0 ∧ S.natDegree < F.natDegree ∧ C b * G = Q * F + S := by
  classical
  let good (k : ℕ) := ∃ (G : ℤ[X]) (a : ℤ) (d : ℕ),
    G.natDegree = k ∧ a ≠ 0 ∧ C a * P = F ^ d * G
  have hex : ∃ k, good k := ⟨_, P, 1, 0, rfl, one_ne_zero, by simp⟩
  obtain ⟨G, a, d, hg, ha, e⟩ := Nat.find_spec hex
  obtain ⟨b, Q, S, hb, eq, hs⟩ := divide F hF G
  refine ⟨G, S, a, b, d, Q, ha, e, ?_, hs, eq⟩
  intro hz
  rw [hz, add_zero] at eq
  have e' : C (b * a) * P = F ^ (d + 1) * Q := by
    rw [map_mul, mul_assoc, e, mul_left_comm, eq, pow_succ]
    ring
  have hq : Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at e'
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hb ha)) hP e'
  have hf : F ≠ 0 := by rintro rfl; simp at hF
  have := Nat.find_min' hex (m := Q.natDegree) ⟨Q, b * a, d + 1, rfl, mul_ne_zero hb ha, e'⟩
  have := congrArg natDegree eq
  rw [natDegree_C_mul hb, natDegree_mul hq hf] at this
  omega

private lemma large_simple_root (P : ℤ[X]) (hP : P ≠ 0) (freq : Frequent P P) :
    ∃ (F G : ℤ[X]) (a : ℤ) (p n d : ℕ), p.Prime ∧ 0 < n ∧ 0 < d ∧
      C a * P = F ^ d * G ∧ (p : ℤ) ∣ F.eval n ∧
      ¬ (p : ℤ) ∣ F.derivative.eval n ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ G.eval n := by
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F.natDegree = k ∧ F ≠ 0 ∧ Frequent P F :=
    ⟨_, P, rfl, hP, freq⟩
  obtain ⟨F, eF, hF, roots⟩ := Nat.find_spec hex
  have deg : F.natDegree ≠ 0 := by
    intro hd
    obtain ⟨p, n, _, lt, _, _, hv⟩ := roots (F.coeff 0).natAbs
    have hc := eq_C_of_natDegree_eq_zero hd
    rw [hc, eval_C] at hv
    have h0 : F.coeff 0 ≠ 0 := fun hz => hF (hc.trans (by rw [hz, map_zero]))
    have := Int.natAbs_le_of_dvd_ne_zero hv h0
    omega
  have bound (H : ℤ[X]) (ne : H ≠ 0) (lt : H.natDegree < F.natDegree) :
      ∃ B : ℕ, ∀ p n : ℕ, p.Prime → B < p → 0 < n →
        (p : ℤ) ∣ P.eval n → ¬ (p : ℤ) ∣ H.eval n := by
    have no : ¬ Frequent P H := fun hh =>
      Nat.find_min hex (lt.trans_eq eF) ⟨H, rfl, ne, hh⟩
    unfold Frequent at no
    push Not at no
    exact no
  obtain ⟨G, S, a, b, d, Q, ha, eq, hs, hdeg, es⟩ := remove_factors F P deg hP
  obtain ⟨B, hB⟩ := bound S hs hdeg
  obtain ⟨D, hD⟩ := bound _ (derivative_ne_zero.mpr deg) (natDegree_derivative_lt deg)
  obtain ⟨p, n, hp, big, hn, hpv, hfv⟩ := roots (B + D + a.natAbs)
  have hgv : ¬ (p : ℤ) ∣ G.eval n := by
    intro hh
    apply hB p n hp (by omega) hn hpv
    have ee := congrArg (eval (n : ℤ)) es
    rw [eval_mul, eval_add, eval_mul] at ee
    exact (dvd_add_right (dvd_mul_of_dvd_right hfv _)).mp
      (ee ▸ dvd_mul_of_dvd_right hh (eval (n : ℤ) (C b)))
  refine ⟨F, G, a, p, n, d, hp, hn, ?_, eq, hfv, hD p n hp (by omega) hn hpv, ?_, hgv⟩
  · by_contra! hz
    have v := congrArg (eval (n : ℤ)) eq
    rw [Nat.eq_zero_of_le_zero hz, pow_zero, one_mul, eval_mul] at v
    exact hgv (v ▸ dvd_mul_of_dvd_right hpv _)
  · intro hh
    have := Int.natAbs_le_of_dvd_ne_zero hh ha
    omega

private lemma still_nonzero (F : ℤ[X]) {x y m : ℤ} (h : m ∣ x - y)
    (hy : ¬ m ∣ F.eval y) : ¬ m ∣ F.eval x := by
  intro hx
  exact hy ((dvd_sub_right hx).mp (eval_diff F h))

/-- Change the next base-p digit while preserving all previous digits. -/
private lemma lift_digit (F : ℤ[X]) {x p t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (h : (p : ℤ) ^ t ∣ F.eval x) (h' : ¬ (p : ℤ) ∣ F.derivative.eval x) (r : ℤ) :
    ∃ (y : ℕ) (u : ℤ), x ≤ y ∧ (p : ℤ) ∣ (y : ℤ) - x ∧
      F.eval (y : ℤ) = (p : ℤ) ^ t * u ∧ (p : ℤ) ∣ u - r := by
  let D := F.derivative.eval (x : ℤ)
  have cop : IsCoprime (p : ℤ) D := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
    exact fun hh => h' (Int.natAbs_dvd_natAbs.mp (by simpa using hh))
  obtain ⟨a, b, e⟩ := cop
  obtain ⟨q, eq⟩ := h
  let v := b * (r - q)
  let w := (v % p).toNat
  have hw : (p : ℤ) ∣ (w : ℤ) - v := by
    have hn : 0 ≤ v % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
    unfold w
    rw [Int.toNat_of_nonneg hn, Int.emod_def]
    exact ⟨-(v / p), by ring⟩
  have hv : (p : ℤ) ∣ D * v + q - r := by
    refine ⟨a * (q - r), ?_⟩
    unfold v
    linear_combination (r - q) * e
  obtain ⟨c, hc⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add (x : ℤ) ((p : ℤ) ^ t * w)
  have hd : (p : ℤ) ∣ (p : ℤ) ^ t := dvd_pow_self _ ht.ne'
  refine ⟨x + p ^ t * w, c * p ^ t * w ^ 2 + D * w + q, by omega, ?_, ?_, ?_⟩
  · push_cast
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hd _
  · push_cast
    rw [← hc, eq]
    unfold D
    ring
  · rw [show c * (p : ℤ) ^ t * w ^ 2 + D * w + q - r =
        c * p ^ t * w ^ 2 + D * (w - v) + (D * v + q - r) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
      (dvd_mul_of_dvd_right hw _)) hv

private lemma exact_order (F : ℤ[X]) {x p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (h : (p : ℤ) ∣ F.eval x) (h' : ¬ (p : ℤ) ∣ F.derivative.eval x)
    (t : ℕ) (ht : 0 < t) :
    ∃ (n : ℕ) (u : ℤ), 0 < n ∧ (p : ℤ) ∣ (n : ℤ) - x ∧
      F.eval (n : ℤ) = (p : ℤ) ^ t * u ∧ ¬ (p : ℤ) ∣ u := by
  have lift : ∃ y : ℕ, x ≤ y ∧ (p : ℤ) ∣ (y : ℤ) - x ∧ (p : ℤ) ^ t ∣ F.eval y := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨x, le_rfl, by simp, by simpa using h⟩
    | succ k hk ih =>
      obtain ⟨y, hxy, dy, ey⟩ := ih
      obtain ⟨z, u, hyz, dz, ez, du⟩ :=
        lift_digit F hp hk ey (still_nonzero _ dy h') 0
      rw [sub_zero] at du
      refine ⟨z, hxy.trans hyz, ?_, ?_⟩
      · simpa using dvd_add dz dy
      · rw [ez, pow_succ]
        exact mul_dvd_mul_left _ du
  obtain ⟨y, hxy, dy, ey⟩ := lift
  obtain ⟨z, u, hyz, dz, ez, du⟩ := lift_digit F hp ht ey (still_nonzero _ dy h') 1
  refine ⟨z, u, by omega, by simpa using dvd_add dz dy, ez, ?_⟩
  intro hu
  exact hp.not_dvd_one (by exact_mod_cast (show (p : ℤ) ∣ 1 from (dvd_sub_right hu).mp du))

/-- Some fixed prime occurs with every positive multiple of a fixed exponent. -/
private lemma schur_valuation (P : ℕ[X]) (hP : P.natDegree ≠ 0) (hp : ∀ n, 0 < P.eval (n + 1)) :
    ∃ p d : ℕ, p.Prime ∧ 0 < d ∧
      ∀ t : ℕ, 0 < t → ∃ n : ℕ, 0 < n ∧ (P.eval n).factorization p = d * t := by
  have h0 : P.map (Nat.castRingHom ℤ) ≠ 0 := by
    intro hh
    have := map_eval_nat P 1
    rw [hh, eval_zero] at this
    exact (by exact_mod_cast (hp 0).ne' : (↑(P.eval 1) : ℤ) ≠ 0) this.symm
  obtain ⟨F, G, a, p, x, d, prime, hx, hd, eq, hF, hD, ha, hG⟩ :=
    large_simple_root _ h0 (schur P hP (hp 0))
  refine ⟨p, d, prime, hd, fun t ht => ?_⟩
  obtain ⟨n, u, hn, congr, e, hu⟩ := exact_order F hx prime hF hD t ht
  have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using prime)
  have huG : ¬ (p : ℤ) ∣ u ^ d * G.eval (n : ℤ) :=
    fun hh => (pp.dvd_or_dvd hh).elim (fun hu' => hu (pp.dvd_of_dvd_pow hu'))
      (still_nonzero _ congr hG)
  have val := congrArg (eval (n : ℤ)) eq
  rw [eval_mul, eval_C, map_eval_nat, eval_mul, eval_pow, e, mul_pow, ← pow_mul,
    mul_assoc] at val
  have en := congrArg Int.natAbs val
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast] at en
  have hn' : 0 < P.eval n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hp k
  have left : ¬ p ∣ a.natAbs := by
    intro h
    exact ha (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have right : ¬ p ∣ (u ^ d * G.eval (n : ℤ)).natAbs := by
    intro h
    exact huG (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have factor := congrArg (fun z : ℕ => z.factorization p) en
  have nz {k : ℕ} (h : ¬ p ∣ k) : k ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  rw [Nat.factorization_mul (nz left) hn'.ne',
    Nat.factorization_mul (pow_ne_zero _ prime.ne_zero) (nz right),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd left,
    Nat.factorization_eq_zero_of_not_dvd right, Nat.factorization_pow, Finsupp.smul_apply,
    prime.factorization_self, smul_eq_mul, mul_one, zero_add, add_zero, mul_comm t] at factor
  exact ⟨n, hn, factor⟩

open Finset ArithmeticFunction

variable {p q d k n m L : ℕ}

lemma positive_value {P : ℕ[X]} (hP : P ≠ 0) (hn : 0 < n) : 0 < P.eval n := by
  rw [eval_eq_sum_range]
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self P.natDegree)))
  exact Nat.mul_pos (Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hP)) (pow_pos hn _)

/-! ### The geometric sum in σ -/

lemma choose_q (hp : p.Prime) (hL : L.Prime) (h : p < L) :
    ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ p ^ L - 1 := by
  have more : 1 < ∑ i ∈ range L, p ^ i := by
    have ub := single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hL.one_lt)
    rw [pow_one] at ub
    exact hp.one_lt.trans_le ub
  obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd more.ne'
  let : Fact q.Prime := ⟨hq⟩
  have sum : (∑ i ∈ range L, (p : ZMod q) ^ i) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr dvd
  have pow : (p : ZMod q) ^ L = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, sum, zero_mul]
  have order : orderOf (p : ZMod q) = L := by
    rcases (Nat.dvd_prime hL).mp (orderOf_dvd_of_pow_eq_one pow) with h1 | hL'
    · have eq := orderOf_eq_one_iff.mp h1
      rw [eq] at sum
      have hd : q ∣ L := (ZMod.natCast_eq_zero_iff _ q).mp (by simpa using sum)
      have e := ((Nat.dvd_prime hL).mp hd).resolve_left hq.ne_one
      have congr : p ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa)
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) congr.symm.dvd'
      omega
    exact hL'
  have ne : (p : ZMod q) ≠ 0 := by
    intro he
    simp [he, zero_pow hL.ne_zero] at pow
  have divides := ZMod.orderOf_dvd_card_sub_one ne
  rw [order] at divides
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) divides
  refine ⟨q, hq, by omega, ?_⟩
  rw [← geom_sum_mul_of_one_le hp.one_le]
  exact dvd_mul_of_dvd_left dvd _

lemma lift_power (hp : p.Prime) (hq : q ∣ p ^ L - 1) (k : ℕ) :
    q ^ k ∣ p ^ (L * q ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := p ^ (L * q ^ k)
    have hx : 1 ≤ x := pow_pos hp.pos _
    have div : q ∣ x - 1 := hq.trans
      ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt).mpr (dvd_mul_right _ _))
    have he : (x : ZMod q) = 1 := by
      have hh := ((Nat.modEq_iff_dvd' hx).mpr div).symm
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
    have sum : q ∣ ∑ i ∈ range q, x ^ i := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp [he]
    rw [pow_succ q, ← mul_assoc, pow_mul, ← geom_sum_mul_of_one_le hx, mul_comm]
    exact mul_dvd_mul sum ih

lemma choose_exponent (hm : 0 < m) (h : d.Coprime m) :
    ∃ t : ℕ, 0 < t ∧ m ∣ d * t + 1 := by
  obtain ⟨r, hr, hr'⟩ := Nat.chineseRemainder h 0 (m - 1)
  obtain ⟨u, hu⟩ := Nat.modEq_zero_iff_dvd.mp hr
  refine ⟨u + m, by omega, ?_⟩
  have congr : r + 1 ≡ m [MOD m] := by simpa [Nat.sub_add_cancel hm] using hr'.add_right 1
  have divides := (congr.dvd_iff (dvd_refl m)).mpr (dvd_refl m)
  rw [mul_add, ← hu, add_right_comm]
  exact dvd_add divides (dvd_mul_left _ _)

lemma eval_congr (P : ℕ[X]) (h : m ≡ n [MOD p]) : P.eval m ≡ P.eval n [MOD p] := by
  rw [Nat.modEq_iff_dvd, ← map_eval_nat, ← map_eval_nat]
  exact eval_diff _ h.dvd

/-- The exponent of p in P(n) is unchanged in the chosen residue class. -/
lemma keep_exponent (P : ℕ[X]) (hP : P ≠ 0) (hp : p.Prime) (hn : 0 < n)
    (hm : 0 < m) (he : (P.eval m).factorization p = d)
    (h : n ≡ m [MOD p ^ (d + 1)]) : (P.eval n).factorization p = d := by
  have congr := eval_congr P h
  have inclass (i : ℕ) (hi : i ≤ d + 1) :
      i ≤ (P.eval n).factorization p ↔ i ≤ d := by
    have eq := congr.dvd_iff (Nat.pow_dvd_pow p hi)
    rwa [hp.pow_dvd_iff_le_factorization (positive_value hP hn).ne',
      hp.pow_dvd_iff_le_factorization (positive_value hP hm).ne', he] at eq
  have := inclass d (by omega)
  have := inclass (d + 1) le_rfl
  omega

lemma fixed_divisor (hp : p.Prime) (hqp : q.Prime) (hpq : p < q)
    (hq : q ∣ p ^ L - 1) (hn : 0 < n) (hpn : p ∈ n.primeFactors)
    (h : L * q ^ k ∣ n.factorization p + 1) :
    q ^ k ∣ σ 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  refine dvd_trans ?_ (dvd_prod_of_mem _ hpn)
  simp only [mul_one]
  have hc : q.Coprime (p - 1) := hqp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    omega
  apply (hc.pow_left k).dvd_of_dvd_mul_right
  rw [geom_sum_mul_of_one_le hp.one_le]
  exact (lift_power hp hq k).trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt).mpr h)

/-- Every residue class modulo q^k can be hit while forcing q^k to divide σ(P(n)). -/
lemma force_sigma (P : ℕ[X]) (hP : P ≠ 0) (hd : P.natDegree ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ ∀ a k : ℕ, ∃ n : ℕ,
      0 < n ∧ n ≡ a [MOD q ^ k] ∧ q ^ k ∣ σ 1 (P.eval n) := by
  obtain ⟨p, d, hp, hd, values⟩ := schur_valuation P hd (fun _ => positive_value hP (by omega))
  obtain ⟨L, hL, hL'⟩ := Nat.exists_infinite_primes (p + d + 1)
  obtain ⟨q, hq, le, hdiv⟩ := choose_q hp hL' (by omega)
  have cop (r : ℕ) (hr : r.Prime) (lt : d < r) : d.Coprime r :=
    (hr.coprime_iff_not_dvd.mpr (fun hh => lt.not_ge (Nat.le_of_dvd hd hh))).symm
  refine ⟨q, hq, fun a k => ?_⟩
  obtain ⟨t, ht, ht'⟩ := choose_exponent (Nat.mul_pos hL'.pos (pow_pos hq.pos k))
    ((cop L hL' (by omega)).mul_right ((cop q hq (by omega)).pow_right k))
  obtain ⟨y, hy, ey⟩ := values t ht
  let M := p ^ (d * t + 1)
  have hm : 0 < M := pow_pos hp.pos _
  have hc : M.Coprime (q ^ k) :=
    (((Nat.coprime_primes hp hq).mpr (by omega)).pow_left _).pow_right _
  obtain ⟨r, h₁, h₂⟩ := Nat.chineseRemainder hc y a
  let n := r + M * q ^ k
  have hn : 0 < n := Nat.add_pos_right _ (Nat.mul_pos hm (pow_pos hq.pos _))
  have congr : n ≡ r [MOD M * q ^ k] := Nat.add_modEq_right
  refine ⟨n, hn, (congr.of_dvd (dvd_mul_left _ _)).trans h₂, ?_⟩
  have he := keep_exponent P hP hp hn hy ey ((congr.of_dvd (dvd_mul_right _ _)).trans h₁)
  have mem : p ∈ (P.eval n).primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    exact (Nat.mul_pos hd ht).ne'
  exact fixed_divisor hp hq (by omega) hdiv (positive_value hP hn) mem (by rwa [he])

/-! ### Fix the argument of Q and R while the modulus grows -/

lemma transfer_exponent (hq : q.Prime) (hk : 0 < k) {z : ZMod (q ^ k)}
    (he : z ^ n = 1) (hn : 0 < n) (h : n ≡ m [MOD q ^ k]) :
    z ^ (m * (q - 1)) = 1 := by
  have unit := IsUnit.of_pow_eq_one he hn.ne'
  have euler : z ^ (q ^ k).totient = 1 := by
    obtain ⟨u, rfl⟩ := unit
    rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  have divides : orderOf z ∣ q ^ k * (q - 1) := by
    have hd := orderOf_dvd_of_pow_eq_one euler
    rw [Nat.totient_prime_pow hq hk] at hd
    exact hd.trans (mul_dvd_mul_right (Nat.pow_dvd_pow _ (Nat.sub_le k 1)) _)
  exact orderOf_dvd_iff_pow_eq_one.mp (((h.mul_right' (q - 1)).dvd_iff divides).mp
    (dvd_mul_of_dvd_left (orderOf_dvd_of_pow_eq_one he) _))

lemma at_fixed_argument (Q : ℤ[X]) (R : ℕ[X]) (hR : R ≠ 0) (hq : q.Prime) (hk : 0 < k)
    (hn : 0 < n) (h : n ≡ m [MOD q ^ k])
    (hd : (↑(q ^ k : ℕ) : ℤ) ∣ Q.eval (n : ℤ) ^ R.eval n - 1) :
    (↑(q ^ k : ℕ) : ℤ) ∣ Q.eval (m : ℤ) ^ (R.eval m * (q - 1)) - 1 := by
  have eq (a : ℤ) (j : ℕ) :
      (↑(q ^ k : ℕ) : ℤ) ∣ a ^ j - 1 ↔ (a : ZMod (q ^ k)) ^ j = 1 := by
    rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, eq_comm]
  rw [eq] at hd ⊢
  have hc : (↑(Q.eval (n : ℤ)) : ZMod (q ^ k)) = ↑(Q.eval (m : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_iff_dvd.mpr (eval_diff Q h.dvd))
  rw [hc] at hd
  exact transfer_exponent hq hk hd (positive_value hR hn) (eval_congr R h)

/-- Necessity also holds if zero coefficients are allowed between terms. -/
lemma only_constants {P R : ℕ[X]} {Q : ℤ[X]} (hP : P ≠ 0) (hR : R ≠ 0)
    (h₁ : Q ≠ 1) (h₂ : Q ≠ -1)
    (hd : ∀ n : ℕ, 0 < n → (σ 1 (P.eval n) : ℤ) ∣ Q.eval (n : ℤ) ^ R.eval n - 1) :
    P.natDegree = 0 := by
  by_contra hdeg
  obtain ⟨q, hq, force⟩ := force_sigma P hP hdeg
  have values (a : ℕ) (ha : 0 < a) : Q.eval (a : ℤ) ^ 2 = 1 := by
    let e := R.eval a * (q - 1)
    have he : 0 < e := Nat.mul_pos (positive_value hR ha) (Nat.sub_pos_of_lt hq.one_lt)
    have pow : Q.eval (a : ℤ) ^ e = 1 := by
      by_contra hne
      let z := Q.eval (a : ℤ) ^ e - 1
      have hz : z ≠ 0 := sub_ne_zero.mpr hne
      let k := z.natAbs + 1
      obtain ⟨n, hn, congr, div⟩ := force a k
      have dvd : (↑(q ^ k : ℕ) : ℤ) ∣ z :=
        at_fixed_argument Q R hR hq (by unfold k; omega) hn congr
          ((Int.natCast_dvd_natCast.mpr div).trans (hd n hn))
      have le := Int.natAbs_le_of_dvd_ne_zero dvd hz
      rw [Int.natAbs_natCast] at le
      have := Nat.lt_pow_self (n := k) hq.one_lt
      unfold k at *
      omega
    have habs := congrArg Int.natAbs pow
    rw [Int.natAbs_pow, Int.natAbs_one] at habs
    have := (Nat.pow_eq_one.mp habs).resolve_right he.ne'
    exact sq_eq_one_iff.mpr (by omega)
  have eq : Q ^ 2 = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f (a : ℕ) : ℤ := ↑(a + 1)
    have inj : Function.Injective f := by
      intro a b he
      unfold f at he
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨a, rfl⟩
    change (Q ^ 2).eval (f a) = eval (f a) 1
    rw [eval_pow, eval_one]
    exact values _ (Nat.succ_pos a)
  exact (sq_eq_one_iff.mp eq).elim h₁ h₂

lemma PositiveCoefficients.ne_zero {P : ℕ[X]} (h : PositiveCoefficients P) : P ≠ 0 := by
  rintro rfl
  simpa using h 0 (Nat.zero_le _)

lemma positive_constant {c : ℕ} (hc : 0 < c) : PositiveCoefficients (C c) := by
  intro i hi
  have : i = 0 := by simpa using hi
  simpa [this] using hc

public theorem solution (P : ℕ[X]) :
    Admissible P ↔ ∃ c : ℕ, 0 < c ∧ P = C c := by
  constructor
  · rintro ⟨hp, Q, R, h₁, h₂, hr, hd⟩
    have eq := eq_C_of_natDegree_eq_zero (only_constants hp.ne_zero hr.ne_zero h₁ h₂ hd)
    exact ⟨_, hp 0 (Nat.zero_le _), eq⟩
  · rintro ⟨c, hc, rfl⟩
    let b := σ 1 c
    have hb : 0 < b := sigma_pos_iff.mpr hc
    have h1 : PositiveCoefficients 1 := by
      simpa using positive_constant (by decide : 0 < 1)
    refine ⟨positive_constant hc, C ((b : ℤ) + 1), 1, ?_, ?_, h1, ?_⟩
    · intro he
      have he' := congrArg (eval (0 : ℤ)) he
      rw [eval_C, eval_one] at he'
      omega
    · intro he
      have he' := congrArg (eval (0 : ℤ)) he
      rw [eval_C, eval_neg, eval_one] at he'
      omega
    intro n _
    rw [eval_C, eval_C, eval_one, pow_one, add_sub_cancel_right]

end Bariz.Turkey.Revenge2025.P2
