module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2025, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3733876p36710183) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-national-p3)

## Restatement

Given $a,b\in\mathbb R$, find all functions $f:\mathbb R\to\mathbb R$ satisfying
$$
f(x+f^{100}(y)+a)=y+f^{2025}(x)+b
$$
for all real $x,y$, where $f^k$ denotes the $k$-fold composition of $f$ with itself.

Proposed by Hakan Karakuş.

## Solution

**Answer.** $f(x)=x+\frac{a-b}{1924}$.

**Claim 1.** For any $k\in\mathbb{Z}^+$, $f^k$ is bijective.

*Proof.* Fixing $x$ and varying $y$, we see that $f$ is surjective. Also, if
$f(u)=f(v)$, then $f^{100}(u)=f^{100}(v)$, so comparing the equations for $y=u$ and
$y=v$ gives $u=v$. A simple induction then shows that every positive iterate $f^k$ is
bijective. $\square$

**Claim 2.** The expression $f^{2024}(x)-x$ is constant for all $x\in\mathbb{R}$.

*Proof.* By Claim 1, choose $y$ such that $f^{100}(y)=-a$. The original equation then
gives $f(x)=f^{2025}(x)+b+y$. Since $f$ is surjective, replacing $f(x)$ by an
arbitrary real number proves the claim. $\square$

Let this constant be $c$.

**Claim 3.** For all $x,y\in\mathbb{R}$, we have $f(x+y)=f(x)+f(y)-f(0)$.

*Proof.* For any $z\in\mathbb{R}$, choose $y$ such that $f^{100}(y)=z-a$. Then
$f(x+z)=y+f^{2025}(x)+b=y+f(x)+b+c$, so $f(x+z)-f(x)$ depends only on $z$. Hence there
is a function $g$ such that $f(x+z)-f(x)=g(z)$. Setting $x=0$ gives $g(z)=f(z)-f(0)$,
proving the claim. $\square$

**Claim 4.** The expression $f^{101}(x)-x$ is constant for all $x\in\mathbb{R}$.

*Proof.* Rewriting the original equation using Claim 3 gives
$$
f(x+f^{100}(y)+a)=f(x)+f^{101}(y)+f(a)-2f(0)=y+f(x)+b+c=y+f^{2025}(x)+b.
$$
Separating $f^{101}(y)-y$ from the terms independent of $y$ proves the claim.
$\square$

Let this constant be $d$.

**Claim 5.** The expression $f(x)-x$ is constant for all $x\in\mathbb{R}$.

*Proof.* Since $\gcd(101,2024)=1$, there exist positive integers $u,v$ such that
$1=101u-2024v$. Therefore,
$$
f(x)+cv=f^{2024v}(f(x))=f^{101u}(x)=x+du,
$$
which proves the claim. $\square$

Finally, substituting $f(x)=x+e$ into the original equation gives precisely
$e=\frac{a-b}{1924}$. $\square$

## Formalization

Replace $100$ and $2025$ by $m$ and $n+1$. Taking $x=-a$ gives
$f^{m+1}(y)=y+c$, so $f$ is surjective. Now choose $y$ with $f^m(y)=-a$.
Then $f^{n}(f(x))=f(x)-y-b$, so $f^n$ is also a translation.

If two iterates are translations, so is the iterate indexed by the remainder
when one index is divided by the other. Indeed, for $v=qu+r$, write
$f^v=(f^u)^q\circ f^r$. Thus the Euclidean algorithm gives a translation at
the gcd. Here $\gcd(101,2024)=1$, so $f(x)=x+t$.

Substitution gives $(n-m)t=a-b$, which is also sufficient.
Hence $f(x)=x+(a-b)/1924$.
-/

open Function

namespace Bariz.Turkey.MO2025.P3

variable {f : ℝ → ℝ} {m n : ℕ} {a b : ℝ}

def Translation (g : ℝ → ℝ) : Prop := ∃ c, ∀ x, g x = x + c

lemma iterate_translation {c : ℝ} (h : ∀ x, f x = x + c) (k : ℕ) (x : ℝ) :
    f^[k] x = x + k * c := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', h, ih, Nat.cast_succ]; ring

/-- Remove as many full blocks of length m as possible. -/
lemma remainder_translation (hm : Translation f^[m]) (hn : Translation f^[n]) :
    Translation f^[n % m] := by
  obtain ⟨c, hc⟩ := hm
  obtain ⟨d, hd⟩ := hn
  refine ⟨d - (n / m : ℕ) * c, fun x => ?_⟩
  have e := hd x
  rw [← Nat.mod_add_div n m, add_comm, iterate_add_apply, iterate_mul,
    iterate_translation hc] at e
  linarith

lemma gcd_translation (hm : Translation f^[m]) (hn : Translation f^[n]) :
    Translation f^[m.gcd n] := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (remainder_translation hm hn) hm

/-- Two substitutions produce the translations needed for the Euclidean algorithm. -/
lemma two_translations
    (h : ∀ x y, f (x + f^[m] y + a) = y + f^[n + 1] x + b) :
    Translation f^[m + 1] ∧ Translation f^[n] := by
  let c := f^[n + 1] (-a) + b
  have first (y : ℝ) : f (f^[m] y) = y + c := by
    rw [← show -a + f^[m] y + a = f^[m] y by ring, h, add_assoc]
  have onto : Surjective f := by
    intro z
    exact ⟨f^[m] (z - c), by rw [first, sub_add_cancel]⟩
  obtain ⟨y, hy⟩ := onto.iterate m (-a)
  refine ⟨⟨c, fun x => by rw [iterate_succ_apply', first]⟩, -(y + b), ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := onto z
  have e := h x y
  rw [hy, neg_add_cancel_right, iterate_succ_apply] at e
  linarith

/-- For coprime iterate indices the constant term is the only freedom. -/
public theorem coprime_iterates (cop : (m + 1).Coprime n) :
    (∀ x y, f (x + f^[m] y + a) = y + f^[n + 1] x + b) ↔
    ∃ t : ℝ, (n - (m : ℝ)) * t = a - b ∧ ∀ x, f x = x + t := by
  constructor
  · intro h
    obtain ⟨hm, hn⟩ := two_translations h
    have tr := gcd_translation hm hn
    rw [cop.gcd_eq_one, iterate_one] at tr
    obtain ⟨t, ht⟩ := tr
    refine ⟨t, ?_, ht⟩
    have e := h 0 0
    rw [iterate_translation ht, iterate_translation ht, ht, Nat.cast_add, Nat.cast_one] at e
    linarith
  · rintro ⟨t, eq, ht⟩ x y
    rw [iterate_translation ht, iterate_translation ht, ht, Nat.cast_add, Nat.cast_one]
    linarith

public theorem solution (a b : ℝ) (f : ℝ → ℝ) :
    (∀ x y, f (x + f^[100] y + a) = y + f^[2025] x + b) ↔
    ∀ x, f x = x + (a - b) / 1924 := by
  rw [coprime_iterates (m := 100) (n := 2024) (by decide)]
  norm_num
  constructor
  · rintro ⟨t, eq, ht⟩ x
    rw [ht]
    linarith
  · exact fun h => ⟨_, by ring, h⟩

end Bariz.Turkey.MO2025.P3
