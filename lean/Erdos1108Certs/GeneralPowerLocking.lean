import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.InfiniteFamilies

/-!
# Erdős #1108 — general power locking and positive-density families $\mathcal{F}_k$

`Erdos1108Certs.GeneralPowerLocking`

Extends the single-prime valuation-locking mechanism of `Core` and `InfiniteFamilies` to:

1. **Single-prime general $k$-th power locking** (`not_pow_of_not_dvd_val_min`):
   if $p \mid (m + 1)$ for $m = \min S$ and $k \nmid v_p(m!)$, then `factSum S` is not a $k$-th power.
2. **Multi-prime GCD locking** (`not_perfectPower_of_gcd_val_eq_one`):
   if $\gcd_{p \mid (m + 1)} v_p(m!) = 1$, then `factSum S` is not a $k$-th power for *any* $k \ge 2$
   (hence not a perfect power).
3. **Positive-density families $\mathcal{F}_k$** (`not_pow_of_family_Fk`):
   if $m + 1 = a p$ with $p$ prime, $1 \le a < p$, and $k \nmid (a - 1)$, then $v_p(m!) = a - 1$
   and `factSum S` is not a $k$-th power (generalizing Family 3 from $k = 2$ to arbitrary $k \ge 2$).
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- A natural number `n` is a perfect power if `n = x ^ k` for some `k ≥ 2` and `x : ℕ`. -/
def IsPerfectPower (n : ℕ) : Prop :=
  ∃ k ≥ 2, ∃ x : ℕ, x ^ k = n

/-- For every positive integer `n ≥ 1`, `IsPerfectPower n` is equivalent to the existence of
a positive base `x ≥ 1` and exponent `k ≥ 2` with `x ^ k = n`. -/
theorem isPerfectPower_iff_exists_pos_base {n : ℕ} (hn : 1 ≤ n) :
    IsPerfectPower n ↔ ∃ x ≥ 1, ∃ k ≥ 2, x ^ k = n := by
  constructor
  · rintro ⟨k, hk, x, hx⟩
    have hxpos : 1 ≤ x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      rw [hx0, zero_pow (by omega : k ≠ 0)] at hx
      omega
    exact ⟨x, hxpos, k, hk, hx⟩
  · rintro ⟨x, _, k, hk, hx⟩
    exact ⟨k, hk, x, hx⟩

/-- **1. Single-prime general $k$-th power locking.**

Let `S : Finset ℕ` be nonempty with all elements `≥ 1`, and let `m = S.min' hS`.
If `p` is prime, `p ∣ m + 1`, `k ≥ 2`, and `¬ k ∣ m!.factorization p`, then
`factSum S` is not a `k`-th power. -/
theorem not_pow_of_not_dvd_val_min {S : Finset ℕ} (hS : S.Nonempty)
    (_hpos : ∀ n ∈ S, 1 ≤ n) {p k : ℕ} (hp : p.Prime)
    (hdiv : p ∣ S.min' hS + 1) (hk : 2 ≤ k)
    (hndvd : ¬ k ∣ (S.min' hS).factorial.factorization p) :
    ¬ ∃ x : ℕ, x ^ k = factSum S := by
  set m := S.min' hS
  have hmin : ∀ n ∈ S, m ≤ n := fun n hn => Finset.min'_le S n hn
  have hmem : m ∈ S := Finset.min'_mem S hS
  have hlock : (factSum S).factorization p = m.factorial.factorization p :=
    factorization_factSum_eq_min hS hmin hmem hp hdiv
  have hndvd' : ¬ k ∣ (factSum S).factorization p := by
    rw [hlock]
    exact hndvd
  rintro ⟨x, hx⟩
  exact not_pow_of_not_dvd_factorization (by omega : 1 ≤ k) hndvd' x hx

/-- **2. Multi-prime GCD locking excludes all perfect powers ($k \ge 2$).**

Let `S : Finset ℕ` be nonempty with all elements `≥ 1`, and let `m = S.min' hS`.
If `Finset.gcd (m + 1).primeFactors (fun p => (m.factorial).factorization p) = 1`,
then for every `k ≥ 2`, `factSum S` is not a `k`-th power. -/
theorem not_perfectPower_of_gcd_val_eq_one {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ n ∈ S, 1 ≤ n)
    (hgcd : Finset.gcd (S.min' hS + 1).primeFactors
      (fun p => (S.min' hS).factorial.factorization p) = 1) :
    ∀ k ≥ 2, ¬ ∃ x : ℕ, x ^ k = factSum S := by
  intro k hk hx
  have hdvd_all : ∀ p ∈ (S.min' hS + 1).primeFactors,
      k ∣ (S.min' hS).factorial.factorization p := by
    intro p hp_mem
    rw [Nat.mem_primeFactors] at hp_mem
    obtain ⟨hp, hdiv, _⟩ := hp_mem
    by_contra hndvd
    exact not_pow_of_not_dvd_val_min hS hpos hp hdiv hk hndvd hx
  have hdvd_gcd : k ∣ Finset.gcd (S.min' hS + 1).primeFactors
      (fun p => (S.min' hS).factorial.factorization p) :=
    Finset.dvd_gcd hdvd_all
  rw [hgcd] at hdvd_gcd
  have hk1 : k = 1 := Nat.eq_one_of_dvd_one hdvd_gcd
  omega

/-- Equivalent `IsPerfectPower` formulation of `not_perfectPower_of_gcd_val_eq_one`. -/
theorem not_isPerfectPower_of_gcd_val_eq_one {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ n ∈ S, 1 ≤ n)
    (hgcd : Finset.gcd (S.min' hS + 1).primeFactors
      (fun p => (S.min' hS).factorial.factorization p) = 1) :
    ¬ IsPerfectPower (factSum S) := by
  rintro ⟨k, hk, hx⟩
  exact not_perfectPower_of_gcd_val_eq_one hS hpos hgcd k hk hx

/-- Helper: `(a * p - 1) / p = a - 1` for `a ≥ 1` and `p ≥ 2`. -/
theorem div_mul_prime_sub_one {a p : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    (a * p - 1) / p = a - 1 := by
  have h1 : (a - 1).succ = a := by omega
  have hab : p * (a - 1) + p = p * a := by
    calc p * (a - 1) + p = p * (a - 1).succ := by rw [Nat.mul_succ]
      _ = p * a := by rw [h1]
  have hcomm : a * p = p * a := Nat.mul_comm a p
  have hkey : a * p - 1 = p * (a - 1) + (p - 1) := by omega
  rw [hkey]
  refine Nat.div_eq_of_lt_le (by nlinarith) ?_
  have hlt : p - 1 < p := by omega
  nlinarith

/-- **3. General $k$-th power positive-density family $\mathcal{F}_k$ exclusion.**

Let `p` be prime, `1 ≤ a < p`, `k ≥ 2`, and `¬ k ∣ (a - 1)`.
If `S` is nonempty with all elements `≥ 1` and `S.min' hS + 1 = a * p`, then
`((S.min' hS).factorial).factorization p = a - 1` and `factSum S` is not a `k`-th power. -/
theorem not_pow_of_family_Fk {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ n ∈ S, 1 ≤ n) {p a k : ℕ} (hp : p.Prime)
    (ha1 : 1 ≤ a) (hap : a < p) (hk : 2 ≤ k) (hndvd : ¬ k ∣ (a - 1))
    (hm : S.min' hS + 1 = a * p) :
    ((S.min' hS).factorial).factorization p = a - 1 ∧ ¬ ∃ x : ℕ, x ^ k = factSum S := by
  have hp2 : 2 ≤ p := hp.two_le
  have hm_eq : S.min' hS = a * p - 1 := by omega
  have hm0 : S.min' hS ≠ 0 := by
    have h1 : 1 ≤ S.min' hS := hpos (S.min' hS) (Finset.min'_mem S hS)
    omega
  have hlt : S.min' hS < p ^ 2 := by
    have h1 : a ≤ p - 1 := by omega
    have h2 : a * p ≤ (p - 1) * p := Nat.mul_le_mul_right p h1
    have h3 : (p - 1) * p = p * p - p := by rw [Nat.sub_mul, one_mul]
    have h4 : p * p = p ^ 2 := (pow_two p).symm
    omega
  have hval : ((S.min' hS).factorial).factorization p = a - 1 := by
    rw [factorization_factorial_eq_div hp hm0 hlt, hm_eq, div_mul_prime_sub_one hp2 ha1]
  have hdiv : p ∣ S.min' hS + 1 := ⟨a, by rw [hm, mul_comm]⟩
  refine ⟨hval, ?_⟩
  refine not_pow_of_not_dvd_val_min hS hpos hp hdiv hk ?_
  rw [hval]
  exact hndvd

end Erdos1108
