import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.InfiniteFamilies

/-!
# Erdős #1108 — locked exclusion criterion

`Erdos1108Certs.LockedExclusions`

`factorization_factSum_eq_min` locks the `p`-adic valuation of `factSum S` to that of `m!`,
where `m = min S` and `p ∣ m + 1`. The sharp case is `v_p(m!) = 1`, which forbids both
powerfulness and every `k`-th power.

## The criterion

`v_p(m!) = 1` holds exactly when `p ≤ m < 2 * p`. The upper bound is `2 * p`, **not** `p ^ 2`:
at `p = 3`, `m = 8` both multiples `3` and `6` contribute to Legendre's sum, giving
`v_3(8!) = 2` even though `8 < 9 = 3 ^ 2`.

## What the locking settles

Among the primes dividing `m + 1`, a `p` with `m < 2 * p` pins the valuation to `1`. By
`InfiniteFamilies`, `m = 2p - 1` always satisfies this, which is the infinite family. Whether
*every* admissible `m` has such a `p` is a separate arithmetic question that this library does
not settle; the report records what an enumeration showed.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **`v_p(p!) = 1` for a prime `p`.** The only multiple of `p` up to `p` is `p` itself. -/
theorem factorization_factorial_self (p : ℕ) (hp : p.Prime) :
    (p.factorial).factorization p = 1 := by
  have hp0 : 0 < p := hp.pos
  have hlog : Nat.log p p < 2 := by
    refine Nat.log_lt_of_lt_pow hp0.ne' ?_
    calc p < p ^ 2 := by nlinarith [hp.two_le]
      _ = p ^ 2 := rfl
  rw [Nat.factorization_factorial hp hlog]
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hIco, Finset.sum_singleton, pow_one, Nat.div_self hp0]

/-- **The criterion, backwards: `p ≤ m < 2 * p` forces `v_p(m!) = 1`.**

`m < 2 * p` gives `m / p = 1`, and `m < 2 * p ≤ p ^ 2` kills every higher term of Legendre's
sum, so the total is exactly `1`. -/
theorem factorization_factorial_eq_one_of_lt_two_mul {p m : ℕ} (hp : p.Prime)
    (hle : p ≤ m) (hlt : m < 2 * p) : (m.factorial).factorization p = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hm0 : m ≠ 0 := by have := hp.pos; omega
  -- `m < 2 * p ≤ p * p = p ^ 2`
  have hlt2 : m < p ^ 2 := by
    have h1 : 2 * p ≤ p * p := by
      calc 2 * p = p * 2 := Nat.mul_comm 2 p
        _ ≤ p * p := Nat.mul_le_mul_left p hp2
    have h2 : p * p = p ^ 2 := (pow_two p).symm
    omega
  have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow hm0 (by simpa using hlt2)
  rw [Nat.factorization_factorial hp hlog]
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hIco, Finset.sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hle) (by simpa using hlt)

/-- **The sharp exclusion, in maximum generality.**

If the least index `m` of a positive subset `S` admits a prime `p` with `p ∣ m + 1` and
`p ≤ m < 2 * p`, then `factSum S` is neither powerful nor any `k`-th power for `k ≥ 2`. -/
theorem not_powerful_and_not_pow_of_locked_one {S : Finset ℕ} {m p : ℕ}
    (hmin : ∀ n ∈ S, m ≤ n) (hmem : m ∈ S)
    (hp : p.Prime) (hdiv : p ∣ m + 1) (hle : p ≤ m) (hlt : m < 2 * p) :
    ¬ IsPowerful (factSum S) ∧ ∀ k, 2 ≤ k → ∀ t, t ^ k ≠ factSum S := by
  have hlock := factorization_factSum_eq_min ⟨m, hmem⟩ hmin hmem hp hdiv
  have hone : (m.factorial).factorization p = 1 :=
    factorization_factorial_eq_one_of_lt_two_mul hp hle hlt
  rw [hone] at hlock
  exact ⟨not_powerful_of_factorization_eq_one hp hlock,
    fun k hk t ht => not_pow_of_factorization_eq_one hlock k hk t ht⟩

/-- **The infinite family, restated through the criterion.** For `m = 2p - 1` the interval
condition `p ≤ m < 2 * p` holds automatically, so the lock is sharp there. -/
theorem two_mul_prime_sub_one_in_range {p : ℕ} (hp : p.Prime) :
    p ≤ 2 * p - 1 ∧ 2 * p - 1 < 2 * p := by
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-! ## The locking range is exactly the `2p - 1` family

The criterion `p ∣ m + 1 ∧ p ≤ m < 2 * p` characterises the minimum indices for which
`p ∣ m + 1` locks the `p`-adic valuation at `v_p(m!) = 1`. These indices are exactly
`m = 2p - 1` for prime `p`. Other locked valuations can yield different exclusions. -/

/-- **`p ∣ m + 1` with `p ≤ m < 2 * p` forces `m = 2 * p - 1`.**

`m + 1` is a multiple of `p` with `p < m + 1 ≤ 2 * p`, so it equals `2 * p`. -/
theorem eq_two_mul_sub_one_of_locked {p m : ℕ} (hp : p.Prime)
    (hdiv : p ∣ m + 1) (hle : p ≤ m) (hlt : m < 2 * p) : m = 2 * p - 1 := by
  obtain ⟨k, hk⟩ := hdiv
  -- `p < m + 1`, so the cofactor `k` is at least `2`
  have hk2 : 2 ≤ k := by
    by_contra h
    push Not at h
    have h1 : p * k ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
    omega
  -- `m + 1 < 2 * p + 1`, so `k ≤ 2`
  have hk2' : k ≤ 2 := by
    by_contra h
    push Not at h
    have h1 : p * 3 ≤ p * k := Nat.mul_le_mul_left p (by omega)
    nlinarith
  have hk_eq : k = 2 := by omega
  rw [hk_eq] at hk
  omega

/-- **The locking range characterises the family exactly.**

There is a prime `p` with `p ∣ m + 1` and `p ≤ m < 2 * p` **iff** `m = 2 * p - 1` for some
prime `p`. This is the full characterisation for the valuation-one criterion
`p ∣ m + 1` and `v_p(m!) = 1`. -/
theorem locked_range_iff_family {m : ℕ} :
    (∃ p, p.Prime ∧ p ∣ m + 1 ∧ p ≤ m ∧ m < 2 * p) ↔ ∃ p, p.Prime ∧ m = 2 * p - 1 := by
  constructor
  · rintro ⟨p, hp, hdiv, hle, hlt⟩
    exact ⟨p, hp, eq_two_mul_sub_one_of_locked hp hdiv hle hlt⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := two_mul_prime_sub_one_in_range hp
    refine ⟨p, hp, ?_, h1, h2⟩
    have : 2 * p - 1 + 1 = 2 * p := by have := hp.two_le; omega
    rw [this]
    exact dvd_mul_left p 2

/-- **From the elementary form to the valuation.**

If `p ^ 1 ∣ n` but `p ^ 2 ∤ n`, then `v_p(n) = 1`. This bridges the `decide`-friendly
divisibility statement with the valuation form used by the elimination criteria. -/
theorem factorization_eq_one_of_dvd_not_dvd_sq {p n : ℕ} (hp : p.Prime)
    (h1 : p ^ 1 ∣ n) (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h2 (dvd_zero _)
  have hge : 1 ≤ n.factorization p := by
    rw [hp.pow_dvd_iff_le_factorization hn0] at h1
    simpa using h1
  have hlt : ¬ 2 ≤ n.factorization p := by
    intro hcon
    exact h2 (hp.pow_dvd_iff_le_factorization hn0 |>.mpr hcon)
  omega

end Erdos1108
