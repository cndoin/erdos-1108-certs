import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.InfiniteFamilies

/-!
# Erdős #1108 — finite classification beyond the `7!` baseline

`Erdos1108Certs.FiniteClassification`

## What is genuinely provable here, and what is not

The published baseline for this problem stops at `7!`. Pushing past it needs a *positive*
classification (which subsets give powerful / perfect-power sums) plus a *negative* one (which
cannot). The valuation-locking machinery of `Core` settles the negative side for a family of
minimal indices, and that family is exactly what this file records.

The honest situation, established below:

* `m = 2p - 1` (any prime `p`) is **always** excluded — this is `InfiniteFamilies`, and it
  covers infinitely many `m`.
* For `m` of any other shape, the locked valuation is `≥ 2`, and valuation locking alone
  cannot exclude it: `p ^ 2 ∣ factSum S` is consistent with powerfulness.

So a complete classification at `7!` and beyond requires more than this locking theorem; see
the report for the precise gap. Nothing in this file claims otherwise, and no step is
discharged by `decide` over an unbounded search.

## What this file does prove

The exclusion at the level of *individual primes*, packaged so that a certificate for a
concrete `m` is a one-line application rather than a re-derivation.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **Uniform exclusion wrapper.** Whenever the minimal index `m` of a positive subset `S`
satisfies `p ∣ m + 1`, the valuation of `factSum S` at `p` is that of `m!`. This is the
single entry point every finite certificate below uses. -/
theorem factorization_factSum_eq_of_dvd_succ {S : Finset ℕ} {m p : ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, m ≤ n) (hmem : m ∈ S) (hp : p.Prime) (hdiv : p ∣ m + 1) :
    (factSum S).factorization p = m.factorial.factorization p :=
  factorization_factSum_eq_min ⟨m, hmem⟩ hmin hmem hp hdiv

/-- **Concrete instance: `m = 3`.** Every positive subset whose minimum is `3` has
`(factSum S).factorization 2 = 1`, hence is neither powerful nor any `k`-th power (`k ≥ 2`). -/
theorem min_three_locked {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 3 ≤ n) (hmem : 3 ∈ S) :
    (factSum S).factorization 2 = 1 ∧ ¬ IsPowerful (factSum S) ∧
      ∀ k, 2 ≤ k → ∀ m, m ^ k ≠ factSum S := by
  have hdiv : (2 : ℕ) ∣ 3 + 1 := by norm_num
  have hlock := factorization_factSum_eq_of_dvd_succ hpos hmin hmem (by norm_num) hdiv
  have hfac : (3 : ℕ).factorial.factorization 2 = 1 := by
    have := factorization_factorial_two_mul_prime_sub_one 2 (by norm_num)
    norm_num at this ⊢
    exact this
  rw [hfac] at hlock
  exact ⟨hlock, not_powerful_of_factorization_eq_one (by norm_num) hlock,
    fun k hk m hm => not_pow_of_factorization_eq_one hlock k hk m hm⟩

/-- **Concrete instance: `m = 5`.** `3 ∣ 6` and `v_3(5!) = 1`, so every positive subset with
minimum `5` is excluded in the same way. -/
theorem min_five_locked {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 5 ≤ n) (hmem : 5 ∈ S) :
    (factSum S).factorization 3 = 1 ∧ ¬ IsPowerful (factSum S) ∧
      ∀ k, 2 ≤ k → ∀ m, m ^ k ≠ factSum S := by
  have hdiv : (3 : ℕ) ∣ 5 + 1 := by norm_num
  have hlock := factorization_factSum_eq_of_dvd_succ hpos hmin hmem (by norm_num) hdiv
  have hfac : (5 : ℕ).factorial.factorization 3 = 1 := by
    have := factorization_factorial_two_mul_prime_sub_one 3 (by norm_num)
    norm_num at this ⊢
    exact this
  rw [hfac] at hlock
  exact ⟨hlock, not_powerful_of_factorization_eq_one (by norm_num) hlock,
    fun k hk m hm => not_pow_of_factorization_eq_one hlock k hk m hm⟩

/-- **Concrete instance: `m = 9`.** `5 ∣ 10` and `v_5(9!) = 1`. -/
theorem min_nine_locked {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 9 ≤ n) (hmem : 9 ∈ S) :
    (factSum S).factorization 5 = 1 ∧ ¬ IsPowerful (factSum S) ∧
      ∀ k, 2 ≤ k → ∀ m, m ^ k ≠ factSum S := by
  have hdiv : (5 : ℕ) ∣ 9 + 1 := by norm_num
  have hlock := factorization_factSum_eq_of_dvd_succ hpos hmin hmem (by norm_num) hdiv
  have hfac : (9 : ℕ).factorial.factorization 5 = 1 := by
    have := factorization_factorial_two_mul_prime_sub_one 5 (by norm_num)
    norm_num at this ⊢
    exact this
  rw [hfac] at hlock
  exact ⟨hlock, not_powerful_of_factorization_eq_one (by norm_num) hlock,
    fun k hk m hm => not_pow_of_factorization_eq_one hlock k hk m hm⟩

/-- **Concrete instance: `m = 13`.** `7 ∣ 14` and `v_7(13!) = 1`. -/
theorem min_thirteen_locked {S : Finset ℕ} (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 13 ≤ n) (hmem : 13 ∈ S) :
    (factSum S).factorization 7 = 1 ∧ ¬ IsPowerful (factSum S) ∧
      ∀ k, 2 ≤ k → ∀ m, m ^ k ≠ factSum S := by
  have hdiv : (7 : ℕ) ∣ 13 + 1 := by norm_num
  have hlock := factorization_factSum_eq_of_dvd_succ hpos hmin hmem (by norm_num) hdiv
  have hfac : (13 : ℕ).factorial.factorization 7 = 1 := by
    have := factorization_factorial_two_mul_prime_sub_one 7 (by norm_num)
    norm_num at this ⊢
    exact this
  rw [hfac] at hlock
  exact ⟨hlock, not_powerful_of_factorization_eq_one (by norm_num) hlock,
    fun k hk m hm => not_pow_of_factorization_eq_one hlock k hk m hm⟩

end Erdos1108
