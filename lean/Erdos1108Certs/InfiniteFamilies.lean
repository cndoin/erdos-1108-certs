import Mathlib
import Erdos1108Certs.Core

/-!
# Erdős #1108 — infinite families

`Erdos1108Certs.InfiniteFamilies`

Two theoretical theorems covering *infinitely many* starting indices `m`, with no bound on
`n` and no restriction on the size of the subset.

The engine is `factorization_factSum_eq_min`: when the least index `m` of `S` satisfies
`p ∣ m + 1`, the `p`-adic valuation of `factSum S` equals that of `m!`, no matter how far the
subset extends. That single valuation then kills powerfulness and every `k`-th power at once.

## Family 1

`m = 2p - 1`: here `m + 1 = 2p`, so `p ∣ m + 1` and `p` occurs in `m!` exactly once
(`p` itself is the only multiple of `p` up to `m`, and `p ^ 2 > 2p - 1`). Hence the locked
valuation is `1`, which is odd and not `≥ 2` — so no member of the family is powerful and no
member is a `k`-th power for any `k ≥ 2`.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- `2p - 1 < p ^ 2` for `p ≥ 2` — the reason `p ^ 2` exceeds the whole range of the family. -/
theorem two_mul_sub_one_lt_sq {p : ℕ} (hp : 2 ≤ p) : 2 * p - 1 < p ^ 2 := by
  have h3 : 2 * p ≤ p * p := by
    calc 2 * p = p * 2 := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p hp
  have h4 : p ^ 2 = p * p := pow_two p
  omega

/-- `p` occurs exactly once in `(2p - 1)!` for a prime `p`.

Legendre's formula writes the exponent as `∑ i ∈ Ico 1 b, n / p ^ i`. For `n = 2p - 1` and
`b = 2` the sum has the single term `n / p = 1`: `p ≤ n` gives `n / p ≥ 1`, and `2p ≤ n`
would give `p ^ 2 ≤ n`, which `two_mul_sub_one_lt_sq` forbids. -/
theorem factorization_factorial_two_mul_prime_sub_one (p : ℕ) (hp : p.Prime) :
    ((2 * p - 1).factorial).factorization p = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hn0 : 2 * p - 1 ≠ 0 := by omega
  have hlog : Nat.log p (2 * p - 1) < 2 := by
    refine Nat.log_lt_of_lt_pow hn0 ?_
    calc 2 * p - 1 < p ^ 2 := two_mul_sub_one_lt_sq hp2
      _ = p ^ 2 := rfl
  rw [Nat.factorization_factorial hp hlog]
  -- the `Ico 1 2` sum has the single term `n / p ^ 1`
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hIco, Finset.sum_singleton]
  -- `(2p - 1) / p = 1`: from `p ≤ 2p - 1` and `2p - 1 < 2p`
  have hle : p ≤ 2 * p - 1 := by omega
  rw [pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hle) (by omega : 2 * p - 1 < (1 + 1) * p)

/-- **Family 1: `m = 2p - 1` is never powerful and never a `k`-th power.**

For every prime `p` and every finite set `S` of positive integers whose minimum is `2p - 1`,
the factorial sum has `p`-adic valuation exactly `1`. Consequently `factSum S` is not
powerful, and is not `m ^ k` for any `k ≥ 2` and any `m`. -/
theorem factorization_factSum_eq_one_of_min_eq_two_mul_prime_sub_one
    {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 2 * p - 1 ≤ n) (hmem : 2 * p - 1 ∈ S) :
    (factSum S).factorization p = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  -- `p ∣ m + 1` where `m = 2p - 1`
  have hdiv : p ∣ 2 * p - 1 + 1 := by
    have : 2 * p - 1 + 1 = 2 * p := by omega
    rw [this]
    exact dvd_mul_left p 2
  have hlock := factorization_factSum_eq_min ⟨_, hmem⟩ hmin hmem hp hdiv
  rw [hlock, factorization_factorial_two_mul_prime_sub_one p hp]

/-- **Family 1, powerful form.** No member of the family is powerful. -/
theorem not_powerful_of_min_eq_two_mul_prime_sub_one {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 2 * p - 1 ≤ n) (hmem : 2 * p - 1 ∈ S) :
    ¬ IsPowerful (factSum S) := by
  refine not_powerful_of_factorization_eq_one hp ?_
  exact factorization_factSum_eq_one_of_min_eq_two_mul_prime_sub_one hp hpos hmin hmem

/-- **Family 1, perfect-power form.** No member of the family is a `k`-th power, `k ≥ 2`. -/
theorem not_pow_of_min_eq_two_mul_prime_sub_one {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ n ∈ S, 0 < n)
    (hmin : ∀ n ∈ S, 2 * p - 1 ≤ n) (hmem : 2 * p - 1 ∈ S) :
    ∀ k, 2 ≤ k → ∀ m, m ^ k ≠ factSum S := by
  have h1 := factorization_factSum_eq_one_of_min_eq_two_mul_prime_sub_one hp hpos hmin hmem
  intro k hk m hm
  exact not_pow_of_factorization_eq_one h1 k hk m hm

/-! ## Family 2: `m = q - 1` for an odd prime `q`

Here `m + 1 = q`. No factor of `(q - 1)!` is divisible by `q`, so its `q`-adic valuation is `0`.
Every subsequent factorial is divisible by `q`, so any factorial sum with minimum index
`q - 1` also has `q`-adic valuation `0`. -/

/-- **`q` occurs zero times in `(q - 1)!`** — no multiple of `q` is below `q`. -/
theorem factorization_factorial_prime_sub_one (q : ℕ) (hq : q.Prime) :
    ((q - 1).factorial).factorization q = 0 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq0 : q ≠ 0 := hq.ne_zero
  -- every `i ≥ 1` has `q ^ i ≥ q > q - 1`, so the Legendre sum is empty
  have hlog : Nat.log q (q - 1) < 1 := by
    refine Nat.log_lt_of_lt_pow (by omega : q - 1 ≠ 0) ?_
    simpa using (by omega : q - 1 < q)
  rw [Nat.factorization_factorial hq hlog]
  have hIco : Finset.Ico 1 1 = (∅ : Finset ℕ) := by decide
  rw [hIco, Finset.sum_empty]

/-- **`q` occurs exactly once in `(2q - 1)!`** — so the family `m = 2q - 1` has valuation `1`
for the prime `q` itself, which is the content of Family 1 with `p = q`. -/
theorem factorization_factorial_two_mul_prime_sub_one_self (q : ℕ) (hq : q.Prime) :
    ((2 * q - 1).factorial).factorization q = 1 :=
  factorization_factorial_two_mul_prime_sub_one q hq

/-! ## A general factorial valuation: `v_p(m!) = m / p` below `p ^ 2`

Legendre's sum reduces to its first term whenever `m < p ^ 2`, so the valuation is exactly
`m / p`. This is the tool the square family below needs. -/

/-- **`v_p(m!) = m / p` when `p ≤ m < p ^ 2`.** -/
theorem factorization_factorial_eq_div {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0)
    (hlt : m < p ^ 2) : (m.factorial).factorization p = m / p := by
  have hlog : Nat.log p m < 2 := Nat.log_lt_of_lt_pow hm0 (by simpa using hlt)
  rw [Nat.factorization_factorial hp hlog]
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hIco, Finset.sum_singleton, pow_one]

/-! ## Family 3: factorial sums with minimum index `m = 2tp - 1` are never squares

Take `t ≥ 1` and a prime `p > 2t`. Then `m = 2tp - 1` satisfies `p ∣ m + 1` and
`m = p(2t-1) + (p-1)`, so `m / p = 2t - 1`. Because `2t < p` we also have `m < p ^ 2`, so
`v_p(m!) = 2t - 1`, an **odd** number.

The minimal-index lock then pins `v_p(factSum S) = 2t - 1`. A perfect square has every prime
valuation even, so no member of this family is a square — for every `t` and every prime
`p > 2t`, with no bound on the size of `S`. -/

/-- **`p` does not divide `2tp - 1`**, so `m / p = 2t - 1`.

The division is exact because `2tp - 1 = p(2t-1) + (p-1)` and `p - 1 < p`. -/
theorem div_two_mul_mul_prime_sub_one {t p : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    (2 * t * p - 1) / p = 2 * t - 1 := by
  have h1 : (2 * t - 1).succ = 2 * t := by omega
  have hab : p * (2 * t - 1) + p = p * (2 * t) := by
    calc p * (2 * t - 1) + p = p * (2 * t - 1).succ := by rw [Nat.mul_succ]
      _ = p * (2 * t) := by rw [h1]
  have hcomm : 2 * t * p = p * (2 * t) := Nat.mul_comm (2 * t) p
  have hkey : 2 * t * p - 1 = p * (2 * t - 1) + (p - 1) := by omega
  rw [hkey]
  refine Nat.div_eq_of_lt_le (by nlinarith) ?_
  have hlt : p - 1 < p := by omega
  nlinarith

/-- **`v_p((2tp - 1)!) = 2t - 1` when `2t < p`.** -/
theorem factorization_factorial_even_mul_prime_sub_one {t p : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (htp : 2 * t < p) : ((2 * t * p - 1).factorial).factorization p = 2 * t - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hm0 : 2 * t * p - 1 ≠ 0 := by
    have : 1 ≤ 2 * t := by omega
    have : p ≤ 2 * t * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have hlt : 2 * t * p - 1 < p ^ 2 := by
    have h1 : 2 * t ≤ p - 1 := by omega
    have h2 : 2 * t * p ≤ (p - 1) * p := Nat.mul_le_mul_right p h1
    have h3 : (p - 1) * p = p * p - p := by
      rw [Nat.sub_mul, one_mul]
    have h4 : p * p = p ^ 2 := (pow_two p).symm
    omega
  rw [factorization_factorial_eq_div hp hm0 hlt, div_two_mul_mul_prime_sub_one hp2 ht]

/-- **If the minimum index is `m = 2tp - 1`, then `factSum S` is never a perfect square.**

For any `t ≥ 1` and prime `p` with `2t < p`, every finite set `S` of positive integers whose
minimum is `2tp - 1` has `(factSum S).factorization p = 2t - 1`, which is odd. A square has all
prime valuations even, so `factSum S` is never a square — at any size. -/
theorem factorization_factSum_eq_of_min_eq_even_mul_prime_sub_one {S : Finset ℕ} {t p : ℕ}
    (hp : p.Prime) (ht : 1 ≤ t) (htp : 2 * t < p)
    (hmin : ∀ n ∈ S, 2 * t * p - 1 ≤ n) (hmem : 2 * t * p - 1 ∈ S) :
    (factSum S).factorization p = 2 * t - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  -- `p ∣ m + 1` where `m = 2tp - 1`
  have hdiv : p ∣ 2 * t * p - 1 + 1 := by
    have hpos : 1 ≤ 2 * t * p := by
      have h1 : 0 < 2 * t := by omega
      have h2 : 0 < p := hp.pos
      exact Nat.mul_pos h1 h2
    have heq : 2 * t * p - 1 + 1 = 2 * t * p := by omega
    rw [heq]
    exact ⟨2 * t, by rw [Nat.mul_comm p (2 * t)]⟩
  have hlock := factorization_factSum_eq_min ⟨_, hmem⟩ hmin hmem hp hdiv
  rw [hlock, factorization_factorial_even_mul_prime_sub_one hp ht htp]

/-- **Squares are excluded from Family 3.**

If `2t < p` for a prime `p` and `t ≥ 1`, then no finite set with minimum `2tp - 1` has a square
factorial sum. -/
theorem not_sq_of_min_eq_even_mul_prime_sub_one {S : Finset ℕ} {t p : ℕ}
    (hp : p.Prime) (ht : 1 ≤ t) (htp : 2 * t < p)
    (hmin : ∀ n ∈ S, 2 * t * p - 1 ≤ n) (hmem : 2 * t * p - 1 ∈ S) :
    ¬ ∃ x, x ^ 2 = factSum S := by
  rintro ⟨x, hx⟩
  have hodd := factorization_factSum_eq_of_min_eq_even_mul_prime_sub_one hp ht htp hmin hmem
  -- the valuation of a square at any prime is even
  have hsq : (factSum S).factorization p = 2 * x.factorization p := by
    rw [← hx, Nat.factorization_pow]
    simp [Finsupp.smul_apply, mul_comm]
  rw [hodd] at hsq
  omega

end Erdos1108
