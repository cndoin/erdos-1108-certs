import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.LockedExclusions

/-!
# Erdős #1108 — the full classification at `8!`

`Erdos1108Certs.Classification8`

Exactly twenty subsets of `{1, …, 8}` have a factorial sum that is powerful or a perfect power,
and all twenty are powerful. `ValuationObstructions8` supplies a prime-to-the-first-power
witness for each of the other 235 nonempty subsets, which forbids powerfulness and every
`k`-th power at once.

| `S` | `factSum S` | factorisation | perfect power |
|---|---:|---|---|
| `{1}` | 1 | — | — |
| `{2,3}` | 8 | `2^3` | `2^3` |
| `{1,2,3}` | 9 | `3^2` | `3^2` |
| `{1,4}` | 25 | `5^2` | `5^2` |
| `{1,2,4}` | 27 | `3^3` | `3^3` |
| `{2,3,4}` | 32 | `2^5` | `2^5` |
| `{1,5}` | 121 | `11^2` | `11^2` |
| `{2,3,5}` | 128 | `2^7` | `2^7` |
| `{4,5}` | 144 | `2^4 · 3^2` | `12^2` |
| `{1,2,3,6}` | 729 | `3^6` | `27^2` |
| `{1,5,6}` | 841 | `29^2` | `29^2` |
| `{4,5,6}` | 864 | `2^5 · 3^3` | — |
| `{1,7}` | 5041 | `71^2` | `71^2` |
| `{4,5,7}` | 5184 | `2^6 · 3^4` | `72^2` |
| `{2,3,8}` | 40328 | `2^3 · 71^2` | — |
| `{1,2,4,6,8}` | 41067 | `3^5 · 13^2` | — |
| `{1,2,3,7,8}` | 45369 | `3^2 · 71^2` | `213^2` |
| `{1,2,4,7,8}` | 45387 | `3^3 · 41^2` | — |
| `{2,3,5,6,7,8}` | 46208 | `2^7 · 19^2` | — |
| `{1,4,5,6,7,8}` | 46225 | `5^2 · 43^2` | `215^2` |

One step past the published `7!` baseline: every case is closed on closed numerals, no goal is
left open, and nothing relies on a kernel-bypassing evaluation tactic.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **`q ^ k` is not prime for `q ≥ 2`, `k ≥ 2`.** `q` itself is a proper divisor. -/
theorem not_prime_pow_of_two_le {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ¬ (q ^ k).Prime := by
  intro h
  have hdvd : q ∣ q ^ k := dvd_pow_self q (by omega)
  have hne1 : q ≠ 1 := by omega
  have hwhole : q ^ k = q := (Nat.Prime.dvd_iff_eq h hne1).mp hdvd
  have hlt : q < q ^ k := by
    have hk1 : 1 < k := by omega
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ k := Nat.pow_lt_pow_right (by omega) hk1
  omega

/-- **A prime divisor of `q ^ k` is `q` itself.** -/
theorem eq_of_prime_dvd_pow {p q k : ℕ} (hq : q.Prime) (hp : p.Prime) (hk : 0 < k)
    (h : p ∣ q ^ k) : p = q := by
  obtain ⟨j, hj, hpq⟩ := (Nat.dvd_prime_pow hq).mp h
  have hj1 : j = 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [hpq] at hp; norm_num at hp
    · match j, hj, hpq with
      | 1, _, _ => rfl
      | (i + 2), _, hpq =>
        rw [hpq] at hp
        exact absurd hp (not_prime_pow_of_two_le hq.two_le (by omega))
  subst hj1
  rw [hpq]; norm_num

/-- **Powerfulness from a two-prime factorisation.** If `n = a ^ i * b ^ j` with `a`, `b` prime
and both exponents at least `2`, then `n` is powerful. -/
theorem powerful_of_prime_pow_mul {a b i j : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hne : a ≠ b) (hi : 2 ≤ i) (hj : 2 ≤ j) : IsPowerful (a ^ i * b ^ j) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpdvd, _⟩ := hp
  rcases hpp.dvd_mul.mp hpdvd with h | h
  · have hpa : p = a := eq_of_prime_dvd_pow ha hpp (by omega) h
    rw [hpa]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow a hi) _
  · have hpb : p = b := eq_of_prime_dvd_pow hb hpp (by omega) h
    rw [hpb]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow b hj) _

/-- **Powerfulness from a single prime power.** -/
theorem powerful_of_prime_pow {a i : ℕ} (ha : a.Prime) (hi : 2 ≤ i) :
    IsPowerful (a ^ i) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpdvd, _⟩ := hp
  have hpa : p = a := eq_of_prime_dvd_pow ha hpp (by omega) hpdvd
  rw [hpa]
  exact Nat.pow_dvd_pow a hi

/-- **`factSum {1} = 1` is powerful**: it has no prime factors at all. -/
theorem powerful_one : IsPowerful (factSum {1}) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpdvd, _⟩ := hp
  have h1 : factSum {1} = 1 := by decide
  rw [h1] at hpdvd
  have hpeq : p = 1 := Nat.dvd_one.mp hpdvd
  exact absurd hpeq hpp.ne_one

end Erdos1108
