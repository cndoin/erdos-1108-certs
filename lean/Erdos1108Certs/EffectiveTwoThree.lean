import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.LockedExclusions

/-!
# Erdős #1108 — effective arithmetic reduction engine for $r = 2$ and $r = 3$

`Erdos1108Certs.EffectiveTwoThree`

Formalizes the deterministic $p$-adic valuation-one locking reductions underlying the effective
$r = 2$ and $r = 3$ theorems (Paper Theorems 4 & 5):

1. `two_term_upper_bound_of_prime`:
   for `2 ≤ n1 < n2`, a prime `p` with `p ≤ n1 < 2 * p`, and `IsPowerful (n1! + n2!)`, we have `n2 < 2 * p`.
2. `two_term_prime_dvd_cofactor`:
   for `2 ≤ n1 < n2`, a prime `q` with `q ≤ n1` and `n2 < 2 * q`, and `IsPowerful (n1! + n2!)`,
   we have `q ∣ (1 + n2! / n1!)`.
3. `three_term_n2_upper_bound`:
   for `2 ≤ n1 < n2 < n3`, a prime `p` with `p ≤ n1 < 2 * p`, and `IsPowerful (n1! + n2! + n3!)`,
   we have `n2 < 2 * p`.
4. `three_term_n3_upper_bound`:
   for `2 ≤ n1 < n2 < n3`, a prime `p2` with `p2 ≤ n1`, `n2 < 2 * p2`, `¬ (p2 ∣ 1 + n2! / n1!)`,
   and `IsPowerful (n1! + n2! + n3!)`, we have `n3 < 2 * p2`.
5. `prefix_6_9_n3_bound` and `prefix_10_12_n3_bound`:
   the two non-powerful exceptional prefixes `(6, 9)` (locked by `p = 101`) and `(10, 12)`
   (locked by `p = 19`) force `n3 ≤ 201` and `n3 ≤ 37`, respectively.
-/

open Nat

namespace Erdos1108

/-! ## Helper lemmas -/

/-- If `p` is prime and `2 * p ≤ n`, then `p ^ 2 ∣ n!`. -/
theorem sq_dvd_factorial_of_two_mul_le {p n : ℕ} (hp : p.Prime) (h : 2 * p ≤ n) :
    p ^ 2 ∣ n.factorial := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : p ∣ 2 * p := dvd_mul_left p 2
  have h2 : p ∣ (2 * p - 1).factorial := Nat.dvd_factorial hp.pos (by omega)
  have hmul : p * p ∣ (2 * p) * (2 * p - 1).factorial := Nat.mul_dvd_mul h1 h2
  have hfact : (2 * p).factorial = (2 * p) * (2 * p - 1).factorial := by
    have hsucc : 2 * p = (2 * p - 1) + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ, ← hsucc]
  have hsq : p ^ 2 ∣ (2 * p).factorial := by
    rw [pow_two, hfact]
    exact hmul
  exact dvd_trans hsq (Nat.factorial_dvd_factorial h)

/-- If `p` is prime and `p ≤ m < 2 * p`, then `p ^ 1 ∣ m!` and `¬ p ^ 2 ∣ m!`. -/
theorem dvd_and_not_sq_dvd_factorial_of_range {p m : ℕ} (hp : p.Prime)
    (hle : p ≤ m) (hlt : m < 2 * p) :
    p ^ 1 ∣ m.factorial ∧ ¬ p ^ 2 ∣ m.factorial := by
  have hval : (m.factorial).factorization p = 1 :=
    factorization_factorial_eq_one_of_lt_two_mul hp hle hlt
  have hne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  constructor
  · exact (hp.pow_dvd_iff_le_factorization hne).mpr (by omega)
  · intro h2
    have hle2 := (hp.pow_dvd_iff_le_factorization hne).mp h2
    omega

/-- Algebraic factoring `n1! + n2! = n1! * (1 + n2! / n1!)` for `n1 ≤ n2`. -/
theorem add_factorial_eq_mul_cofactor {n1 n2 : ℕ} (h : n1 ≤ n2) :
    n1.factorial + n2.factorial = n1.factorial * (1 + n2.factorial / n1.factorial) := by
  have hdvd : n1.factorial ∣ n2.factorial := Nat.factorial_dvd_factorial h
  rw [Nat.mul_add, mul_one, Nat.mul_div_cancel' hdvd]

/-- If `p ^ 1 ∣ x`, `¬ p ^ 2 ∣ x`, and `p ^ 2 ∣ y`, then `¬ IsPowerful (x + y)`. -/
theorem not_powerful_add_of_exact_one_and_sq_dvd {p x y : ℕ} (hp : p.Prime)
    (h1 : p ^ 1 ∣ x) (h2 : ¬ p ^ 2 ∣ x) (h3 : p ^ 2 ∣ y) :
    ¬ IsPowerful (x + y) := by
  have hsplit := pow_dvd_add_and_not_of_exact hp h1 h2 h3
  have hv1 : (x + y).factorization p = 1 :=
    factorization_eq_one_of_dvd_not_dvd_sq hp hsplit.1 hsplit.2
  exact not_powerful_of_factorization_eq_one hp hv1

private lemma fact6_eq : Nat.factorial 6 = 720 := by decide

private lemma fact9_eq : Nat.factorial 9 = 362880 := by
  have h6 : Nat.factorial 6 = 720 := fact6_eq
  have h7 : Nat.factorial 7 = 7 * Nat.factorial 6 := Nat.factorial_succ 6
  have h8 : Nat.factorial 8 = 8 * Nat.factorial 7 := Nat.factorial_succ 7
  have h9 : Nat.factorial 9 = 9 * Nat.factorial 8 := Nat.factorial_succ 8
  omega

private lemma fact10_eq : Nat.factorial 10 = 3628800 := by
  have h9 : Nat.factorial 9 = 362880 := fact9_eq
  have h10 : Nat.factorial 10 = 10 * Nat.factorial 9 := Nat.factorial_succ 9
  omega

private lemma fact12_eq : Nat.factorial 12 = 479001600 := by
  have h10 : Nat.factorial 10 = 3628800 := fact10_eq
  have h11 : Nat.factorial 11 = 11 * Nat.factorial 10 := Nat.factorial_succ 10
  have h12 : Nat.factorial 12 = 12 * Nat.factorial 11 := Nat.factorial_succ 11
  omega

/-! ## Main effective reduction theorems for $r = 2$ and $r = 3$ -/

/-- **1. Upper bound on `n2` for two-term powerful factorial sums.** -/
theorem two_term_upper_bound_of_prime {n1 n2 p : ℕ}
    (_hn1 : 2 ≤ n1) (_hn12 : n1 < n2) (hp : p.Prime)
    (hle : p ≤ n1) (hlt : n1 < 2 * p)
    (hpow : IsPowerful (n1.factorial + n2.factorial)) :
    n2 < 2 * p := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := dvd_and_not_sq_dvd_factorial_of_range hp hle hlt
  have h3 : p ^ 2 ∣ n2.factorial := sq_dvd_factorial_of_two_mul_le hp h
  exact not_powerful_add_of_exact_one_and_sq_dvd hp h1 h2 h3 hpow

/-- **2. Every prime `q ∈ (n2 / 2, n1]` must divide the two-term cofactor `1 + n2! / n1!`.** -/
theorem two_term_prime_dvd_cofactor {n1 n2 q : ℕ}
    (_hn1 : 2 ≤ n1) (hn12 : n1 < n2) (hq : q.Prime)
    (hle : q ≤ n1) (hlt : n2 < 2 * q)
    (hpow : IsPowerful (n1.factorial + n2.factorial)) :
    q ∣ (1 + n2.factorial / n1.factorial) := by
  by_contra hndvd
  have hfac_eq : n1.factorial + n2.factorial =
      n1.factorial * (1 + n2.factorial / n1.factorial) :=
    add_factorial_eq_mul_cofactor (by omega)
  have hv_n1 : (n1.factorial).factorization q = 1 :=
    factorization_factorial_eq_one_of_lt_two_mul hq hle (by omega)
  have hv_cof : (1 + n2.factorial / n1.factorial).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  have hne1 : n1.factorial ≠ 0 := Nat.factorial_ne_zero n1
  have hne2 : 1 + n2.factorial / n1.factorial ≠ 0 := by simp
  have hv_sum : (n1.factorial + n2.factorial).factorization q = 1 := by
    rw [hfac_eq, Nat.factorization_mul hne1 hne2, Finsupp.add_apply, hv_n1, hv_cof]
  exact not_powerful_of_factorization_eq_one hq hv_sum hpow

/-- **3. Upper bound on `n2` for three-term powerful factorial sums.** -/
theorem three_term_n2_upper_bound {n1 n2 n3 p : ℕ}
    (_hn1 : 2 ≤ n1) (_hn12 : n1 < n2) (hn23 : n2 < n3) (hp : p.Prime)
    (hle : p ≤ n1) (hlt : n1 < 2 * p)
    (hpow : IsPowerful (n1.factorial + n2.factorial + n3.factorial)) :
    n2 < 2 * p := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := dvd_and_not_sq_dvd_factorial_of_range hp hle hlt
  have h3a : p ^ 2 ∣ n2.factorial := sq_dvd_factorial_of_two_mul_le hp h
  have h3b : p ^ 2 ∣ n3.factorial := sq_dvd_factorial_of_two_mul_le hp (by omega)
  have h3 : p ^ 2 ∣ n2.factorial + n3.factorial := dvd_add h3a h3b
  have hpow' : IsPowerful (n1.factorial + (n2.factorial + n3.factorial)) := by
    rwa [← Nat.add_assoc]
  exact not_powerful_add_of_exact_one_and_sq_dvd hp h1 h2 h3 hpow'

/-- **4. Upper bound on `n3` from a non-dividing prime `p2 ∈ (n2 / 2, n1]`.** -/
theorem three_term_n3_upper_bound {n1 n2 n3 p2 : ℕ}
    (_hn1 : 2 ≤ n1) (hn12 : n1 < n2) (_hn23 : n2 < n3) (hp2 : p2.Prime)
    (hle : p2 ≤ n1) (hlt : n2 < 2 * p2)
    (hndvd : ¬ (p2 ∣ (1 + n2.factorial / n1.factorial)))
    (hpow : IsPowerful (n1.factorial + n2.factorial + n3.factorial)) :
    n3 < 2 * p2 := by
  by_contra h
  push Not at h
  have hfac_eq : n1.factorial + n2.factorial =
      n1.factorial * (1 + n2.factorial / n1.factorial) :=
    add_factorial_eq_mul_cofactor (by omega)
  have hv_n1 : (n1.factorial).factorization p2 = 1 :=
    factorization_factorial_eq_one_of_lt_two_mul hp2 hle (by omega)
  have hv_cof : (1 + n2.factorial / n1.factorial).factorization p2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  have hne1 : n1.factorial ≠ 0 := Nat.factorial_ne_zero n1
  have hne2 : 1 + n2.factorial / n1.factorial ≠ 0 := by simp
  have hne12 : n1.factorial + n2.factorial ≠ 0 := by
    have := Nat.factorial_pos n1
    omega
  have hv12 : (n1.factorial + n2.factorial).factorization p2 = 1 := by
    rw [hfac_eq, Nat.factorization_mul hne1 hne2, Finsupp.add_apply, hv_n1, hv_cof]
  have h1 : p2 ^ 1 ∣ n1.factorial + n2.factorial :=
    (hp2.pow_dvd_iff_le_factorization hne12).mpr (by omega)
  have h2 : ¬ p2 ^ 2 ∣ n1.factorial + n2.factorial := by
    intro hsq
    have := (hp2.pow_dvd_iff_le_factorization hne12).mp hsq
    omega
  have h3 : p2 ^ 2 ∣ n3.factorial := sq_dvd_factorial_of_two_mul_le hp2 h
  exact not_powerful_add_of_exact_one_and_sq_dvd hp2 h1 h2 h3 hpow

/-- **4b. Every prime `q ∈ (n3 / 2, n1]` must divide the three-term cofactor
`1 + n2! / n1! + n3! / n1!`.** -/
theorem three_term_prime_dvd_cofactor {n1 n2 n3 q : ℕ}
    (_hn1 : 2 ≤ n1) (hn12 : n1 < n2) (hn23 : n2 < n3) (hq : q.Prime)
    (hle : q ≤ n1) (hlt : n3 < 2 * q)
    (hpow : IsPowerful (n1.factorial + n2.factorial + n3.factorial)) :
    q ∣ (1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial) := by
  by_contra hndvd
  have hdvd12 : n1.factorial ∣ n2.factorial := Nat.factorial_dvd_factorial (by omega)
  have hdvd13 : n1.factorial ∣ n3.factorial := Nat.factorial_dvd_factorial (by omega)
  have hfac_eq : n1.factorial + n2.factorial + n3.factorial =
      n1.factorial * (1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial) := by
    rw [Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_div_cancel' hdvd12, Nat.mul_div_cancel' hdvd13]
  have hv_n1 : (n1.factorial).factorization q = 1 :=
    factorization_factorial_eq_one_of_lt_two_mul hq hle (by omega)
  have hv_cof : (1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  have hne1 : n1.factorial ≠ 0 := Nat.factorial_ne_zero n1
  have hne2 : 1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial ≠ 0 := by
    simp [Nat.add_assoc]
  have hv_sum : (n1.factorial + n2.factorial + n3.factorial).factorization q = 1 := by
    rw [hfac_eq, Nat.factorization_mul hne1 hne2, Finsupp.add_apply, hv_n1, hv_cof]
  exact not_powerful_of_factorization_eq_one hq hv_sum hpow

/-- **5a. Exceptional prefix `(6, 9)` upper bound:** locked by `p = 101` (`6! + 9! = 6! · 5 · 101`). -/
theorem prefix_6_9_n3_bound {n3 : ℕ} (_h9 : 9 < n3)
    (hpow : IsPowerful ((6 : ℕ).factorial + (9 : ℕ).factorial + n3.factorial)) :
    n3 ≤ 201 := by
  by_contra h
  push Not at h
  have hp101 : Nat.Prime 101 := by norm_num
  have h1 : 101 ^ 1 ∣ (6 : ℕ).factorial + (9 : ℕ).factorial := by
    rw [fact6_eq, fact9_eq]; norm_num
  have h2 : ¬ 101 ^ 2 ∣ (6 : ℕ).factorial + (9 : ℕ).factorial := by
    rw [fact6_eq, fact9_eq]; norm_num
  have h3 : 101 ^ 2 ∣ n3.factorial := sq_dvd_factorial_of_two_mul_le hp101 (by omega)
  exact not_powerful_add_of_exact_one_and_sq_dvd hp101 h1 h2 h3 hpow

/-- **5b. Exceptional prefix `(10, 12)` upper bound:** locked by `p = 19` (`10! + 12! = 10! · 7 · 19`). -/
theorem prefix_10_12_n3_bound {n3 : ℕ} (_h12 : 12 < n3)
    (hpow : IsPowerful ((10 : ℕ).factorial + (12 : ℕ).factorial + n3.factorial)) :
    n3 ≤ 37 := by
  by_contra h
  push Not at h
  have hp19 : Nat.Prime 19 := by norm_num
  have h1 : 19 ^ 1 ∣ (10 : ℕ).factorial + (12 : ℕ).factorial := by
    rw [fact10_eq, fact12_eq]; norm_num
  have h2 : ¬ 19 ^ 2 ∣ (10 : ℕ).factorial + (12 : ℕ).factorial := by
    rw [fact10_eq, fact12_eq]; norm_num
  have h3 : 19 ^ 2 ∣ n3.factorial := sq_dvd_factorial_of_two_mul_le hp19 (by omega)
  exact not_powerful_add_of_exact_one_and_sq_dvd hp19 h1 h2 h3 hpow

end Erdos1108
