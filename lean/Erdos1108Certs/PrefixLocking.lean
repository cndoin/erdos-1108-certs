import Erdos1108Certs.GeneralPowerLocking

namespace Erdos1108

open scoped BigOperators

private theorem pow_dvd_factorial_mul {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, p ^ e ∣ (p * e).factorial
  | 0 => by simp
  | e + 1 => by
    have ih := pow_dvd_factorial_mul hp e
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hmul : p * (e + 1) = (p * e + (p - 1)) + 1 := by
      rw [Nat.mul_add, mul_one]; omega
    have hle : p * e ≤ p * e + (p - 1) := by omega
    have hfact_dvd : (p * e).factorial ∣ (p * e + (p - 1)).factorial :=
      Nat.factorial_dvd_factorial hle
    have hp_dvd : p ∣ p * (e + 1) := dvd_mul_right p (e + 1)
    rw [pow_succ', hmul, Nat.factorial_succ, ← hmul]
    exact mul_dvd_mul hp_dvd (dvd_trans ih hfact_dvd)

/-- If `p` is prime and `p * e ≤ m`, then `p ^ e ∣ m!`. -/
theorem pow_dvd_factorial_of_mul_le {p e m : ℕ} (hp : p.Prime) (h : p * e ≤ m) :
    p ^ e ∣ m.factorial :=
  dvd_trans (pow_dvd_factorial_mul hp e) (Nat.factorial_dvd_factorial h)

/-- If every `t ∈ T` satisfies `p * e ≤ t`, then `p ^ e ∣ factSum T`. -/
theorem pow_dvd_factSum_of_forall_ge {T : Finset ℕ} {p e : ℕ} (hp : p.Prime)
    (hT : ∀ t ∈ T, p * e ≤ t) : p ^ e ∣ factSum T := by
  unfold factSum
  exact Finset.dvd_sum fun t ht => pow_dvd_factorial_of_mul_le hp (hT t ht)

private theorem factorization_add_eq_of_dvd {a b p e : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hva : a.factorization p = e) (hvb : p ^ (e + 1) ∣ b) :
    (a + b).factorization p = e := by
  have hpe_a : p ^ e ∣ a := by
    rw [hp.pow_dvd_iff_le_factorization ha, hva]
  have hpe1_na : ¬ p ^ (e + 1) ∣ a := by
    rw [hp.pow_dvd_iff_le_factorization ha, hva]
    omega
  have hpe_b : p ^ e ∣ b := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hvb
  have hpe_sum : p ^ e ∣ a + b := dvd_add hpe_a hpe_b
  have hpe1_nsum : ¬ p ^ (e + 1) ∣ a + b := by
    intro hsum
    exact hpe1_na ((Nat.dvd_add_left hvb).mp hsum)
  have hsum_ne : a + b ≠ 0 := by omega
  have hle : e ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hsum_ne).mp hpe_sum
  have hlt : ¬ e + 1 ≤ (a + b).factorization p := by
    intro hge
    exact hpe1_nsum ((hp.pow_dvd_iff_le_factorization hsum_ne).mpr hge)
  omega

/-- Exact valuation freezing for arbitrary finite prefix `P` and disjoint suffix `T`:
if `v_p(factSum P) = e` and every `t ∈ T` satisfies `p * (e + 1) ≤ t`, then
`v_p(factSum (P ∪ T)) = e`. -/
theorem factorization_factSum_union_eq {P T : Finset ℕ} {p e : ℕ} (hp : p.Prime)
    (hP : P.Nonempty) (hdisj : Disjoint P T) (hve : (factSum P).factorization p = e)
    (hT : ∀ t ∈ T, p * (e + 1) ≤ t) :
    (factSum (P ∪ T)).factorization p = e := by
  have hsum : factSum (P ∪ T) = factSum P + factSum T := by
    unfold factSum
    exact Finset.sum_union hdisj
  rw [hsum]
  have hPpos : 0 < factSum P := factSum_pos hP
  have hTb : p ^ (e + 1) ∣ factSum T := pow_dvd_factSum_of_forall_ge hp hT
  exact factorization_add_eq_of_dvd hp hPpos.ne' hve hTb

/-- **Hereditary Prefix-Locking Theorem (Powerful numbers):**
If a nonempty finite prefix `P` has non-powerful sum `factSum P`, then there exists a prime `p`
with `v_p(factSum P) = 1` such that for EVERY disjoint suffix `T ⊆ [2p, ∞)` of arbitrary
cardinality, `factSum (P ∪ T)` is NEVER powerful. -/
theorem not_powerful_of_prefix_not_powerful {P : Finset ℕ} (hP : P.Nonempty)
    (hnp : ¬ IsPowerful (factSum P)) :
    ∃ p : ℕ, p.Prime ∧ (factSum P).factorization p = 1 ∧
      ∀ T : Finset ℕ, Disjoint P T → (∀ t ∈ T, 2 * p ≤ t) →
        ¬ IsPowerful (factSum (P ∪ T)) := by
  have hPne : factSum P ≠ 0 := (factSum_pos hP).ne'
  unfold IsPowerful IsFull at hnp
  push Not at hnp
  rcases hnp with ⟨p, hp_mem, hndvd⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ factSum P := Nat.dvd_of_mem_primeFactors hp_mem
  have hv_ge1 : 1 ≤ (factSum P).factorization p :=
    (hp.pow_dvd_iff_le_factorization hPne).mp (by simpa [pow_one] using hpdvd)
  have hv_lt2 : ¬ 2 ≤ (factSum P).factorization p := by
    intro h2
    exact hndvd ((hp.pow_dvd_iff_le_factorization hPne).mpr h2)
  have hv1 : (factSum P).factorization p = 1 := by omega
  refine ⟨p, hp, hv1, fun T hdisj hT => ?_⟩
  have hT' : ∀ t ∈ T, p * (1 + 1) ≤ t := by
    intro t ht
    have := hT t ht
    omega
  have hval := factorization_factSum_union_eq hp hP hdisj hv1 hT'
  exact not_powerful_of_factorization_eq_one hp hval

private theorem exists_pow_of_forall_dvd_factorization {n k : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, k ∣ n.factorization p) : ∃ x : ℕ, x ^ k = n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / k), ?_⟩
  rw [← Finset.prod_pow]
  have heq : (∏ p ∈ n.primeFactors, (p ^ (n.factorization p / k)) ^ k) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul, Nat.div_mul_cancel (h p hp)]
  rw [heq, ← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

/-- **Hereditary Prefix-Locking Theorem (`k`-th powers):**
If `factSum P` is NOT a `k`-th power, then there exists a prime `p ∣ factSum P` with
`¬ k ∣ v_p(factSum P)` such that for EVERY disjoint suffix `T ⊆ [p * (v_p(factSum P) + 1), ∞)`
of arbitrary cardinality, `factSum (P ∪ T)` is NEVER a `k`-th power. -/
theorem not_pow_of_prefix_not_pow {P : Finset ℕ} {k : ℕ} (hP : P.Nonempty)
    (hnpow : ¬ ∃ x : ℕ, x ^ k = factSum P) :
    ∃ p : ℕ, p.Prime ∧ p ∈ (factSum P).primeFactors ∧ ¬ k ∣ (factSum P).factorization p ∧
      ∀ T : Finset ℕ, Disjoint P T →
        (∀ t ∈ T, p * ((factSum P).factorization p + 1) ≤ t) →
        ¬ ∃ y : ℕ, y ^ k = factSum (P ∪ T) := by
  have hPne : factSum P ≠ 0 := (factSum_pos hP).ne'
  have hex : ∃ p ∈ (factSum P).primeFactors, ¬ k ∣ (factSum P).factorization p := by
    by_contra hall
    push Not at hall
    exact hnpow (exists_pow_of_forall_dvd_factorization hPne hall)
  rcases hex with ⟨p, hp_mem, hndvd⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  refine ⟨p, hp, hp_mem, hndvd, fun T hdisj hT => ?_⟩
  rintro ⟨y, hy⟩
  have hval := factorization_factSum_union_eq hp hP hdisj rfl hT
  rw [← hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  exact hndvd ⟨y.factorization p, hval.symm⟩

/-- Prefix exponent gcd `G_pref(P) = gcd_{p | factSum P} v_p(factSum P)`. -/
def prefixGcd (P : Finset ℕ) : ℕ :=
  (factSum P).primeFactors.gcd (fun p => (factSum P).factorization p)

/-- **All-Exponent Prefix Locking Theorem:**
If every `t ∈ T` exceeds `p * (v_p(factSum P) + 1)` for all primes `p ∣ factSum P`, then ANY
exponent `k` with `y ^ k = factSum (P ∪ T)` MUST divide `prefixGcd P`. -/
theorem pow_exponent_dvd_prefixGcd {P T : Finset ℕ} {k y : ℕ} (hP : P.Nonempty)
    (hdisj : Disjoint P T)
    (hT : ∀ p ∈ (factSum P).primeFactors, ∀ t ∈ T, p * ((factSum P).factorization p + 1) ≤ t)
    (hy : y ^ k = factSum (P ∪ T)) :
    k ∣ prefixGcd P := by
  unfold prefixGcd
  refine Finset.dvd_gcd fun p hp_mem => ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hval := factorization_factSum_union_eq hp hP hdisj rfl (hT p hp_mem)
  rw [← hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  exact ⟨y.factorization p, hval.symm⟩

/-- If `prefixGcd P = 1`, then for every sufficiently large suffix `T`, `factSum (P ∪ T)` is
never a perfect power for ANY exponent `k ≥ 2`. -/
theorem not_perfectPower_of_prefixGcd_eq_one {P T : Finset ℕ} (hP : P.Nonempty)
    (hdisj : Disjoint P T) (hg : prefixGcd P = 1)
    (hT : ∀ p ∈ (factSum P).primeFactors, ∀ t ∈ T, p * ((factSum P).factorization p + 1) ≤ t) :
    ¬ IsPerfectPower (factSum (P ∪ T)) := by
  rintro ⟨k, hk, y, hy⟩
  have hdvd : k ∣ 1 := hg ▸ pow_exponent_dvd_prefixGcd hP hdisj hT hy
  have hle : k ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Concrete consequence for prefix `{1, 2}` (`1! + 2! = 3`): no subset `{1, 2} ∪ T` with
`T ⊆ [6, ∞)` is ever powerful (hence never a `k`-th power for any `k ≥ 2`). -/
theorem prefix_one_two_not_powerful_of_ge_six {T : Finset ℕ} (hT : ∀ t ∈ T, 6 ≤ t) :
    ¬ IsPowerful (factSum (({1, 2} : Finset ℕ) ∪ T)) := by
  have hdisj : Disjoint ({1, 2} : Finset ℕ) T := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h6 := hT x hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    omega
  have hsum : factSum ({1, 2} : Finset ℕ) = 3 := by decide
  have hv3 : (factSum ({1, 2} : Finset ℕ)).factorization 3 = 1 := by
    rw [hsum, Nat.Prime.factorization_self Nat.prime_three]
  have hT' : ∀ t ∈ T, 3 * (1 + 1) ≤ t := fun t ht => by have := hT t ht; omega
  have hval := factorization_factSum_union_eq Nat.prime_three (by simp) hdisj hv3 hT'
  exact not_powerful_of_factorization_eq_one Nat.prime_three hval

/-- Concrete consequence for prefix `{1, 2, 3}` (`1! + 2! + 3! = 9 = 3^2`): for every suffix
`T ⊆ [9, ∞)` and every exponent `k ≥ 3`, `factSum ({1, 2, 3} ∪ T)` is never a `k`-th power. -/
theorem prefix_one_two_three_not_pow_of_ge_three {T : Finset ℕ} {k : ℕ}
    (hT : ∀ t ∈ T, 9 ≤ t) (hk : 3 ≤ k) :
    ¬ ∃ y : ℕ, y ^ k = factSum (({1, 2, 3} : Finset ℕ) ∪ T) := by
  have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) T := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h9 := hT x hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    omega
  have hsum : factSum ({1, 2, 3} : Finset ℕ) = 3 ^ 2 := by decide
  have hv3 : (factSum ({1, 2, 3} : Finset ℕ)).factorization 3 = 2 := by
    rw [hsum, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hT' : ∀ t ∈ T, 3 * (2 + 1) ≤ t := fun t ht => by have := hT t ht; omega
  rintro ⟨y, hy⟩
  have hval := factorization_factSum_union_eq Nat.prime_three (by simp) hdisj hv3 hT'
  rw [← hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have hdvd : k ∣ 2 := ⟨y.factorization 3, hval.symm⟩
  have hle : k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

end Erdos1108
