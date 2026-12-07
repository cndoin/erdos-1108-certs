import Erdos1108Certs.Core

namespace Erdos1108

open scoped BigOperators

private theorem exists_pow_eq_of_factorization {R k : ℕ} (hR : R ≠ 0)
    (h : ∀ p ∈ R.primeFactors, R.factorization p / k * k = R.factorization p) :
    ∃ a : ℕ, a ^ k = R := by
  refine ⟨∏ p ∈ R.primeFactors, p ^ (R.factorization p / k), ?_⟩
  rw [← Finset.prod_pow]
  calc
    _ = ∏ p ∈ R.primeFactors, p ^ R.factorization p :=
      Finset.prod_congr rfl fun p hp => by rw [← pow_mul, h p hp]
    _ = R := (Nat.prod_primeFactors_pow_factorization hR).symm

private theorem isPowerful_of_pow_eq {a k R : ℕ} (hk : 2 ≤ k) (ha : a ^ k = R) :
    IsPowerful R := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ a ^ k := ha.symm ▸ Nat.dvd_of_mem_primeFactors hp
  have hpa : p ∣ a := hpp.dvd_of_dvd_pow hpd
  rw [← ha]
  exact (Nat.pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd hpa k)

/-- A positive powerful number whose prime divisors all have fifth powers larger
than the number is a square or a cube. An exponent of three leaves room for
only one distinct prime factor, since a second would contribute at least two. -/
theorem isPowerful_iff_sq_or_cube_of_lt_pow_five
    {R : ℕ} (hR : 0 < R) (hprime : ∀ p ∈ R.primeFactors, R < p ^ 5) :
    IsPowerful R ↔ (∃ a : ℕ, a ^ 2 = R) ∨ (∃ b : ℕ, b ^ 3 = R) := by
  constructor
  · intro hpowerful
    have hexp_le (p : ℕ) (hp : p ∈ R.primeFactors) : R.factorization p ≤ 4 := by
      by_contra! h
      have hdiv := (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (k := 5) hR.ne'
      exact (not_le_of_gt (hprime p hp)) (Nat.le_of_dvd hR (hdiv.mpr h))
    by_cases hcube : ∃ p ∈ R.primeFactors, R.factorization p = 3
    · obtain ⟨p, hp, hp3⟩ := hcube
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hpdiv : p ^ 3 ∣ R := (hpprime.pow_dvd_iff_le_factorization hR.ne').mpr hp3.ge
      refine Or.inr (exists_pow_eq_of_factorization hR.ne' fun q hq => ?_)
      have hpq : p = q := by
        by_contra hne
        have hcop := Nat.coprime_pow_primes 3 2 hpprime (Nat.prime_of_mem_primeFactors hq) hne
        have hprod : p ^ 3 * q ^ 2 ≤ R :=
          Nat.le_of_dvd hR (hcop.mul_dvd_of_dvd_of_dvd hpdiv (hpowerful q hq))
        rcases le_total p q with hle | hle
        · have hmono : p ^ 2 ≤ q ^ 2 := by gcongr
          have hbound : p ^ 5 ≤ p ^ 3 * q ^ 2 := by
            rw [show p ^ 5 = p ^ 3 * p ^ 2 from pow_add p 3 2]
            exact Nat.mul_le_mul_left _ hmono
          exact (not_le_of_gt (hprime p hp)) (hbound.trans hprod)
        · have hmono : q ^ 3 ≤ p ^ 3 := by gcongr
          have hbound : q ^ 5 ≤ p ^ 3 * q ^ 2 := by
            rw [show q ^ 5 = q ^ 3 * q ^ 2 from pow_add q 3 2]
            exact Nat.mul_le_mul_right _ hmono
          exact (not_le_of_gt (hprime q hq)) (hbound.trans hprod)
      subst q
      simp [hp3]
    · refine Or.inl (exists_pow_eq_of_factorization hR.ne' fun p hp => ?_)
      have hlow :=
        ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hR.ne').mp
          (hpowerful p hp)
      have hupp := hexp_le p hp
      have hne : R.factorization p ≠ 3 := fun h => hcube ⟨p, hp, h⟩
      omega
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact isPowerful_of_pow_eq (by decide : 2 ≤ 2) ha
    · exact isPowerful_of_pow_eq (by decide : 2 ≤ 3) hb

end Erdos1108
