module
public import FreshSimple
import all FreshSimple

@[expose] public section
namespace Erdos1108.Spectral
open Finset

private theorem ord_simple (a p : ℕ) :
    (freshSimple ∅ a).factorization p = if a.factorization p = 1 then 1 else 0 := by
  unfold freshSimple
  rw [order_subset _ (fun q h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1)]
  by_cases h : a.factorization p = 1
  · have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    simp [h,hm]
  · simp [h]

private theorem simple_ne (a : ℕ) : freshSimple ∅ a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1).ne_zero

private theorem rad_ne (a M : ℕ) : freshRadical M.primeFactors a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1).ne_zero

private theorem ord_bound {a M : ℕ} (ha : a ≠ 0) (hM : M ≠ 0) (p : ℕ) :
    let r := (freshRadical M.primeFactors a).factorization p
    let g := (Nat.gcd a M).factorization p
    let s := (freshSimple ∅ a).factorization p
    let t := (freshSimple ∅ M).factorization p
    2*r+g+min t g ≤ a.factorization p+s ∧
      2*r+2*g+t ≤ M.factorization p+a.factorization p+s := by
  dsimp only
  unfold freshRadical
  rw [ord_simple, ord_simple, Nat.factorization_gcd ha hM, Finsupp.inf_apply,
      order_subset _ (fun q h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1)]
  by_cases h : p ∈ a.primeFactors \ M.primeFactors
  · rw [ite_eq_left h]
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    have hap : a.factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    have hmp : M.factorization p = 0 := by
      by_contra h0
      exact hn (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    split_ifs <;> omega
  · rw [ite_eq_right h]
    split_ifs <;> omega

/-- After reduction the numerator also pays for shared order-one primes of M. -/
theorem reduced_radical {a M : ℕ} (ha : a ≠ 0) (hM : M ≠ 0) :
    (freshRadical M.primeFactors a)^2 * Nat.gcd a M *
      Nat.gcd (freshSimple ∅ M) (Nat.gcd a M) ∣ a * freshSimple ∅ a := by
  have hg : Nat.gcd a M ≠ 0 := Nat.gcd_ne_zero_left ha
  have hr := pow_ne_zero 2 (rad_ne a M)
  have ht : Nat.gcd (freshSimple ∅ M) (Nat.gcd a M) ≠ 0 := Nat.gcd_ne_zero_left (simple_ne M)
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hr hg) ht)
    (mul_ne_zero ha (simple_ne a))).mp
  intro p
  rw [Nat.factorization_mul (mul_ne_zero hr hg) ht, Finsupp.add_apply,
    Nat.factorization_gcd (simple_ne M) hg, Finsupp.inf_apply,
    Nat.factorization_mul hr hg, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Nat.factorization_mul ha (simple_ne a), Finsupp.add_apply]
  exact (ord_bound ha hM p).1

/-- Each order-one prime of the modulus has to be paid for by the
reduced numerator, the denominator, or an order-one prime of a. -/
theorem modulus_simple {a M : ℕ} (ha : a ≠ 0) (hM : M ≠ 0) :
    (freshRadical M.primeFactors a)^2 * (Nat.gcd a M)^2 * freshSimple ∅ M ∣
      M * a * freshSimple ∅ a := by
  have hg := pow_ne_zero 2 (Nat.gcd_ne_zero_left (n := M) ha)
  have hr := pow_ne_zero 2 (rad_ne a M)
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) (simple_ne M))
    (mul_ne_zero (mul_ne_zero hM ha) (simple_ne a))).mp
  intro p
  rw [Nat.factorization_mul (mul_ne_zero hr hg) (simple_ne M), Nat.factorization_mul hr hg,
    Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_mul (mul_ne_zero hM ha) (simple_ne a), Nat.factorization_mul hM ha]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (ord_bound ha hM p).2

end Erdos1108.Spectral

#print axioms Erdos1108.Spectral.reduced_radical
#print axioms Erdos1108.Spectral.modulus_simple
