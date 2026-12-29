module
public import FreshSimple
import all FreshSimple

public section
namespace Erdos1108.Spectral
open Finset

private theorem ord_fresh (S : Finset ℕ) (a p : ℕ) :
    (freshSimple S a).factorization p =
      if a.factorization p = 1 ∧ p ∉ S then 1 else 0 := by
  unfold freshSimple
  rw [order_subset _ (fun q h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1)]
  by_cases h : a.factorization p = 1
  · have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    simp [h,hm]
  · simp [h]

private theorem fresh_ne (S : Finset ℕ) (a : ℕ) : freshSimple S a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1).ne_zero

private theorem factor_mem {p a : ℕ} (h : a.factorization p ≠ 0) :
    p ∈ a.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff]

/-- Multiplying by factors already excluded changes no fresh simple primes. -/
theorem fresh_excluded {a b : ℕ} {S : Finset ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : b.primeFactors ⊆ S) : freshSimple S (a*b) = freshSimple S a := by
  apply Nat.eq_of_factorization_eq (fresh_ne _ _) (fresh_ne _ _)
  intro p
  rw [ord_fresh, ord_fresh, Nat.factorization_mul ha hb, Finsupp.add_apply]
  by_cases h : p ∈ S
  · simp [h]
  have hz : b.factorization p = 0 := by
    by_contra hn
    exact h (hs (factor_mem hn))
  simp [hz]

/-- The two sides of a cut have disjoint supports outside the excluded
primes once the prime divisors of their sum have been excluded. -/
theorem fresh_cut_product {a b : ℕ} {S : Finset ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a+b).primeFactors ⊆ S) :
    freshSimple S (a*b) = freshSimple S a * freshSimple S b := by
  apply Nat.eq_of_factorization_eq (fresh_ne _ _) (mul_ne_zero (fresh_ne _ _) (fresh_ne _ _))
  intro p
  rw [Nat.factorization_mul (fresh_ne _ _) (fresh_ne _ _), Finsupp.add_apply,
    ord_fresh, ord_fresh, ord_fresh, Nat.factorization_mul ha hb, Finsupp.add_apply]
  by_cases h : p ∈ S
  · simp [h]
  by_cases h1 : a.factorization p = 0
  · simp [h1]
  by_cases h2 : b.factorization p = 0
  · simp [h2]
  have hp := Nat.prime_of_mem_primeFactors (factor_mem h1)
  exact (h (hs (Nat.mem_primeFactors.mpr ⟨hp, dvd_add
    (Nat.dvd_of_mem_primeFactors (factor_mem h1))
    (Nat.dvd_of_mem_primeFactors (factor_mem h2)), by omega⟩))).elim

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.fresh_excluded
#print axioms Erdos1108.Spectral.fresh_cut_product
