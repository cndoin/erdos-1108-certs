module
public import FreshSimple
import all FreshSimple

public section
namespace Erdos1108.Spectral
open Finset

/-- Removing the common divisor from a factorial cut costs its square,
even when the common divisor does not divide the prescribed modulus.
The radical excludes every prime of the modulus and of the full sum. -/
theorem cut_radical {a b M : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : M ∣ b) (S : Finset ℕ) (hs : M.primeFactors ⊆ S)
    (hf : (a+b).primeFactors ⊆ S) :
    freshRadical S (a*b)^2 * (M * Nat.gcd a b ^ 2) ∣
      (a*b * freshSimple S (a*b)) * Nat.gcd a M := by
  have hc := mul_ne_zero ha hb
  have hn := ne_zero_of_dvd_ne_zero hb hm
  have hg := Nat.gcd_ne_zero_left (n := M) ha
  have hd := Nat.gcd_ne_zero_left (n := b) ha
  have hr : freshRadical S (a*b) ≠ 0 := prod_ne_zero_iff.mpr fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1).ne_zero
  have hp : freshSimple S (a*b) ≠ 0 := prod_ne_zero_iff.mpr fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1).ne_zero
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (pow_ne_zero 2 hr) (mul_ne_zero hn (pow_ne_zero 2 hd)))
    (mul_ne_zero (mul_ne_zero hc hp) hg)).mp
  intro p
  have hq := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr) (mul_ne_zero hc hp)).mpr
    (fresh_square S hc) p
  have hv := (Nat.factorization_le_iff_dvd hn hb).mpr hm p
  rw [Nat.factorization_mul (pow_ne_zero 2 hr) (mul_ne_zero hn (pow_ne_zero 2 hd)),
    Nat.factorization_mul hn (pow_ne_zero 2 hd), Nat.factorization_pow (n := Nat.gcd a b),
    Nat.factorization_mul (mul_ne_zero hc hp) hg, Nat.factorization_gcd ha hn,
    Nat.factorization_gcd ha hb, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.inf_apply,
    Finsupp.inf_apply]
  by_cases h : p ∈ S
  · have hz' : (freshRadical S (a*b)).factorization p = 0 := by
      unfold freshRadical
      rw [order_subset _ (fun q hq' =>
        Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq').1)]
      simp [h]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hz',
      Nat.factorization_mul hc hp, Nat.factorization_mul ha hb,
      Finsupp.add_apply, Finsupp.add_apply]
    omega
  have hu : M.factorization p = 0 := by
    by_contra hne
    apply h
    apply hs
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have he : min (a.factorization p) (b.factorization p) = 0 := by
    by_contra hne
    have h1 : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have h2 : p ∈ b.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    exact h (hf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h1,
      dvd_add (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2),
      by omega⟩))
  rw [hu, he]
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.cut_radical
