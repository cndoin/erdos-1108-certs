module
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- Distinct prime factors outside an arbitrary excluded set. -/
def freshRadical (S : Finset ℕ) (a : ℕ) := ∏ p ∈ a.primeFactors \ S, p

/-- The simple part after the same exclusions. -/
def freshSimple (S : Finset ℕ) (a : ℕ) :=
  ∏ p ∈ (a.primeFactors \ S).filter (fun p => a.factorization p = 1), p

private theorem order_subset (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (r : ℕ) :
    (∏ p ∈ P, p).factorization r = if r ∈ P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
  apply Eq.trans (sum_congr rfl (g := fun p => if p = r then 1 else 0) ?_)
  · simp
  · intro p h
    rw [(hp p h).factorization, Finsupp.single_apply]

/-- Large radical outside S forces large order-one support outside S. -/
theorem fresh_square (S : Finset ℕ) {a : ℕ} (ha : a ≠ 0) :
    freshRadical S a ^ 2 ∣ a * freshSimple S a := by
  have hp : ∀ p ∈ a.primeFactors \ S, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have hq : ∀ p ∈ (a.primeFactors \ S).filter (fun p => a.factorization p = 1),
      Nat.Prime p := fun p h => hp p (mem_filter.mp h).1
  unfold freshRadical freshSimple
  apply (Nat.factorization_le_iff_dvd
    (pow_ne_zero _ (prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero))
    (mul_ne_zero ha (prod_ne_zero_iff.mpr fun p h => (hq p h).ne_zero))).mp
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul ha (prod_ne_zero_iff.mpr fun p h => (hq p h).ne_zero),
    Finsupp.add_apply, order_subset _ hp, order_subset _ hq]
  simp only [mem_filter]
  by_cases h : p ∈ a.primeFactors \ S
  · have hd := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1
    have ht := (hp p h).factorization_pos_of_dvd ha hd
    simp only [h, true_and, ite_true]
    split <;> omega
  · simp [h]

/-- Changing the factorial used to normalize the tail costs at most the
ratio of the two factorials. -/
theorem fresh_scale (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    freshRadical S (a*b) ∣ b * freshRadical S a := by
  have hp (c : ℕ) : ∀ p ∈ c.primeFactors \ S, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  unfold freshRadical
  apply (Nat.factorization_le_iff_dvd
    (prod_ne_zero_iff.mpr fun p h => (hp (a*b) p h).ne_zero)
    (mul_ne_zero hb (prod_ne_zero_iff.mpr fun p h => (hp a p h).ne_zero))).mp
  intro p
  rw [Nat.factorization_mul hb (prod_ne_zero_iff.mpr fun p h => (hp a p h).ne_zero),
    Finsupp.add_apply, order_subset _ (hp (a*b)), order_subset _ (hp a)]
  split
  · rename_i h
    obtain ⟨hm,hs⟩ := mem_sdiff.mp h
    have hpr := Nat.prime_of_mem_primeFactors hm
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hm) with hpa|hpb
    · have hl := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hpa,ha⟩,hs⟩
      rw [ite_eq_left hl]
      omega
    · have ht := hpr.factorization_pos_of_dvd hb hpb
      omega
  · exact Nat.zero_le _

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.fresh_square
#print axioms Erdos1108.Spectral.fresh_scale
