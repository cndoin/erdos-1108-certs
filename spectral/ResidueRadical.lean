module
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

@[expose] public section
namespace Erdos1108.Spectral
open Finset

private theorem order_product (A p : ℕ) (f : ℕ → ℕ) :
    (∏ r ∈ A.primeFactors, r ^ f r).factorization p =
      if p ∈ A.primeFactors then f p else 0 := by
  rw [Nat.factorization_prod_apply (fun r hr =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  apply Eq.trans (sum_congr rfl (g := fun r => if r = p then f r else 0) ?_)
  · simp
  · intro r hr
    rw [(Nat.prime_of_mem_primeFactors hr).factorization_pow, Finsupp.single_apply]

private theorem residue_order {A L q y : ℕ} (hA : A ≠ 0) (hL : L ≠ 0)
    (he : A * L = y^q) (p : ℕ) :
    q ∣ A.factorization p % q + L.factorization p := by
  have h := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul hA hL, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul] at h
  apply (Nat.dvd_add_iff_left (dvd_mul_right q (A.factorization p / q))).mpr
  rw [add_right_comm, Nat.mod_add_div, h]
  exact dvd_mul_right _ _

/-- The q-th power of the radical of L divides L times the q-free part of A. -/
theorem residue_radical {A L q y : ℕ} (hA : A ≠ 0) (hL : L ≠ 0)
    (he : A * L = y^q) :
    (∏ p ∈ L.primeFactors, p)^q ∣
      L * ∏ p ∈ A.primeFactors, p^(A.factorization p % q) := by
  have hB : (∏ p ∈ A.primeFactors, p^(A.factorization p % q)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← prod_pow]
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) (mul_ne_zero hL hB)).mp
  intro p
  rw [order_product L p (fun _ => q), Nat.factorization_mul hL hB,
    Finsupp.add_apply, order_product A p (fun r => A.factorization r % q)]
  by_cases hp : p ∈ L.primeFactors
  · rw [ite_eq_left hp]
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.factorization_pos_of_dvd hL hd
    have ht := Nat.le_of_dvd (Nat.add_pos_right _ hpos) (residue_order hA hL he p)
    split
    · omega
    · rename_i hn
      have hx : ¬p ∣ A := fun h => hn (Nat.mem_primeFactors.mpr ⟨hpr,h,hA⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hx, Nat.zero_mod] at ht
      omega
  · rw [ite_eq_right hp]
    exact Nat.zero_le _

/-- Lower cost in L at every prime with nonzero order residue in A. -/
theorem residue_forced {A L q y : ℕ} (hA : A ≠ 0) (hL : L ≠ 0)
    (he : A * L = y^q) :
    (∏ p ∈ A.primeFactors, p^((q - A.factorization p % q) % q)) ∣ L := by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) hL).mp
  intro p
  rw [order_product A p (fun r => (q - A.factorization r % q) % q)]
  split
  · by_cases hz : A.factorization p % q = 0
    · simp [hz]
    · have ht := Nat.le_of_dvd (Nat.add_pos_left (Nat.pos_of_ne_zero hz) _)
        (residue_order hA hL he p)
      exact (Nat.mod_le _ _).trans (by omega)
  · exact Nat.zero_le _

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.residue_radical
#print axioms Erdos1108.Spectral.residue_forced
