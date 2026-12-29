module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section
namespace Erdos1108.Spectral
open Finset

/-- Count a large-hit event by the incidences of k-element subsets of
the hit sets. It is harmless to have further hits outside the event. -/
theorem moment_event (S P : Finset ℕ) (hits : ℕ → Finset ℕ)
    (hsub : ∀ m ∈ S, hits m ⊆ P) (k a : ℕ) :
    #{m ∈ S | a+k ≤ #(hits m)} * a^k ≤
      k.factorial * ∑ J ∈ P.powersetCard k, #{m ∈ S | J ⊆ hits m} := by
  have hcard (m : ℕ) (hm : m ∈ S) :
      ∑ J ∈ P.powersetCard k, (if J ⊆ hits m then 1 else 0 : ℕ) =
      (hits m).card.choose k := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one, ← card_powersetCard]
    congr 1
    ext J
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (hsub m hm),h.2⟩,h.1⟩⟩
  have he : ∑ J ∈ P.powersetCard k, #{m ∈ S | J ⊆ hits m} =
      ∑ m ∈ S, (hits m).card.choose k := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl hcard
  rw [he, mul_sum]
  conv_lhs => rw [← Nat.nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun m => a+k ≤ #(hits m)) S))
  apply sum_le_sum
  intro m hm
  have ha := (mem_filter.mp hm).2
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact le_trans (Nat.pow_le_pow_left (by omega) k)
    (Nat.pow_sub_le_descFactorial _ _)

/-- The main moment term still decays after a union over ternary
prefixes. Denominators have been cleared. -/
theorem ternary_cost (H : ℕ) :
    4^H * 3^H * 101^(10*H) ≤ 130^(10*H) := by
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by decide) H

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.moment_event
#print axioms Erdos1108.Spectral.ternary_cost
