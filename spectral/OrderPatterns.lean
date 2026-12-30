module
public import OffsetLock
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
namespace Erdos1108.Spectral
open Finset

/-- Avoid every previous subset product at once. For the application
B is the set of possible next minima that fail the order test. -/
theorem pattern_escape (S I : Finset ℕ) (bad : Finset ℕ → Finset ℕ)
    {M : ℕ} (h : ∀ J ⊆ I, (bad J).card ≤ M)
    (hs : 2^I.card * M < S.card) : ∃ m ∈ S, ∀ J ⊆ I, m ∉ bad J := by
  have hc : (I.powerset.biUnion bad).card ≤ 2^I.card * M := by
    calc
      _ ≤ ∑ J ∈ I.powerset, (bad J).card := card_biUnion_le
      _ ≤ ∑ _J ∈ I.powerset, M := sum_le_sum fun J hJ => h J (mem_powerset.mp hJ)
      _ = _ := by simp
  by_contra! hf
  apply hs.not_ge
  refine le_trans (card_le_card ?_) hc
  intro m hm
  obtain ⟨J,hJ,hb⟩ := hf m hm
  exact mem_biUnion.mpr ⟨J,mem_powerset.mpr hJ,hb⟩

/-- A parity mismatch gives an odd order in the extended product. -/
theorem pattern_product {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.factorization p % 2 ≠ b.factorization p % 2) :
    (a*b).factorization p % 2 = 1 := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.pattern_escape
#print axioms Erdos1108.Spectral.pattern_product
