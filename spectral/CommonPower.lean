module
public import NextOrder
import all NextOrder

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- A common divisor forces its full completion, and leaves q copies
of every prime of the value outside that common divisor. -/
theorem common_completion {q a M : ℕ} {f : ℕ → ℕ} (hf : NextOrder q f)
    (ha : a ≠ 0) (h : M ∣ a)
    (hs : ∀ p ∈ a.primeFactors, f (a.factorization p) = 0) :
    (freshRadical M.primeFactors a)^q * (M * orderMultiplier f M) ∣ a := by
  have hc := completed_radical hf ha (ne_zero_of_dvd_ne_zero ha h)
  have hu : orderMultiplier f a = 1 := by
    unfold orderMultiplier
    exact prod_eq_one fun p hp => by rw [hs p hp, pow_zero]
  rwa [Nat.gcd_eq_right h, hu, mul_one] at hc

/-- The completed divisor is itself a q-th power. -/
private theorem completed_power {q M : ℕ} (hq : 0 < q) (hm : M ≠ 0) :
    ∃ r : ℕ, M * orderMultiplier (fun i => (q-i%q)%q) M = r^q := by
  let e := fun p => M.factorization p + (q-M.factorization p % q)%q
  refine ⟨∏ p ∈ M.primeFactors, p^(e p / q), ?_⟩
  calc
    _ = (∏ p ∈ M.primeFactors, p^M.factorization p) *
          orderMultiplier (fun i => (q-i%q)%q) M :=
      congrArg (fun t => t * orderMultiplier (fun i => (q-i%q)%q) M)
        (Nat.prod_primeFactors_pow_factorization hm)
    _ = _ := by
      unfold orderMultiplier
      rw [← prod_mul_distrib, ← prod_pow]
      apply prod_congr rfl
      intro p _
      rw [← pow_add, ← pow_mul, Nat.div_mul_cancel (show q ∣ e p from round_dvd hq _)]

/-- All q-th powers in the family are the same completed divisor times
another q-th power. -/
theorem common_power {q M x : ℕ} (hq : 0 < q) (hx : x ≠ 0) (h : M ∣ x^q) :
    ∃ z : ℕ, x^q = (M * orderMultiplier (fun i => (q-i%q)%q) M) * z^q := by
  have hp : x^q ≠ 0 := pow_ne_zero _ hx
  obtain ⟨r,hr⟩ := completed_power hq (ne_zero_of_dvd_ne_zero hp h)
  have hd := common_completion (power_next hq) hp h (by
    intro p _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod_right]
    simp)
  rw [hr] at hd ⊢
  have hrx := (Nat.pow_dvd_pow_iff hq.ne').mp ((dvd_mul_left _ _).trans hd)
  obtain ⟨z,hz⟩ := hrx
  exact ⟨z, by rw [hz, mul_pow]⟩

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.common_completion
#print axioms Erdos1108.Spectral.common_power
