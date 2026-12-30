import Erdos1108Certs.PrefixLocking

/-!
Finite algebra used in docs/SIMPLE_PRIME_SIEVE.md and docs/UNIFORM_CARDINALITY.md.
This file does not formalize the asymptotic estimates.
-/
namespace Erdos1108

/-- A simple prime in a prefix rules out every later multiple of N!.
Here N is the first unavailable index, not the final available index. -/
theorem simple_prime_excludes_completion {p x N : ℕ} (hp : p.Prime)
    (h1 : p ∣ x) (h2 : ¬ p ^ 2 ∣ x) (hN : 2 * p ≤ N) (u : ℕ) :
    ¬ IsPowerful (x + u * N.factorial) := by
  have htail : p ^ 2 ∣ u * N.factorial :=
    dvd_mul_of_dvd_right (pow_dvd_factorial_of_mul_le hp (by omega)) _
  have hm : p ∣ x + u * N.factorial :=
    dvd_add h1 (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) htail)
  have hn : x + u * N.factorial ≠ 0 := by
    intro hz
    apply h2
    have hx : x = 0 := by omega
    simp [hx]
  intro h
  have hs := h p (Nat.mem_primeFactors.mpr ⟨hp, hm, hn⟩)
  apply h2
  simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hs htail

/-- Congruence at the dense endpoint, with arbitrary later indices. -/
theorem dense_prefix_obstruction (u : ℕ) :
    ¬ IsPowerful (factSum (Finset.Icc 1 21) + u * Nat.factorial 22) := by
  have hv : factSum (Finset.Icc 1 21) = 53652269665821260313 := by
    decide +kernel
  rw [hv]
  exact simple_prime_excludes_completion (p := 11) (by decide) (by decide)
    (by decide) (by decide) u

/-- Three consecutive factorial phases with common initial weight.
Reduction in ZMod p gives the integer divisibility behind the mixing bound. -/
theorem three_phase_identity {p : ℕ} (x j : ZMod p) :
    x * ((j+2) * ((j+1)*x)) - ((j+1)*x)^2 - x*((j+1)*x) = 0 := by
  ring

#print axioms simple_prime_excludes_completion
#print axioms dense_prefix_obstruction
#print axioms three_phase_identity

end Erdos1108
