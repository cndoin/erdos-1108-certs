module
public import PowerHeight
public import PowerCore
import all PrimeBook
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

noncomputable section
set_option maxHeartbeats 800000
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard

private theorem charge (p : Nat.Primes) (k a : ℕ) (ha : 0 < k → 1 ≤ a) :
    0.364 * (k:ℝ) - 0.864 * a - 1.092 * (if p.val = 3 then 1 else 0) ≤
    powerGain p true k := by
  by_cases hk : k = 0
  · have : (0:ℝ) ≤ a := by positivity
    subst k
    by_cases h : p.val = 3 <;> norm_num [powerGain,h]; linarith
  have hnat := ha (by omega)
  have : (1:ℝ) ≤ a := by exact_mod_cast hnat
  by_cases h1 : k = 1
  · subst k
    by_cases h : p.val = 3 <;> norm_num [powerGain,h] <;> linarith
  by_cases h : p.val = 3 <;> norm_num [powerGain,powerRate,h,hk,h1] <;> linarith

private theorem full_gain {J : ℕ} (hj : ∀ p : ℕ, p.Prime → p ∣ J → 2 ≤ J.factorization p)
    (p : Nat.Primes) : powerGain p false (J.factorization p.val) = 0 := by
  have h1 : J.factorization p.val ≠ 1 := by
    by_cases hp : p.val ∣ J
    · have := hj _ p.property hp
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hp]
  simp [powerGain,powerRate,h1]

public theorem powerful_of_global (hg : Global Shape.Local) : PowerfulEstimate := by
  intro n c Q A hn hc hq ha hd he hfull
  have he' : n.factorial * Q = c * (A*1) := by simpa using he
  have h : PrimitiveSum A (A+1) 1 :=
    ⟨ha, Nat.succ_pos A, by decide, by simp [Nat.coprime_self_add_right],
      by simp, by simp, Or.inr (Or.inl rfl)⟩
  have hcost (p : Nat.Primes) :
      0.364 * (A.factorization p.val:ℝ) -
      0.864 * (primorial n * Q).factorization p.val -
      1.092 * (if p.val = 3 then 1 else 0) ≤ powerContribution A (A+1) p := by
    rw [powerContribution, full_gain hfull, add_zero]
    apply charge
    intro hk
    exact (prime_expenses ha (by decide : 0 < 1) hc hq hd he' p.property).1 (by omega)
  have hs := (((HasPrimeSum.factorization A).const_mul 0.364).sub
    ((HasPrimeSum.factorization (primorial n * Q)).const_mul 0.864)).sub
    (HasPrimeSum.three.const_mul 1.092)
  have ht : HasPrimeSum (powerContribution A (A+1)) (primeSum (powerContribution A (A+1))) :=
    ⟨finite_powerContribution A (A+1), rfl⟩
  have hsum := Brocard.compare hs ht hcost
  obtain ⟨h2,h3⟩ := small_orders hn ha (by decide : 0 < 1) hc hq hd he'
  simp only [Nat.factorization_one, Finsupp.zero_apply, add_zero] at h2 h3
  have hb := powerHeight hg h (by omega) (by omega)
  rw [logHt, max_eq_left (show 1 ≤ A+1 by omega), max_eq_right (show A ≤ A+1 by omega)] at hb
  linarith only [hb,hsum]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.powerful_of_global
