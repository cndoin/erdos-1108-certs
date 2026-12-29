/-
Adapted from PrimeBook.lean by Florent Tariolle, copyright 2026.
Apache-2.0, see LICENSE and NOTICE in this directory.
The prime accounting now includes the arbitrary multiplier Q and variable scale K.
-/
module
public import ShiftCore
public import HeightBridge
import all PrimeBook
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

noncomputable section
set_option maxHeartbeats 800000
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard

private theorem cost_pair {n A J K Q : ℕ} (h : PrimitiveSum A J 1)
    (hk : 0 < K) (hq : 0 < Q) (hd : K^3 ∣ n.factorial)
    (hf : n.factorial * Q = K * (A*J)) (p : Nat.Primes) :
    0.464 * ((A.factorization p.val : ℝ) + J.factorization p.val) -
      0.928 * (primorial n * Q).factorization p.val -
      0.536 * (n.choose (n/2) * (n+1) * Q).factorization p.val -
      1.392 * (if p.val = 3 then 1 else 0) ≤
      contribution A J p + contribution J A p := by
  obtain ⟨ha,hb⟩ := prime_expenses h.a_pos h.b_pos hk hq hd hf p.property
  have cost := numerical_cost p _ _ _ ha hb
  push_cast at cost
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pj,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl] using cost
  · simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pa,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl,
      add_comm] using cost

public theorem pair_of_global (hg : Global Shape.Local) : PairEstimate := by
  intro n K Q A hn ha hk hq hd hf
  let J := A+1
  have h : PrimitiveSum A J 1 :=
    ⟨ha, Nat.succ_pos A, by decide, by simp [J,Nat.coprime_self_add_right],
      by simp, by simp, Or.inr (Or.inl rfl)⟩
  have hp := ((((HasPrimeSum.factorization A).add (HasPrimeSum.factorization J)).const_mul 0.464).sub
    ((HasPrimeSum.factorization (primorial n * Q)).const_mul 0.928))
  have hs := (hp.sub ((HasPrimeSum.factorization (n.choose (n/2) * (n+1) * Q)).const_mul 0.536)).sub
    (HasPrimeSum.three.const_mul 1.392)
  have hf1 : HasPrimeSum (contribution A J) (primeSum (contribution A J)) :=
    ⟨finite_contribution A J, rfl⟩
  have hf2 : HasPrimeSum (contribution J A) (primeSum (contribution J A)) :=
    ⟨finite_contribution J A, rfl⟩
  have hsum := Brocard.compare hs (hf1.add hf2) (cost_pair h hk hq hd hf)
  obtain ⟨h2,h3⟩ := small_orders hn ha h.b_pos hk hq hd hf
  have hleft := height_of_global hg h (by omega) h3
  have hright := height_of_global hg h.bac (by omega) (by omega)
  have eq : logHt J A 1 = logHt A J 1 := by rw [logHt,logHt,max_left_comm]
  rw [eq] at hright
  have heq : logHt A J 1 = log J := by
    rw [logHt,max_eq_left (show 1 ≤ J by omega),max_eq_right (show A ≤ J by omega)]
  rw [heq] at hleft hright
  dsimp [J] at hsum hleft hright
  linarith only [hsum,hleft,hright]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.pair_of_global
