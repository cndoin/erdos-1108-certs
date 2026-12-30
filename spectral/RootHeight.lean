/-
Adapted from the cyclic DegreeSixBound module of OpenAI Math and the
Brocard-Ramanujan Lean project (copyright 2026 Florent Tariolle).
Apache-2.0, see LICENSE and NOTICE in this directory.
Bound a primitive sum using the factorial support and the root of a perfect power.
-/
module
public import PrimitiveHeight
import all LowJets
import all PowerHeight
import all PowerBook
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith

noncomputable section
set_option maxHeartbeats 1800000
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix

variable {A J C M D : ℕ}

private theorem charge_left (p : Nat.Primes) (k a : ℕ) (ha : 0 < k → 1 ≤ a) :
    0.309 * (k:ℝ) - 0.809 * a - 0.927 * (if p.val = 3 then 1 else 0) ≤
    gain p true k := by
  by_cases hk : k = 0
  · have : (0:ℝ) ≤ a := by positivity
    subst k
    by_cases h : p.val = 3 <;> norm_num [gain,h]; linarith
  have hnat := ha (by omega)
  have : (1:ℝ) ≤ a := by exact_mod_cast hnat
  by_cases h1 : k = 1
  · subst k
    by_cases h : p.val = 3 <;> norm_num [gain,h] <;> linarith
  by_cases h : p.val = 3 <;> norm_num [gain,rate,h,hk,h1] <;> linarith

private theorem charge_root (p : Nat.Primes) (k a b : ℕ)
    (ha : 0 < k → 1 ≤ a ∨ 2 ≤ k ∧ 1 ≤ b) :
    0.155 * (k:ℝ) - 0.809 * a - 0.31 * b - 0.465 * (if p.val = 3 then 1 else 0) ≤
    gain p false k := by
  have ha0 : (0:ℝ) ≤ a := by positivity
  have hb0 : (0:ℝ) ≤ b := by positivity
  by_cases hk : k = 0
  · subst k
    by_cases h : p.val = 3 <;> norm_num [gain,h] <;> linarith
  have hcost : (0.31:ℝ) ≤ 0.809 * a + 0.31 * b := by
    rcases ha (by omega) with h | h
    · linarith [show (1:ℝ) ≤ a by exact_mod_cast h]
    · linarith [show (1:ℝ) ≤ b by exact_mod_cast h.2]
  by_cases h1 : k = 1
  · subst k
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by specialize ha (by decide); omega)
    by_cases h : p.val = 3 <;> norm_num [gain,h] <;> linarith
  by_cases h : p.val = 3 <;> norm_num [gain,rate,h,hk,h1] <;> linarith

private def weight (A J C M D : ℕ) (p : Nat.Primes) : ℝ :=
  0.309 * A.factorization p.val + 0.155 * J.factorization p.val -
    0.809 * M.factorization p.val - 0.31 * D.factorization p.val -
    2/3 * C.factorization p.val -
    4 * (if p.val = 2 then 1 else 0) - 5 * (if p.val = 3 then 1 else 0)

private theorem at_prime {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ}
    (h : PrimitiveSum A J C)
    (hm : 0 < A.factorization p.val → 1 ≤ M.factorization p.val)
    (hd' : 0 < J.factorization p.val → 1 ≤ M.factorization p.val ∨
      2 ≤ J.factorization p.val ∧ 1 ≤ D.factorization p.val)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Allowed 4 p (y+x) (y-x) (weight A J C M D p) := by
  have hM : (0:ℝ) ≤ M.factorization p.val := by positivity
  have hD : (0:ℝ) ≤ D.factorization p.val := by positivity
  have hC : (0:ℝ) ≤ C.factorization p.val := by positivity
  by_cases pc : p.val ∣ C
  · apply divisor_place h hX hY hd hx hy pc
    have hna : ¬p.val ∣ A := fun pa =>
      p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa pc)
    have hnj : ¬p.val ∣ J := fun pj =>
      p.property.not_dvd_one (h.bc.gcd_eq_one ▸ Nat.dvd_gcd pj pc)
    unfold weight
    rw [Nat.factorization_eq_zero_of_not_dvd hna,Nat.factorization_eq_zero_of_not_dvd hnj,
      Nat.cast_zero]
    split_ifs <;> linarith only [hM,hD]
  apply unit_place h hX hY hd hx hy pc (gain p) (fun _ => rfl) (fun s => marked s)
  · unfold weight
    by_cases pa : p.val ∣ A
    · have hnj : ¬p.val ∣ J := fun pj =>
        p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa pj)
      rw [Nat.factorization_eq_zero_of_not_dvd hnj,Nat.cast_zero,show gain p false 0 = 0 from rfl]
      have hh := charge_left p _ _ hm
      split_ifs at hh ⊢ <;> linarith only [hh,hC,hD]
    · rw [Nat.factorization_eq_zero_of_not_dvd pa,Nat.cast_zero,show gain p true 0 = 0 from rfl]
      have hh := charge_root p _ _ _ hd'
      split_ifs at hh ⊢ <;> linarith only [hh,hC]
  · intro hp hk
    have hv : (A.factorization p.val:ℝ) + J.factorization p.val ≤ 4 := by
      rw [hp]
      exact_mod_cast (show A.factorization 3 + J.factorization 3 ≤ 4 by omega)
    have hj : (0:ℝ) ≤ J.factorization p.val := by positivity
    unfold weight
    rw [ite_eq_left hp,ite_eq_right (show p.val ≠ 2 by omega)]
    linarith only [hM,hD,hC,hv,hj]

public theorem root_height (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (hm : ∀ p : Nat.Primes, 0 < A.factorization p.val → 1 ≤ M.factorization p.val)
    (hd' : ∀ p : Nat.Primes, 0 < J.factorization p.val → 1 ≤ M.factorization p.val ∨
      2 ≤ J.factorization p.val ∧ 1 ≤ D.factorization p.val) :
    0.309 * log A + 0.155 * log J ≤ max (logHt A J C / 3) 10 + 17 + 0.809 * log M +
      0.31 * log D + 2/3 * log C := by
  have hs : HasPrimeSum (weight A J C M D)
      (0.309 * log A + 0.155 * log J - 0.809 * log M - 0.31 * log D - 2/3 * log C -
        4 * log 2 - 5 * log 3) :=
    (((((((HasPrimeSum.factorization A).const_mul 0.309).add
      ((HasPrimeSum.factorization J).const_mul 0.155)).sub
      ((HasPrimeSum.factorization M).const_mul 0.809)).sub
      ((HasPrimeSum.factorization D).const_mul 0.31)).sub
      ((HasPrimeSum.factorization C).const_mul (2/3))).sub
      (HasPrimeSum.two.const_mul 4)).sub (HasPrimeSum.three.const_mul 5)
  have ho : log 2 + hex.delta + max 0 (log 3 + budget 4) ≤ 3 := by
    linarith [overhead,log_pos (show (1:ℝ) < 3 by norm_num)]
  have ht := weighted_height hg h (by norm_num : (1:ℝ) < 4) ho hs
    (fun p => at_prime h (hm p) (hd' p))
  linarith only [ht]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.root_height
