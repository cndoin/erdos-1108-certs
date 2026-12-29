/-
Adapted from the cyclic DegreeSixBound module of OpenAI Math and the
Brocard-Ramanujan Lean project (copyright 2026 Florent Tariolle).
Apache-2.0, see LICENSE and NOTICE in this directory.
Charge the third term only at orders one and two.
-/
module
public import PrimitiveHeight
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

variable {A J C M : ℕ}


private def expense (A M : ℕ) (p : Nat.Primes) : ℝ :=
  0.364 * A.factorization p.val - 0.864 * M.factorization p.val -
    4 * (if p.val = 2 then 1 else 0) - 5 * (if p.val = 3 then 1 else 0)

private theorem trunc_place {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ}
    (h : PrimitiveSum A J C) (hm : 0 < M)
    (hs : ¬p.val ∣ M → ¬p.val ∣ A ∧ J.factorization p.val ≠ 1 ∧
      (p.val ∣ C → 3 ≤ C.factorization p.val))
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Allowed 2 p (y+x) (y-x) (expense A M p) := by
  have hM : (0:ℝ) ≤ M.factorization p.val := by positivity
  have hM' (hp : p.val ∣ M) : (1:ℝ) ≤ M.factorization p.val := by
    exact_mod_cast p.property.factorization_pos_of_dvd hm.ne' hp
  by_cases pc : p.val ∣ C
  · have hna : ¬p.val ∣ A := fun pa =>
      p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa pc)
    have he : (1:ℝ) ≤ C.factorization p.val := by
      exact_mod_cast p.property.factorization_pos_of_dvd h.c_pos.ne' pc
    have ht : 1 ≤ (C.factorization p.val:ℝ)/3 + 0.864 * M.factorization p.val := by
      by_cases pm : p.val ∣ M
      · linarith only [he,hM' pm]
      · have he3 : (3:ℝ) ≤ C.factorization p.val := by exact_mod_cast (hs pm).2.2 pc
        linarith only [he3,hM]
    apply divisor_place_truncated h hX hY hd hx hy pc <;> unfold expense <;>
      rw [Nat.factorization_eq_zero_of_not_dvd hna,Nat.cast_zero] <;>
      split_ifs <;> linarith only [ht,hM]
  apply unit_place h hX hY hd hx hy pc (powerGain p) (fun _ => rfl) (fun s => powerMarked s)
  · unfold expense
    by_cases h1 : J.factorization p.val = 1
    · have pj : p.val ∣ J := by
        by_contra hno
        rw [Nat.factorization_eq_zero_of_not_dvd hno] at h1
        omega
      have hna : ¬p.val ∣ A := fun pa =>
        p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa pj)
      have pm : p.val ∣ M := by_contra (fun hn => (hs hn).2.1 h1)
      rw [Nat.factorization_eq_zero_of_not_dvd hna,Nat.cast_zero,h1]
      norm_num [powerGain]
      split_ifs <;> linarith only [hM' pm]
    · have hg : powerGain p false (J.factorization p.val) = 0 := by
        simp [powerGain,powerRate,h1]
      rw [hg,add_zero]
      have hh := charge p (A.factorization p.val) (M.factorization p.val) (by
        intro hpos
        apply p.property.factorization_pos_of_dvd hm.ne'
        by_contra hn
        rw [Nat.factorization_eq_zero_of_not_dvd (hs hn).1] at hpos
        omega)
      split_ifs at hh ⊢ <;> linarith only [hh]
  · intro hp hk
    have hv : (A.factorization p.val:ℝ) ≤ 4 := by
      rw [hp]
      exact_mod_cast (show A.factorization 3 ≤ 4 by omega)
    unfold expense
    rw [ite_eq_left hp,ite_eq_right (show p.val ≠ 2 by omega)]
    linarith only [hM,hv]

/-- Outside M, A has no factors, J has no simple factors, and every prime
of C occurs at least three times. -/
public theorem truncated_height (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (hm : 0 < M)
    (hs : ∀ p : Nat.Primes, ¬p.val ∣ M → ¬p.val ∣ A ∧ J.factorization p.val ≠ 1 ∧
      (p.val ∣ C → 3 ≤ C.factorization p.val)) :
    0.364 * log A ≤ max (logHt A J C / 3) 10 + 17 + 0.864 * log M := by
  have hp : HasPrimeSum (expense A M)
      (0.364 * log A - 0.864 * log M - 4 * log 2 - 5 * log 3) :=
    ((((HasPrimeSum.factorization A).const_mul 0.364).sub
      ((HasPrimeSum.factorization M).const_mul 0.864)).sub
      (HasPrimeSum.two.const_mul 4)).sub (HasPrimeSum.three.const_mul 5)
  have ht := weighted_height hg h (by norm_num : (1:ℝ) < 2) overhead_two hp
    (fun p => trunc_place h hm (hs p))
  linarith only [ht]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.truncated_height
