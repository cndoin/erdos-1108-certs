/-
Adapted from the cyclic DegreeSixBound module of OpenAI Math and the
Brocard-Ramanujan Lean project (copyright 2026 Florent Tariolle).
Apache-2.0, see LICENSE and NOTICE in this directory.
Bound a primitive sum using support of A, simple factors of J and size of C.
-/
module
public import UnitPlace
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

private def value (A C M D : ℕ) (p : Nat.Primes) : ℝ :=
  0.364 * A.factorization p.val - 0.864 * M.factorization p.val -
    0.5 * D.factorization p.val - 2/3 * C.factorization p.val -
    4 * (if p.val = 2 then 1 else 0) - 5 * (if p.val = 3 then 1 else 0)

private theorem place {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ}
    (h : PrimitiveSum A J C)
    (hm : 0 < A.factorization p.val → 1 ≤ M.factorization p.val)
    (hd' : J.factorization p.val = 1 → 1 ≤ D.factorization p.val)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Allowed 2 p (y+x) (y-x) (value A C M D p) := by
  have hM : (0:ℝ) ≤ M.factorization p.val := by positivity
  have hD : (0:ℝ) ≤ D.factorization p.val := by positivity
  have hC : (0:ℝ) ≤ C.factorization p.val := by positivity
  by_cases pc : p.val ∣ C
  · apply divisor_place h hX hY hd hx hy pc
    have hna : ¬p.val ∣ A := fun pa =>
      p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa pc)
    unfold value
    rw [Nat.factorization_eq_zero_of_not_dvd hna,Nat.cast_zero]
    split_ifs <;> linarith only [hM,hD]
  apply unit_place h hX hY hd hx hy pc (powerGain p) (fun _ => rfl) (fun s => powerMarked s)
  · have hf : -0.5 * (D.factorization p.val:ℝ) ≤ powerGain p false (J.factorization p.val) := by
      by_cases hj : J.factorization p.val = 1
      · rw [hj]
        norm_num [powerGain]
        exact hd' hj
      · simp only [powerGain, powerRate, Bool.false_eq_true, ite_false, ite_eq_right hj,
          zero_mul, ite_self]
        linarith
    have hh := charge p _ _ hm
    unfold value
    split_ifs at hh ⊢ <;> linarith only [hh,hf,hC]
  · intro hp hk
    have hv : (A.factorization p.val:ℝ) ≤ 4 := by
      rw [hp]
      exact_mod_cast (show A.factorization 3 ≤ 4 by omega)
    unfold value
    rw [ite_eq_left hp,ite_eq_right (show p.val ≠ 2 by omega)]
    linarith only [hM,hD,hC,hv]

/-- Global step shared by the q = 2 and q = 4 place estimates. -/
public theorem weighted_height (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    {q T : ℝ} {f : Nat.Primes → ℝ} (hq : 1 < q)
    (ho : log 2 + hex.delta + max 0 (log 3 + budget q) ≤ 3)
    (hs : HasPrimeSum f (T - 4 * log 2 - 5 * log 3))
    (hloc : ∀ (p : Nat.Primes) {x y : PadicAlgCl p.val} {X Y : ℤ},
      X.natAbs = A → Y.natAbs = J → Y-X = C → x^2 = X → y^2 = Y →
      Allowed q p (y+x) (y-x) (f p)) :
    T ≤ max (logHt A J C / 3) 10 + 17 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum f ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget q) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) q _ _ cap hω stable avoid
      (fun _ ↦ mem) hq hs.fin hc.fin
    · intro _ σ
      rw [map_add,map_sub]
      exact (arch h hX hY hd (by rw [← map_pow,hx,map_intCast])
        (by rw [← map_pow,hy,map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add,map_sub]
      refine ⟨fun _ ↦ f p - hex.padMin (σ y+σ x) (σ y-σ x),
        fun _ ↦ ?_, by simp⟩
      exact hloc p hX hY hd (by rw [← map_pow,hx,map_intCast])
        (by rw [← map_pow,hy,map_intCast])
    · have hL : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith only [hL,log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq,card,show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  unfold L at hb
  linarith only [hb,ho,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

public theorem primitive_height (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (hm : ∀ p : Nat.Primes, 0 < A.factorization p.val → 1 ≤ M.factorization p.val)
    (hd' : ∀ p : Nat.Primes, J.factorization p.val = 1 → 1 ≤ D.factorization p.val) :
    0.364 * log A ≤ max (logHt A J C / 3) 10 + 17 + 0.864 * log M +
      0.5 * log D + 2/3 * log C := by
  have hs : HasPrimeSum (value A C M D)
      (0.364 * log A - 0.864 * log M - 0.5 * log D - 2/3 * log C -
        4 * log 2 - 5 * log 3) :=
    ((((((HasPrimeSum.factorization A).const_mul 0.364).sub
      ((HasPrimeSum.factorization M).const_mul 0.864)).sub
      ((HasPrimeSum.factorization D).const_mul 0.5)).sub
      ((HasPrimeSum.factorization C).const_mul (2/3))).sub
      (HasPrimeSum.two.const_mul 4)).sub (HasPrimeSum.three.const_mul 5)
  have ht := weighted_height hg h (by norm_num : (1:ℝ) < 2) overhead_two hs
    (fun p => place h (hm p) (hd' p))
  linarith only [ht]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.primitive_height
