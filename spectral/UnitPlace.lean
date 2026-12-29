/-
Adapted from the cyclic DegreeSixBound module of OpenAI Math and the
Brocard-Ramanujan Lean project (copyright 2026 Florent Tariolle).
Apache-2.0, see LICENSE and NOTICE in this directory.
Allow a nonunit third summand and absorb small orders at 3 explicitly.
-/
module
public import DivisorPlace
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import all LowJets
import all HeightBridge
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith

noncomputable section
set_option maxHeartbeats 1200000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real
variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J C : ℕ}

/-- A place where the third summand is a unit. Low wild orders cost a fixed 3. -/
public theorem unit_place (h : PrimitiveSum A J C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) (pc : ¬p.val ∣ C)
    {q g : ℝ} (f : Bool → ℕ → ℝ) (hf : ∀ s, f s 0 = 0)
    (hmark : ∀ {z : PadicAlgCl p.val} (s : Bool) {k : ℕ}, 0 < k → (p.val = 3 → 5 ≤ k) →
      JBound (z - ε s) ((k:ℝ)/2) ((k:ℝ)/2 - 1) → hex.Local p q z (f s k))
    (hg : g ≤ f true (A.factorization p.val) + f false (J.factorization p.val))
    (hbad : p.val = 3 → A.factorization 3 + J.factorization 3 < 5 → g ≤ -3) :
    Allowed q p (y+x) (y-x) g := by
  have ha := coarseRoot (p:=p) hX h.a_pos hx
  have hb := coarseRoot (p:=p) hY h.b_pos hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx, Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero,
    sq_sub_sq] at hc
  have ht' := hb.sub ha
  obtain ⟨hr,ht⟩ := unit_factors hc.val (hb.add ha).val ht'.val
  have ht'' := ht'.exact ht
  rw [Allowed,padMin,hr.padVal,ht.padVal,min_self,mul_zero,sub_zero]
  refine ⟨?_, by change 0 ≤ 2/3*w p; exact mul_nonneg (by norm_num) (w_bounds p).1⟩
  by_cases hlow : p.val = 3 ∧ A.factorization 3 + J.factorization 3 < 5
  · have hg3 := hbad hlow.1 hlow.2
    have hw : w p = 0 := by simp [w,hlow.1]
    have hr1 : JExact (y+x) 0 (0-1) := ((hb.add ha).exact hr).mono (by linarith)
    have ht1 : JExact (y-x) 0 (0-1) := ht''.mono (by linarith)
    apply Local.inactive (hr1.div_loss ht1) (by norm_num)
    norm_num [vd,wild,n,hlow.1]; linarith
  have near : JBound ((y+x)/(y-x) - 1) ((A.factorization p.val:ℝ)/2)
      ((A.factorization p.val:ℝ)/2 - 1) := by
    rw [show (y+x)/(y-x) - 1 = 2*x/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hX h.a_pos hx) ht''
  have far : JBound ((y+x)/(y-x) - -1) ((J.factorization p.val:ℝ)/2)
      ((J.factorization p.val:ℝ)/2 - 1) := by
    rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hY h.b_pos hy) ht''
  have hp3 : p.val = 3 → 5 ≤ A.factorization p.val + J.factorization p.val := by
    intro hp; rw [hp]; omega
  apply Local.mono _ hg
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    rw [Nat.factorization_eq_zero_of_not_dvd pj] at hp3 ⊢
    rw [hf false, add_zero]
    exact hmark true (p.property.factorization_pos_of_dvd h.a_pos.ne' pa)
      (by simpa using hp3) near
  have pa' := Nat.factorization_eq_zero_of_not_dvd pa
  rw [pa'] at hp3 ⊢
  rw [hf true, zero_add]
  by_cases pj : p.val ∣ J
  · exact hmark false (p.property.factorization_pos_of_dvd h.b_pos.ne' pj)
      (by simpa using hp3) far
  have pj' := Nat.factorization_eq_zero_of_not_dvd pj
  have p3 : p.val ≠ 3 := by rw [pj'] at hp3; omega
  have p2 : p.val ≠ 2 := by
    intro pe
    have ha2 : ¬ 2 ∣ A := pe ▸ pa
    have hj2 : ¬ 2 ∣ J := pe ▸ pj
    have hc2 : ¬ 2 ∣ C := pe ▸ pc
    rcases h.eqn with h | h | h <;> omega
  have hu := (unitRoot hX h.a_pos hx pa' p2).bound
  have hv := (unitRoot hY h.b_pos hy pj' p2).bound
  have hz : JExact ((y+x)/(y-x)) 0 (0-0) := by
    simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)
  rw [pj', hf false]
  exact Local.inactive hz le_rfl (by norm_num [vd,wild,n,p3])

end OAI.NumberTheory.Beal.Cyclic.Brocard
#print axioms OAI.NumberTheory.Beal.Cyclic.Brocard.unit_place
