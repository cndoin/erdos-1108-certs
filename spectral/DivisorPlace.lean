/-
Adapted from the cyclic DegreeSixBound module of OpenAI Math and the
Brocard-Ramanujan Lean project (copyright 2026 Florent Tariolle).
Apache-2.0, see LICENSE and NOTICE in this directory.
Allow all positive orders of the third term and allow a variable spectral parameter.
-/
module
public import PowerHeight
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import all LowJets
import all HeightBridge
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith

noncomputable section
set_option maxHeartbeats 1200000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y r t : PadicAlgCl p.val} {X Y : ℤ} {A J C : ℕ}
variable {g α β q : ℝ}

/-- At places dividing the third summand, a nonzero content can be
credited back to the local estimate. -/
@[expose] public def Allowed (q : ℝ) (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p q (r/t) (g - hex.padMin r t) ∧ hex.padMin r t ≤ 2 / 3 * (if p.val = 2 then 1 else 0)

private lemma regular_divisor (hr : JExact r α (α-1)) (ht : JExact t β (β-1))
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hm : min α β ≤ w p)
    (hg0 : g ≤ -hex.vd p.val)
    (hg : g ≤ (α+β)/3 - 1 - hex.vd p.val) : Allowed q p r t g := by
  rw [Allowed,padMin,hr.val.padVal,ht.val.padVal,show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive (hr.div_loss ht) (by norm_num) ?_, by change _ ≤ 2/3 * w p; gcongr⟩
  rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
  have : (α+β - |α-β|) / 2 ≤ min α β := by
    apply le_min <;> linarith [le_abs_self (α-β),neg_le_abs (α-β)]
  apply le_min <;> linarith [le_min ha hb]

private lemma two_divisor (hp : p.val = 2)
    (hr : JBound r 0 (-1-w p)) (ht : JBound t 0 (-1-w p))
    (h : VExact p.val (r*t) 1) (hg : g ≤ -4) : Allowed q p r t g := by
  obtain ⟨rn,tn⟩ := mul_ne_zero_iff.mp h.ne
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) rn
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) tn
  have he := (ha.mul hb).unique h
  have h1 := ha.bound_iff.mp hr.val
  have h2 := hb.bound_iff.mp ht.val
  have hw : w p = 1 := ite_eq_left hp
  have h3 : JExact r a (a-3) := (hr.exact ha).mono (by linarith)
  have h4 : JExact t b (b-3) := (ht.exact hb).mono (by linarith)
  rw [Allowed,padMin,ha.padVal,hb.padVal,ite_eq_left hp,show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive (h3.div_loss h4) (by norm_num) ?_, ?_⟩
  · rw [show hex.vd p.val = 0 by norm_num [vd,wild,n,hp],
        show hex.wild p.val = 0 by norm_num [wild,n,hp],
        show (hex.n : ℝ) = 3 by norm_num [n]]
    apply le_min <;> linarith [le_min h1 h2,abs_nonneg (a-b)]
  · linarith [min_le_left a b]

/-- At orders three and higher only the exceptional primes cost anything. -/
public theorem divisor_place_truncated (h : PrimitiveSum A J C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y)
    (pc : p.val ∣ C)
    (hg0 : g ≤ -(if p.val = 2 then 4 else 0) - (if p.val = 3 then 5 else 0))
    (hg : g ≤ (C.factorization p.val:ℝ)/3 - 1 -
      (if p.val = 2 then 4 else 0) - (if p.val = 3 then 5 else 0)) :
    Allowed q p (y+x) (y-x) g := by
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  have hz : A.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro pa
    exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa pc)
  have h1 : (1:ℝ) ≤ C.factorization p.val := by
    exact_mod_cast p.property.factorization_pos_of_dvd h.c_pos.ne' pc
  have hw := w_bounds p
  by_cases htwo : p.val = 2 ∧ C.factorization p.val = 1
  · have hA := coarseRoot (p:=p) hX h.a_pos hx
    have hJ := coarseRoot (p:=p) hY h.b_pos hy
    apply two_divisor htwo.1 (hJ.add hA) (hJ.sub hA)
    · rw [← sq_sub_sq]
      simpa [htwo.2] using hc.val
    · simpa [htwo.1] using hg0
  have h2 : 2*w p ≤ (C.factorization p.val:ℝ) := by
    by_cases hp : p.val = 2
    · rw [show w p = 1 from ite_eq_left hp, mul_one]
      exact_mod_cast (show 2 ≤ C.factorization p.val from
        by have := p.property.factorization_pos_of_dvd h.c_pos.ne' pc; omega)
    · rw [show w p = 0 from ite_eq_right hp]; linarith
  have hu : JExact x 0 (0-1) := by
    have hv := int_exact p hX h.a_pos
    rw [hz,Nat.cast_zero] at hv
    have hs : JExact (x^2) 0 (0-0) := by
      rw [hx,sub_zero]
      exact (JBound.intCast X).exact hv.val
    have ht := hs.of_pow (two p)
    simp only [Nat.cast_ofNat, zero_div, sub_zero] at ht
    exact ht.mono (by linarith)
  have hg0' : g ≤ -hex.vd p.val := by
    by_cases hp : p.val = 2 <;> by_cases hp' : p.val = 3 <;>
      norm_num [vd,wild,n,hp,hp'] at hg0 ⊢ <;> linarith
  have hg' : g ≤ (C.factorization p.val:ℝ)/3 - 1 - hex.vd p.val := by
    by_cases hp : p.val = 2 <;> by_cases hp' : p.val = 3 <;>
      norm_num [vd,wild,n,hp,hp'] at hg ⊢ <;> linarith
  rcases hc.peel_sq hu (show VExact p.val 2 (w p) from VExact.two)
      (by linarith) (by linarith) with ⟨ht,hr⟩ | ⟨hr,ht⟩ <;>
    apply regular_divisor hr ht (by linarith) (by linarith) _ (by linarith) (by linarith)
  · exact min_le_left ..
  · exact min_le_right ..

public theorem divisor_place (h : PrimitiveSum A J C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y)
    (pc : p.val ∣ C) (hg : g ≤ -(2/3)*(C.factorization p.val:ℝ) -
      (if p.val = 2 then 4 else 0) - (if p.val = 3 then 5 else 0)) :
    Allowed q p (y+x) (y-x) g := by
  have he : (1:ℝ) ≤ C.factorization p.val := by
    exact_mod_cast p.property.factorization_pos_of_dvd h.c_pos.ne' pc
  apply divisor_place_truncated h hX hY hd hx hy pc <;> linarith only [he,hg]

end OAI.NumberTheory.Beal.Cyclic.Brocard
#print axioms OAI.NumberTheory.Beal.Cyclic.Brocard.divisor_place
