/-
Adapted from KernelSound.lean by Florent Tariolle, copyright 2026.
Apache-2.0, see LICENSE and NOTICE in this directory.
Generalized the proof to arbitrary shifts, reusing the verified table and negOne.
-/
module
public import KernelSound
public import ShiftKernel

@[expose] public section
namespace Erdos1108.Window
open BrocardKernel
variable {c : ℕ}

theorem no_shift_square {i w m : ℕ} (h : checkDigit c (i.factorial % bigM) w = true)
    (he : i.factorial + c = m^2) : False := by
  let p := primeFor w
  let a := (w >>> 5) % 1048576
  obtain ⟨hp,hp3,hpm,hp2⟩ := facts w
  let _ : Fact p.Prime := ⟨hp⟩
  change (((i.factorial % bigM + c + a*a) % p == 0) && (0 < a && a < p)) = true at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have ha : (a : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => not_le_of_gt h.2.2 (Nat.le_of_dvd h.2.1 hd)
  have hc : ((i.factorial % bigM : ℕ) : ZMod p) = (i.factorial : ZMod p) := by
    rw [← ZMod.natCast_mod (i.factorial % bigM) p, Nat.mod_mod_of_dvd _ hpm, ZMod.natCast_mod]
  have hz : (m : ZMod p)^2 + (a : ZMod p)^2 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h.1)
    rw [Nat.cast_add,Nat.cast_add,hc,← Nat.cast_add,he,Nat.cast_pow,Nat.cast_mul,← sq] at hh
    exact hh
  apply negOne hp hp3 hp2 (x := (m : ZMod p) / (a : ZMod p))
  rw [div_pow,div_eq_iff (pow_ne_zero 2 ha),neg_one_mul]
  exact eq_neg_of_add_eq_zero_left hz

def Covered (c start stop x y : ℕ) : Prop :=
  x = start.factorial % bigM →
    y = stop.factorial % bigM ∧
      ∀ {i m : ℕ}, start ≤ i → i < stop → i.factorial + c ≠ m^2

theorem window_sound {k n x w y : ℕ} (h : window c k n x w y = true) :
    Covered c n (n+k) x y := by
  induction k generalizing n x w with
  | zero =>
    simp only [window,beq_iff_eq] at h
    intro hx
    refine ⟨h.symm.trans hx,?_⟩
    intro i m hi hj
    omega
  | succ k ih =>
    rw [window,Bool.and_eq_true] at h
    intro hx
    have hnext : x * (n+1) % bigM = (n+1).factorial % bigM := by
      rw [hx,Nat.mod_mul_mod,Nat.factorial_succ,Nat.mul_comm]
    obtain ⟨hy,hz⟩ := ih h.2 hnext
    rw [show n+(k+1)=n+1+k by omega]
    refine ⟨hy,?_⟩
    intro i m hi hj he
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact no_shift_square (hx ▸ h.1) he
    · exact hz hi hj he

theorem Segments.sound {start stop x y : ℕ} (h : Segments c start stop x y) :
    Covered c start stop x y := by
  induction h with
  | chunk n k x y w ok => exact window_sound ok
  | @join n j k x y z _ _ h1 h2 =>
    intro hx
    obtain ⟨hy,h₁⟩ := h1 hx
    obtain ⟨hz,h₂⟩ := h2 hy
    refine ⟨hz,?_⟩
    intro i m hi hk
    rcases Nat.lt_or_ge i j with hj | hj
    · exact h₁ hi hj
    · exact h₂ hj hk

end Erdos1108.Window
#print axioms Erdos1108.Window.Segments.sound
