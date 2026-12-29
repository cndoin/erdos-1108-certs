module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Erdos1108.Spectral
open Finset

private def survives (M : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, f, a => a % (Nat.gcd M f) == 0
  | d+1, j, f, a =>
    (a % (Nat.gcd M f) == 0) &&
      (survives M d (j+1) (f*(j+1)) a ||
       survives M d (j+1) (f*(j+1)) (a+f))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem no_survivor : survives (2^255) 253 3 6 2 = false := by
  decide +kernel

private theorem survives_of_dvd (M d j a : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, j ≤ i)
    (hd : M ∣ a + ∑ i ∈ S, i.factorial) :
    survives M d j j.factorial a = true := by
  have check (j a : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, j ≤ i)
      (hd : M ∣ a + ∑ i ∈ S, i.factorial) : a % Nat.gcd M j.factorial = 0 := by
    have hh : Nat.gcd M j.factorial ∣ ∑ i ∈ S, i.factorial :=
      dvd_sum (fun i hi => (Nat.gcd_dvd_right _ _).trans
        (Nat.factorial_dvd_factorial (hs i hi)))
    have hx := (Nat.dvd_add_left hh).mp ((Nat.gcd_dvd_left M j.factorial).trans hd)
    exact Nat.mod_eq_zero_of_dvd hx
  induction d generalizing j a S with
  | zero => simp [survives, check j a S hs hd]
  | succ d ih =>
    rw [survives]
    simp only [check j a S hs hd, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    rw [Nat.mul_comm j.factorial, ← Nat.factorial_succ]
    by_cases hj : j ∈ S
    · right
      refine ih (j+1) (a+j.factorial) (S.erase j) ?_ ?_
      · intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        exact Nat.lt_of_le_of_ne (hs i hi) (Ne.symm hne)
      · rw [Nat.add_assoc, add_sum_erase S Nat.factorial hj]
        exact hd
    · left
      apply ih (j+1) a S _ hd
      intro i hi
      exact Nat.lt_of_le_of_ne (hs i hi) (fun e => hj (e.symm ▸ hi))

/-- The obstruction at minimum two holds for an arbitrary finite suffix. -/
theorem minimum_two_order (S : Finset ℕ) (h2 : 2 ∈ S) (hs : ∀ i ∈ S, 2 ≤ i) :
    ¬ 2^255 ∣ ∑ i ∈ S, i.factorial := by
  intro hd
  have hh : ∀ i ∈ S.erase 2, 3 ≤ i := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have := hs i hi
    omega
  rw [← add_sum_erase S Nat.factorial h2] at hd
  have hr := survives_of_dvd (2^255) 253 3 2 (S.erase 2) hh hd
  exact Bool.false_ne_true (no_survivor.symm.trans hr)

/-- Exponents at minimum two are at most 253, with no bound on the base. -/
theorem minimum_two_power (S : Finset ℕ) (h2 : 2 ∈ S) (hs : ∀ i ∈ S, 2 ≤ i)
    {y k : ℕ} (he : ∑ i ∈ S, i.factorial = y^k) : k ≤ 253 := by
  have hd : 2 ∣ y^k := he ▸ (dvd_sum fun i hi =>
    Nat.dvd_factorial (by decide) (hs i hi))
  have hy := Nat.prime_two.dvd_of_dvd_pow hd
  have hk : k < 255 := by
    by_contra! hh
    apply minimum_two_order S h2 hs
    rw [he]
    exact (pow_dvd_pow_of_dvd hy 255).trans (pow_dvd_pow y hh)
  by_contra! hlo
  have hke : k = 254 := by omega
  have h3 : 3 ∣ ∑ i ∈ S.erase 2, i.factorial := by
    apply dvd_sum
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have := hs i hi
    exact Nat.dvd_factorial (by decide) (by omega)
  rw [← add_sum_erase S Nat.factorial h2, hke,
      show 254 = 127*2 by decide, pow_mul] at he
  have ha := congrArg (· % 3) he
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h3, Nat.add_zero, Nat.mod_mod, Nat.pow_mod] at ha
  have hb : 2 % 3 = (y^127 % 3)^2 % 3 := ha
  have hu : y^127 % 3 = 0 ∨ y^127 % 3 = 1 ∨ y^127 % 3 = 2 := by omega
  rcases hu with h|h|h <;> rw [h] at hb <;> contradiction

/-- The order bound is attained. This witness is not asserted to be a power. -/
theorem minimum_two_sharp :
    ∃ S : Finset ℕ, 2 ∈ S ∧ (∀ i ∈ S, 2 ≤ i) ∧
      (∑ i ∈ S, i.factorial) % 2^255 = 2^254 := by
  let w : List ℕ := [2, 3, 5, 6, 7, 11, 12, 15, 16, 19, 21, 22, 24, 25, 27, 31,
    33, 34, 36, 39, 41, 42, 44, 46, 48, 52, 55, 56, 57, 60, 62, 63,
    65, 67, 68, 69, 70, 71, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86,
    88, 89, 91, 93, 94, 95, 96, 99, 104, 107, 110, 111, 117, 118, 121, 123,
    126, 129, 130, 134, 136, 139, 141, 143, 144, 145, 147, 148, 149, 157, 158, 161,
    164, 166, 167, 168, 169, 170, 173, 178, 183, 184, 187, 189, 191, 198, 200, 202,
    206, 207, 208, 211, 215, 217, 219, 221, 222, 223, 224, 225, 226, 227, 235, 237,
    240, 241, 244, 245, 249, 250, 254]
  have hw : w.Nodup := by unfold w; decide +kernel
  have hv : (w.map Nat.factorial).sum % 2^255 = 2^254 := by
    unfold w
    decide +kernel
  refine ⟨w.toFinset, List.mem_toFinset.mpr ?_, ?_, ?_⟩
  · exact List.mem_cons_self
  · have hs : ∀ i ∈ w, 2 ≤ i := by unfold w; decide +kernel
    exact fun i hi => hs i (List.mem_toFinset.mp hi)
  · rw [List.sum_toFinset _ hw]
    exact hv

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.minimum_two_order
#print axioms Erdos1108.Spectral.minimum_two_power
#print axioms Erdos1108.Spectral.minimum_two_sharp
