module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace Erdos1108.Spectral

/-- A shift by one digit in a multiplicative orbit returns only after a
multiple of the radix, provided that the radix already divides the place. -/
theorem branch_return {b M A R t : ℕ} (hm : 0 < M) (hb : b ∣ M)
    (hc : b.Coprime A) (hs : A * R ≡ A + M [MOD M*b])
    (hr : A * R^t ≡ A [MOD M*b]) : b ∣ t := by
  have hu : R ≡ 1 [MOD b] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [mul_one]
    exact (hs.of_mul_left M).trans (Nat.add_modEq_left_iff.mpr hb)
  have hstep (i : ℕ) : A * R^i ≡ A + M*i [MOD M*b] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      apply (ih.mul_right R).trans
      rw [add_mul, mul_assoc M i, Nat.mul_succ M, add_comm (M*i), ← add_assoc]
      have hmul := (hu.mul_left i).mul_left' M
      rw [mul_one] at hmul
      exact hs.add hmul
  have ht := Nat.add_modEq_left_iff.mp ((hstep t).symm.trans hr)
  exact Nat.dvd_of_mul_dvd_mul_left hm ht

/-- If the powers have stabilized at a prime of the radix, the two
adjacent digits cannot both occur. -/
theorem branch_stable {b M A B p : ℕ} (hm : M ≠ 0) (hp : Nat.Prime p)
    (hb : p ∣ b) (hs : B ≡ A + M [MOD M*b])
    (ha : p^(M.factorization p + 1) ∣ A)
    (hc : p^(M.factorization p + 1) ∣ B) : False := by
  have hd : p^(M.factorization p + 1) ∣ M*b := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd M p) hb
  have hx := (hs.dvd_iff hd).mp hc
  have hy := (Nat.dvd_add_right ha).mp hx
  exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hm).mp hy)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.branch_return
#print axioms Erdos1108.Spectral.branch_stable
