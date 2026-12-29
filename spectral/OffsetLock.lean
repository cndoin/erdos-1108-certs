module
public import Cofactor
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- The prime order at the minimum survives multiplication by the
normalized sum when the offset evaluation is a unit. -/
theorem locked_valuation (s : Finset ℕ) (c : ℕ → ℤ) {m h p D : ℕ}
    (hp : p ∣ m + h) (hm : ¬ (p : ℤ) ∣ scaledDigits s c (-(h : ℤ)))
    (he : (D : ℤ) = scaledDigits s c m) :
    (m.factorial * D).factorization p = m.factorial.factorization p := by
  have hsub : scaledDigits s c m ≡ scaledDigits s c (-(h : ℤ)) [ZMOD (p : ℤ)] := by
    unfold scaledDigits
    apply Int.ModEq.add_left
    apply Int.ModEq.sum
    intro i hi
    apply Int.ModEq.mul_left
    apply Int.ModEq.prod
    intro j hj
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    have hu : (m + (j : ℤ) + 1) - (-(h : ℤ) + j + 1) = ((m+h : ℕ) : ℤ) := by omega
    rw [hu]
    exact Int.ofNat_dvd.mpr hp
  rw [← he] at hsub
  have hn : ¬ p ∣ D := fun hd => hm (hsub.dvd_iff.mp (Int.ofNat_dvd.mpr hd))
  have hd : D ≠ 0 := fun hz => hn (by rw [hz]; exact dvd_zero _)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero m) hd, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, add_zero]

/-- A prime divisor at a shifted index which misses the evaluated falling
factorial sum locks the order at the minimum, even with an arbitrary tail. -/
theorem offset_lock (s : Finset ℕ) (c : ℕ → ℤ) {m h p D q y : ℕ}
    (hp : p ∣ m + h) (hm : ¬ (p : ℤ) ∣ scaledDigits s c (-(h : ℤ)))
    (he : (D : ℤ) = scaledDigits s c m)
    (hy : m.factorial * D = y ^ q) :
    q ∣ m.factorial.factorization p := by
  have hq := (locked_valuation s c hp hm he).symm
  rw [hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hq
  exact ⟨_, hq⟩

/-- The two primes can be locked by different offsets. -/
theorem offset_exponent {p r m q : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h1 : q ∣ m.factorial.factorization p)
    (h2 : q ∣ m.factorial.factorization r)
    (hs : (Nat.digits p m).sum < (Nat.digits r m).sum) :
    q ≤ (Nat.digits r m).sum - (Nat.digits p m).sum := by
  have ht := Nat.digit_sum_le r m
  have h : q ∣ (m - (Nat.digits p m).sum) - (m - (Nat.digits r m).sum) := by
    rw [← Nat.sub_one_mul_factorization_factorial hp,
      ← Nat.sub_one_mul_factorization_factorial hr]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  rw [show (m - (Nat.digits p m).sum) - (m - (Nat.digits r m).sum) =
    (Nat.digits r m).sum - (Nat.digits p m).sum by omega] at h
  exact Nat.le_of_dvd (by omega) h

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.offset_lock
#print axioms Erdos1108.Spectral.offset_exponent
#print axioms Erdos1108.Spectral.locked_valuation
