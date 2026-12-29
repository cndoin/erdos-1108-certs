module
public import PowerRange
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- A fixed common denominator clears the expansion. The selected
support is integral and the remainder is smaller than the common divisor. -/
theorem integral_top {κ : Type} {X Y Z c d W D G : ℤ} {L : ℕ}
    (I : Finset κ) (f : κ → ℤ) (hW : W^2 = (Z+X+c)*(Z+Y+d))
    (hz : G ∣ Z^L) (hf : ∀ i ∈ I, G ∣ f i)
    (hs : (D*W*Z^L - ∑ i ∈ I, f i).natAbs < G.natAbs) :
    D^2*Z^(2*L)*(Z+X+c)*(Z+Y+d) = (∑ i ∈ I, f i)^2 := by
  have hd := dvd_sub (dvd_mul_of_dvd_right hz (D*W)) (dvd_sum hf)
  have he : D*W*Z^L = ∑ i ∈ I, f i := by
    apply sub_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hs
  rw [← he, mul_pow, mul_pow, hW]
  ring

/-- For a repeated root of c+X*t^m+Z*t^n, the elimination identity would imply
that every prime of Z divides m*c*(n-m)*X. -/
theorem trinomial_obstruction {p X Z c : ℕ} {m n : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hz : p ∣ Z) (hx : ¬p ∣ X)
    (hc : ¬p ∣ c) (he : ¬p ∣ m) (hd : ¬p ∣ (n-m)) :
    (n*c)^n * ((n-m)*Z)^m ≠ (m*c)^m * ((n-m)*X)^n := by
  intro h
  have h1 : p ∣ ((n-m)*Z)^m := dvd_pow (dvd_mul_of_dvd_right hz _) hm.ne'
  have h2 := dvd_mul_of_dvd_right h1 ((n*c)^n)
  rw [h] at h2
  rcases hp.dvd_mul.mp h2 with h3 | h3
  · exact hc ((hp.dvd_mul.mp (hp.dvd_of_dvd_pow h3)).resolve_left he)
  · exact hx ((hp.dvd_mul.mp (hp.dvd_of_dvd_pow h3)).resolve_left hd)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.integral_top
#print axioms Erdos1108.Spectral.trinomial_obstruction
