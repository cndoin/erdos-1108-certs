module
public import TailContact
import all TailContact
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- From the three triangle estimates, check that the polynomial space
has excess dimension in both cases. The inputs are 2R times lattice counts. -/
theorem bivariate_budget {a b h : ℝ} (ha : a ≤ 3026^2) (hb : b ≤ 6026^2) :
    (4325^2 ≤ h → b-a < 3*(h-a) ∧ (4350:ℝ) < 3000*(1+1/2)) ∧
    (4975^2 ≤ h → b-a < 2*(h-a) ∧ (5000:ℝ) < 3000*(1+3/4)) := by
  constructor <;> intro hh <;> constructor <;> linarith only [ha,hb,hh]

/-- Each monomial in the indicated support has p-adic order at least e.
This also applies to a leading weight face with ties. -/
theorem bivariate_order {p x z : ℤ} {r s e : ℕ} {R m t : ℝ}
    (hx : p^r ∣ x) (hz : p^s ∣ z) (hm : 0 ≤ m) (hr : m ≤ r) (hs : R*m ≤ s)
    (he : (e:ℝ) ≤ t*m) (I : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ)
    (hw : ∀ v ∈ I, t ≤ v.1 + R*v.2) :
    p^e ∣ ∑ v ∈ I, f v * (x^v.1 * z^v.2) := by
  apply dvd_sum
  intro v hv
  have h : e ≤ r*v.1 + s*v.2 := by
    have h' : (e:ℝ) ≤ (r:ℝ)*v.1 + (s:ℝ)*v.2 := by
      linarith only [he,mul_le_mul_of_nonneg_right (hw v hv) hm,
        mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) v.1),
        mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) v.2)]
    exact_mod_cast h'
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow p h).trans
  rw [pow_add,pow_mul,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hz _)

/-- S/B is the truncated series at x,z. Transfer a cleared polynomial
congruence at S/B to the actual root y without losing precision. -/
theorem bivariate_lift {p S B c x z y : ℤ} {q e : ℕ}
    (hp : Prime p) (hq : ¬p ∣ (q : ℤ)) (hu : ¬p ∣ S) (hb : ¬p ∣ B)
    (heq : y^q = c+x+z) (hbr : p ∣ S-y*B)
    (hseries : p^e ∣ S^q-(c+x+z)*B^q)
    (I : Finset ℕ) (f : ℕ → ℤ) (hi : ∀ i ∈ I, i ≤ q)
    (hpoly : p^e ∣ ∑ i ∈ I, f i * S^i * B^(q-i)) :
    p^e ∣ ∑ i ∈ I, f i * y^i := by
  have hl : p^e ∣ S - y*B := root_lift hp hq hu hbr (by rw [mul_pow,heq]; exact hseries)
  have hd : p^e ∣ (∑ i ∈ I, f i * S^i * B^(q-i)) - (∑ i ∈ I, f i * y^i)*B^q := by
    rw [sum_mul,← sum_sub_distrib]
    apply dvd_sum
    intro i hii
    have hh : p^e ∣ S^i - (y*B)^i := ((Int.modEq_of_dvd hl).pow i).dvd
    convert dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh (f i)) (B^(q-i)) using 1
    rw [mul_pow,mul_sub,sub_mul]
    rw [show f i * (y^i*B^i) * B^(q-i) = f i*y^i * B^q by
      rw [← mul_assoc, mul_assoc (f i*y^i),← pow_add,Nat.add_sub_of_le (hi i hii)]]
  have hh := dvd_sub hpoly hd
  rw [sub_sub_cancel] at hh
  exact hp.pow_dvd_of_dvd_mul_right e (fun h => hb (hp.dvd_of_dvd_pow h)) hh

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.bivariate_budget
#print axioms Erdos1108.Spectral.bivariate_order
#print axioms Erdos1108.Spectral.bivariate_lift
