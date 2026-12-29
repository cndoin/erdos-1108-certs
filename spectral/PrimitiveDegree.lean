module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section
namespace Erdos1108.Spectral
open Polynomial Finset

/-- In a product of repeated factors a prime dividing the leading
coefficient necessarily divides it at least twice. -/
theorem repeated_lead {ι : Type*} (S : Finset ι) (r : ι → ℤ[X])
    (m : ι → ℕ) (hm : ∀ i ∈ S, 2 ≤ m i) {p : ℕ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ (∏ i ∈ S, r i ^ m i).leadingCoeff) :
    (p : ℤ)^2 ∣ (∏ i ∈ S, r i ^ m i).leadingCoeff := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [leadingCoeff_prod, leadingCoeff_pow] at hd ⊢
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [Int.cast_prod,prod_eq_zero_iff] at hz
  obtain ⟨i,hi,hpi⟩ := hz
  rw [Int.cast_pow] at hpi
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (r i).leadingCoeff p).mp
    (by exact not_ne_iff.mp fun hn => pow_ne_zero _ hn hpi)
  have h2 : (p : ℤ)^2 ∣ (r i).leadingCoeff ^ m i := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (hm i hi)
    rw [hn, pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) _
  exact h2.trans (dvd_prod_of_mem (fun j => (r j).leadingCoeff ^ m j) hi)

/-- For an integer product f = h times repeated factors, a drop in degree
modulo p costs at least that much degree in h provided the reduced product
is nonzero and the leading coefficient is not divisible by p squared. -/
theorem simple_degree {ι : Type*} (S : Finset ι) (r : ι → ℤ[X])
    (m : ι → ℕ) (hm : ∀ i ∈ S, 2 ≤ m i) {p : ℕ} (hp : p.Prime)
    {f h : ℤ[X]} (he : f = h * ∏ i ∈ S, r i ^ m i)
    (hlead : ¬(p : ℤ)^2 ∣ f.leadingCoeff)
    (hprim : ∃ j, ¬(p : ℤ) ∣ f.coeff j)
    {D : ℕ} (hD : ∀ j : ℕ, D < j → (p : ℤ) ∣ f.coeff j) :
    f.natDegree ≤ h.natDegree + D := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let g := ∏ i ∈ S, r i ^ m i
  have hfg : f = h * g := he
  have hg : φ g.leadingCoeff ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd g.leadingCoeff p).mp hz
    apply hlead
    rw [hfg, leadingCoeff_mul]
    exact dvd_mul_of_dvd_right (repeated_lead S r m hm hp hd) _
  have hn : f.map φ ≠ 0 := by
    obtain ⟨j,hj⟩ := hprim
    intro hz
    apply hj
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change φ (f.coeff j) = 0
    rw [← coeff_map, hz, coeff_zero]
  have hu : (f.map φ).natDegree ≤ D := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hD j hj)
  rw [hfg, Polynomial.map_mul] at hn hu
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_map_of_leadingCoeff_ne_zero φ hg] at hu
  rw [hfg]
  exact natDegree_mul_le.trans (Nat.add_le_add_left (by omega) _)

/-- A powerful primitive vertex coefficient forces a prime product into
the two selected block quotients. Here A,B are factorial ratios from the
least index on the face, g is the normalized gcd, and T the vertex quotient. -/
theorem vertex_product {A B C E g T : ℕ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hA : ∀ p ∈ P, p ∣ A ∧ ¬p^2 ∣ A)
    (hB : ∀ p ∈ P, ¬p ∣ B) (he : A*C = g*T) (hg : g ∣ B*E)
    (ht : ∀ p ∈ P, p ∣ T → p^2 ∣ T) : (∏ p ∈ P, p) ∣ C*E := by
  apply prod_primes_dvd _ (fun p h => (hp p h).prime)
  intro p h
  by_contra hn
  have hc : ¬p ∣ C := fun hh => hn (dvd_mul_of_dvd_left hh E)
  have hx : ¬p ∣ E := fun hh => hn (dvd_mul_of_dvd_right hh C)
  have hng : ¬p ∣ g := fun hh =>
    ((hp p h).dvd_mul.mp (hh.trans hg)).elim (hB p h) hx
  have hd : p ∣ g*T := he ▸ dvd_mul_of_dvd_left (hA p h).1 C
  have hs := ht p h (((hp p h).dvd_mul.mp hd).resolve_left hng)
  have hv : p^2 ∣ A*C := he.symm ▸ dvd_mul_of_dvd_right hs g
  exact (hA p h).2 ((((hp p h).coprime_iff_not_dvd.mpr hc).pow_left 2).dvd_of_dvd_mul_right hv)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.repeated_lead
#print axioms Erdos1108.Spectral.simple_degree
#print axioms Erdos1108.Spectral.vertex_product
