module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1108.Spectral
open Finset

private theorem root_lift {p X Y : ℤ} {q e : ℕ}
    (hp : Prime p) (hq : ¬p ∣ (q : ℤ)) (hx : ¬p ∣ X)
    (hxy : p ∣ X-Y) (he : p^e ∣ X^q-Y^q) : p^e ∣ X-Y := by
  let S := ∑ i ∈ range q, X^i * Y^(q-1-i)
  have hs : p ∣ S - (q:ℤ)*X^(q-1) := by
    unfold S
    rw [← geom_sum₂_self, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right
      ((Int.modEq_of_dvd hxy).pow (q-1-i)).symm.dvd _
  have hn : ¬p ∣ S := by
    intro h
    have hd : p ∣ (q:ℤ)*X^(q-1) := by simpa using dvd_sub h hs
    exact hx (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_left hq))
  apply hp.pow_dvd_of_dvd_mul_left e hn
  simpa only [S, geom_sum₂_mul] using he

/-- Transfer a polynomial contact identity and a choice of root modulo p
to the smaller of the two available orders. -/
theorem tail_contact {p P B c z v w : ℤ} {q t r s : ℕ}
    (hp : Prime p) (hq : ¬p ∣ (q : ℤ)) (hu : ¬p ∣ P)
    (hz : p^r ∣ z) (hv : p^s ∣ v) (heq : w^q = c+z+v)
    (hbr : p ∣ P-w*B) (hpoly : z^t ∣ P^q-(c+z)*B^q) :
    p^min (t*r) s ∣ P-w*B := by
  apply root_lift hp hq hu hbr
  have h1 : p^(t*r) ∣ P^q-(c+z)*B^q := by
    rw [Nat.mul_comm, pow_mul]
    exact (pow_dvd_pow_of_dvd hz t).trans hpoly
  have h2 := dvd_sub ((pow_dvd_pow p (min_le_left (t*r) s)).trans h1)
    (dvd_mul_of_dvd_left ((pow_dvd_pow p (min_le_right (t*r) s)).trans hv) (B^q))
  rw [mul_pow, heq]
  convert h2 using 1
  ring

/-- A limiting index ratio always admits a degree giving a contradiction
when delta minus the reciprocal root degree is at least one half. -/
theorem tail_degree {R δ ρ : ℝ} (hR : 0 < R) (hr : 0 ≤ ρ)
    (hlt : ρ < 1/2) (hd : 1/2 ≤ δ-ρ) :
    ∃ i : ℕ, (i:ℝ) + R*ρ < δ * min (2*(i:ℝ)+1) R := by
  let i := ⌈R/2⌉₊ - 1
  have hc : 0 < ⌈R/2⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hi : (i:ℝ)+1 = ⌈R/2⌉₊ := by
    exact_mod_cast Nat.sub_add_cancel hc
  have hl : (i:ℝ) < R/2 := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R/2)]
  have hu : R/2 ≤ (i:ℝ)+1 := hi.symm ▸ Nat.le_ceil _
  refine ⟨i, ?_⟩
  rcases le_total (2*(i:ℝ)+1) R with h | h
  · rw [min_eq_left h]
    have h1 := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2*(i:ℝ)+1)
    have h2 := mul_le_mul_of_nonneg_right (show R ≤ 2*(i:ℝ)+2 by linarith) hr
    linarith
  · rw [min_eq_right h]
    linarith [mul_le_mul_of_nonneg_right hd hR.le]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.tail_contact
#print axioms Erdos1108.Spectral.tail_degree
