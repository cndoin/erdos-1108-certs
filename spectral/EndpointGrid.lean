module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Finset

private theorem large_order {d : ℕ} (hd : 0 < d) (q : ℕ → ℤ)
    (hq : ∀ h < d, 0 < q h) (F : ℕ → ℤ) (A M : ℤ)
    (ha : 0 ≤ A) (hl : d*M*q 0 ≤ A)
    (he : ∀ h < d, A - q h * F h < M*q h) :
    0 < ∑ h ∈ range d, F h := by
  have hfirst : (d:ℤ)*M < F 0 + M := by
    apply lt_of_mul_lt_mul_right _ (hq 0 hd).le
    linarith only [hl,he 0 hd]
  have each : ∀ h ∈ range d, 0 ≤ F h + M := by
    intro h hh
    have hh' := mem_range.mp hh
    apply le_of_mul_le_mul_right _ (hq h hh')
    linarith only [ha,he h hh']
  have hsum := single_le_sum each (show 0 ∈ range d from mem_range.mpr hd)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  linarith only [hfirst,hsum]

/-- F h is the integral slope determinant on the (h+1)-st floor row.
A is the determinant on the indices themselves, q h the prime power.
For a close relation all rows acquire the same nonzero correction C.
A large index determinant instead forces the sign of the sum. -/
theorem endpoint_gap {d : ℕ} (hd : 0 < d) (q : ℕ → ℤ)
    (hq : ∀ h < d, 0 < q h) (F : ℕ → ℤ) (A M C : ℤ)
    (hc : C ≠ 0)
    (he : ∀ h < d, |A - q h * F h| < M*q h)
    (halt : d*M*q 0 ≤ |A| ∨ ∀ h < d, |A| + |A - q h * (F h - C)| < q h) :
    ∑ h ∈ range d, F h ≠ 0 := by
  rcases halt with hl|hs
  · rcases le_total 0 A with ha|ha
    · rw [abs_of_nonneg ha] at hl
      exact (large_order hd q hq F A M ha hl
        (fun h hh => (abs_lt.mp (he h hh)).2)).ne'
    · rw [abs_of_nonpos ha] at hl
      have hn := large_order hd q hq (fun h => -F h) (-A) M (neg_nonneg.mpr ha) hl
        (fun h hh => by linarith only [(abs_lt.mp (he h hh)).1])
      rw [sum_neg_distrib] at hn
      exact (neg_pos.mp hn).ne
  · have hconst : ∑ h ∈ range d, F h = ∑ _h ∈ range d, C := by
      apply sum_congr rfl
      intro h hh
      have hh' := mem_range.mp hh
      have h1 : |q h * (F h - C)| < q h := by
        have ht := abs_sub A (A - q h * (F h - C))
        rw [sub_sub_cancel] at ht
        exact lt_of_le_of_lt ht (hs h hh')
      rw [abs_mul, abs_of_pos (hq h hh')] at h1
      have h2 : |F h - C| < 1 := by
        apply lt_of_mul_lt_mul_left _ (hq h hh').le
        rwa [mul_one]
      obtain ⟨hl, hr⟩ := abs_lt.mp h2
      omega
    rw [hconst,sum_const,card_range,nsmul_eq_mul]
    exact mul_ne_zero (by positivity) hc

/-- Difference of cross products for the two endpoint slopes. -/
theorem endpoint_slopes (d : ℕ) (u v : ℤ) (i j b : ℕ → ℤ)
    (h : ∑ r ∈ range d, (v*(i r-b r)-u*(j r-b r)) ≠ 0) :
    v*((∑ r ∈ range d, i r)-(∑ r ∈ range d, b r)) ≠
      u*((∑ r ∈ range d, j r)-(∑ r ∈ range d, b r)) := by
  simp only [sum_sub_distrib,← mul_sum] at h
  exact sub_ne_zero.mp h

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.endpoint_gap
#print axioms Erdos1108.Spectral.endpoint_slopes
