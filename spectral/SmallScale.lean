module
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section
namespace Erdos1108.Spectral
open Finset

/-- Select the next deficit away from all signed sums already formed. -/
theorem avoid_signed_sums (D S : Finset ℤ) (t : ℕ)
    (h : S.card * (2*t+1) < D.card) :
    ∃ d ∈ D, ∀ s ∈ S, (t : ℤ) < |d - s| := by
  let B := fun s : ℤ => Icc (s - (t : ℤ)) (s + t)
  have hc : (S.biUnion B).card ≤ S.card * (2*t+1) := by
    calc
      _ ≤ ∑ s ∈ S, (B s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ S, (2*t+1) := by
        apply sum_le_sum
        intro s _
        unfold B
        rw [Int.card_Icc]
        omega
      _ = _ := by simp
  by_contra! hf
  apply h.not_ge
  refine le_trans (card_le_card ?_) hc
  intro d hd
  obtain ⟨s,hs,hds⟩ := hf d hd
  rw [abs_le] at hds
  exact mem_biUnion.mpr ⟨s,hs,mem_Icc.mpr (by omega)⟩

/-- Two possible cancellations with the same slope and intercept lie
in an interval of controlled diameter. -/
theorem affine_diameter {A B x y T r : ℝ} (ht : T ≤ |A|)
    (hx : |A*x+B| ≤ r) (hy : |A*y+B| ≤ r) :
    T * |x-y| ≤ 2*r := by
  calc
    _ ≤ |A| * |x-y| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ = |(A*x+B)-(A*y+B)| := by rw [← abs_mul, mul_sub, add_sub_add_right_eq_sub]
    _ ≤ |A*x+B| + |A*y+B| := abs_sub _ _
    _ ≤ 2*r := by linarith

/-- Finite two-sided estimate for the falling product. The normalized
ratio P has P 0 = 1 and the one-step recurrence from the factorials. -/
theorem falling_correction (n j : ℕ) (P : ℕ → ℝ) (hz : P 0 = 1)
    (hr : ∀ i : ℕ, i+j < n →
      ((n : ℝ)-i)*P (i+1) = ((n : ℝ)-i-j)*P i)
    (h : ℕ) (hh : h+j ≤ n) :
    0 ≤ (n : ℝ)*P h - (n-h*(j : ℝ)) ∧
    2*((n : ℝ)-1)*(n*P h - (n-h*(j : ℝ))) ≤
      (h : ℝ)*(h-1)*j*(j-1) := by
  induction h with
  | zero => simp [hz]
  | succ h ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hp : 0 < (n : ℝ)-h := sub_pos.mpr (by exact_mod_cast (show h < n by omega))
    have hq : 0 ≤ (n : ℝ)-h-j := sub_nonneg.mpr (by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show j+h ≤ n by omega))
    have h1 (a : ℕ) : 0 ≤ (a : ℝ)*(a-1) := by
      cases a with
      | zero => simp
      | succ a => simp; positivity
    have h2 : 0 ≤ (j : ℝ)*(j-1)*(j-2) := by
      by_cases hj : j < 2
      · have hsmall : j = 0 ∨ j = 1 := by omega
        rcases hsmall with rfl | rfl <;> norm_num
      exact mul_nonneg (h1 j) (sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ j by omega)))
    have e : ((n : ℝ)-h)*(n*P (h+1) - (n-((h+1 : ℕ) : ℝ)*j)) =
        (n-h-j)*(n*P h - (n-h*(j : ℝ))) + h*(j*(j-1 : ℝ)) := by
      push_cast
      linear_combination (n : ℝ) * hr h (by omega)
    constructor
    · apply nonneg_of_mul_nonneg_right _ hp
      rw [e]
      exact add_nonneg (mul_nonneg hq hl) (mul_nonneg (Nat.cast_nonneg h) (h1 j))
    · apply le_of_mul_le_mul_left _ hp
      rw [← mul_assoc, mul_comm ((n : ℝ)-h), mul_assoc, e]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hu hq, mul_nonneg (h1 h) h2]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.avoid_signed_sums
#print axioms Erdos1108.Spectral.affine_diameter
#print axioms Erdos1108.Spectral.falling_correction
