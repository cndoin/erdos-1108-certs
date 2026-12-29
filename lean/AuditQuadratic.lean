import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite second moment used in docs/QUADRATIC_WEIGHT.md. -/
namespace Erdos1108

open Finset

/-- Orthogonal summands have second moment equal to the sum of diagonal
moments. The expectation is written as an explicit finite weighted sum. -/
theorem orthogonal_sieve_moment {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (I : Finset ι) (w : α → ℝ) (Z : ι → α → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ s, w a * (Z i a * Z j a)) =
      if j = i then g i else 0) :
    (∑ a ∈ s, w a * (∑ i ∈ I, Z i a)^2) = ∑ i ∈ I, g i := by
  calc
    _ = ∑ a ∈ s, ∑ i ∈ I, ∑ j ∈ I, w a * (Z i a * Z j a) := by
      apply sum_congr rfl
      intro a _
      rw [sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      calc
        _ = ∑ j ∈ I, if j = i then g i else 0 :=
          sum_congr rfl fun j hj => h i hi j hj
        _ = _ := by simp [hi]

/-- Under any law, the event where the raw weight equals G has
mass at most the second moment divided by G squared. -/
theorem sieve_zero_hit_bound {α : Type*} (s : Finset α)
    (w U : α → ℝ) (P : α → Prop) [DecidablePred P] (G : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (h : ∀ a ∈ s, P a → U a = G) :
    (∑ a ∈ s with P a, w a) * G^2 ≤ ∑ a ∈ s, w a * (U a)^2 := by
  rw [sum_filter, sum_mul]
  apply sum_le_sum
  intro a ha
  split
  · next hp => rw [h a ha hp]
  · rw [zero_mul]
    exact mul_nonneg (hw a ha) (sq_nonneg _)

#print axioms orthogonal_sieve_moment
#print axioms sieve_zero_hit_bound

end Erdos1108
