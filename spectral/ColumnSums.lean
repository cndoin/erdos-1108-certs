module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- If each of k rows has a choices, the column totals separate at
most (k+1)^d tuples. No assumption of common row alphabets is needed. -/
theorem column_count {k a d : ℕ} (bits : Fin k → Fin a → Fin d → Bool)
    (h : ∀ x y : Fin k → Fin a,
      (∀ j, (∑ i : Fin k, (bits i (x i) j).toNat) =
            (∑ i : Fin k, (bits i (y i) j).toNat)) → x = y) :
    a^k ≤ (k+1)^d := by
  let col : (Fin k → Fin a) → Fin d → Fin (k+1) := fun x j =>
    ⟨∑ i : Fin k, (bits i (x i) j).toNat, by
      have ht : ∑ i : Fin k, (bits i (x i) j).toNat ≤ ∑ _i : Fin k, 1 := by
        apply sum_le_sum
        intro i _
        cases bits i (x i) j <;> decide
      exact Nat.lt_succ_of_le (by simpa using ht)⟩
  have hi : Function.Injective col := by
    intro x y he
    apply h x y
    intro j
    exact congrArg Fin.val (congrFun he j)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective col hi

/-- A zero mixed sum needs at least two comparable nonzero terms. -/
theorem comparable_terms {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (hs : ∑ i ∈ I, w i = 0) (hn : ∃ i ∈ I, w i ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < |w j| ∧ |w j| ≤ |w i| ∧
        |w i| ≤ (I.card : ℝ) * |w j| := by
  classical
  obtain ⟨a,ha,ha'⟩ := hn
  obtain ⟨i,hi,hmax⟩ := exists_max_image I (fun j => |w j|) ⟨a,ha⟩
  have hw := lt_of_lt_of_le (abs_pos.mpr ha') (hmax a ha)
  have hsum : |w i| ≤ ∑ j ∈ I.erase i, |w j| := by
    rw [← add_sum_erase I w hi] at hs
    rw [eq_neg_of_add_eq_zero_left hs, abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hne : (I.erase i).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hsum
    exact hw.not_ge hsum
  obtain ⟨j,hj,hjmax⟩ := exists_max_image _ (fun t => |w t|) hne
  have hle : |w i| ≤ (I.card : ℝ) * |w j| := by
    calc
      _ ≤ ∑ t ∈ I.erase i, |w t| := hsum
      _ ≤ ∑ _t ∈ I.erase i, |w j| := sum_le_sum hjmax
      _ ≤ ∑ _t ∈ I, |w j| :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ = _ := by simp
  obtain ⟨hji,hj'⟩ := mem_erase.mp hj
  have hp : 0 < |w j| := by
    by_contra! h
    have he := le_antisymm h (abs_nonneg _)
    rw [he, mul_zero] at hle
    exact hw.not_ge hle
  exact ⟨i,hi,j,hj',Ne.symm hji,hp,hmax j hj',hle⟩

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.column_count
#print axioms Erdos1108.Spectral.comparable_terms
