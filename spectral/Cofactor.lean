module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- Translation by A mod d injects the positive multiples into the
corresponding shifted interval, then into its divisibility-preserving cofactors. -/
theorem cofactor_count (A M : ℕ) (f : ℕ → ℕ)
    (hc : ∀ i < M, ∀ d ≤ M, d ∣ A+i+1 → d ∣ f i)
    (d : ℕ) (hd : d ≤ M) :
    #{i ∈ range M | d ∣ i+1} ≤ #{i ∈ range M | d ∣ f i} := by
  by_cases h : d = 0
  · simp [h]
  have hmod := Nat.mod_lt A (Nat.pos_of_ne_zero h)
  apply card_le_card_of_injOn (fun i => i - A % d)
  · intro i hi
    obtain ⟨hi, hdi⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    have hil := Nat.le_of_dvd (Nat.succ_pos i) hdi
    have hit : i - A % d < M := by omega
    refine mem_filter.mpr ⟨mem_range.mpr hit, hc _ hit _ hd ?_⟩
    have ht : A + (i - A % d) + 1 = d * (A / d) + (i+1) := by
      have := Nat.mod_add_div A d
      omega
    rw [ht]
    exact dvd_add (dvd_mul_right d _) hdi
  · intro i hi j hj he
    have hi' := Nat.le_of_dvd (Nat.succ_pos i) (mem_filter.mp hi).2
    have hj' := Nat.le_of_dvd (Nat.succ_pos j) (mem_filter.mp hj).2
    dsimp at he
    omega

/-- The triangular cofactor lower bound for any interval length. -/
theorem cofactor_triangle (A M : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < M, 0 < f i)
    (hc : ∀ i < M, ∀ d ≤ M, d ∣ A+i+1 → d ∣ f i) :
    ∑ i ∈ range M, (i+1) ≤ ∑ i ∈ range M, f i := by
  let row := fun n => ∑ d ∈ range (M+1) with d ∣ n, Nat.totient d
  have switch (g : ℕ → ℕ) :
      ∑ i ∈ range M, row (g i) =
      ∑ d ∈ range (M+1), #{i ∈ range M | d ∣ g i} * Nat.totient d := by
    simp only [row, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [← sum_filter, sum_const, smul_eq_mul]
  calc
    _ ≤ ∑ i ∈ range M, row (i+1) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      conv_lhs => rw [← Nat.sum_totient' (i+1)]
      apply sum_le_sum_of_subset
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      have := mem_range.mp h₁
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), h₂⟩
    _ ≤ ∑ i ∈ range M, row (f i) := by
      rw [switch (fun i => i+1), switch f]
      exact sum_le_sum fun d hd => Nat.mul_le_mul_right _
        (cofactor_count A M f hc d (Nat.le_of_lt_succ (mem_range.mp hd)))
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      conv_rhs => rw [← Nat.sum_totient (f i)]
      apply sum_le_sum_of_subset
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, (hf i (mem_range.mp hi)).ne'⟩

/-- Divide out the first factorial and change the overall sign to make
the first digit one. The remaining offsets start at one. -/
def scaledDigits (s : Finset ℕ) (c : ℕ → ℤ) (a : ℤ) : ℤ :=
  1 + ∑ i ∈ s, c i * ∏ j ∈ range (i+1), (a + j + 1)

/-- Substitution at -h detects a missing divisor. Actual factorial digits
are in {0,1,-1}, but the implication works for arbitrary integral digits. -/
theorem tail_missing_divisor (s : Finset ℕ) (c : ℕ → ℤ) (a h : ℤ)
    (hh : 3 ≤ h) (hs : (scaledDigits s c (-h)).natAbs < (a+h).natAbs) :
    ¬ (a+h) ∣ scaledDigits s c a := by
  have hmod : scaledDigits s c a ≡ scaledDigits s c (-h) [ZMOD a+h] := by
    unfold scaledDigits
    apply Int.ModEq.add_left
    apply Int.ModEq.sum
    intro i hi
    apply Int.ModEq.mul_left
    apply Int.ModEq.prod
    intro j hj
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    have he : (a + j + 1) - (-h + j + 1) = a + h := by omega
    rw [he]
  intro ha
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hmod.dvd_iff.mp ha) hs
  have hd : 1-h ∣ scaledDigits s c (-h) - 1 := by
    unfold scaledDigits
    rw [add_sub_cancel_left]
    apply dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_right
    have hu := Finset.dvd_prod_of_mem (fun j : ℕ => -h + j + 1)
      (show 0 ∈ range (i+1) from mem_range.mpr (Nat.succ_pos i))
    simpa [sub_eq_add_neg, add_comm] using hu
  rw [hz] at hd
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.cofactor_count
#print axioms Erdos1108.Spectral.cofactor_triangle
#print axioms Erdos1108.Spectral.tail_missing_divisor
