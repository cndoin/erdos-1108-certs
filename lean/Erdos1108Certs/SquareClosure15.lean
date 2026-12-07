import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.SquarePruning
import Erdos1108Certs.SquareClassification15

/-!
# Erdős #1108 — square witnesses at `15!`

`Erdos1108Certs.SquareClosure15`

The witness half of the classification: the fifteen sets whose factorial sums are squares, with
the root recorded for each.

The converse — that no other subset squares — is the substantive direction and lives in
`SquareClosure15Full.square_imp_mem_squares15Full`, which decides every nonempty subset of
`{1, …, 15}` after the pruning tests of `SquarePruning`.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **The 15 square subsets of `{1, …, 15}`.** -/
def squares15 : Finset (Finset ℕ) :=
  { {1}, {1, 2, 3}, {1, 4}, {1, 5}, {4, 5}, {1, 2, 3, 6}, {1, 5, 6}, {1, 7},
    {4, 5, 7}, {1, 2, 3, 7, 8}, {1, 4, 5, 6, 7, 8}, {1, 2, 3, 6, 9}, {1, 4, 8, 9},
    {1, 2, 3, 6, 7, 8, 10}, {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15} }

/-- The number of square subsets is 15. -/
theorem squares15_card : squares15.card = 15 := by decide

/-- Each listed set really is a square. -/
theorem squares15_mem_square : ∀ S ∈ squares15, ∃ x, x ^ 2 = factSum S := by
  intro S hS
  simp only [squares15, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨1, sq_1.symm⟩
  · exact ⟨3, sq_1_2_3.symm⟩
  · exact ⟨5, sq_1_4.symm⟩
  · exact ⟨11, sq_1_5.symm⟩
  · exact ⟨12, sq_4_5.symm⟩
  · exact ⟨27, sq_1_2_3_6.symm⟩
  · exact ⟨29, sq_1_5_6.symm⟩
  · exact ⟨71, sq_1_7.symm⟩
  · exact ⟨72, sq_4_5_7.symm⟩
  · exact ⟨213, sq_1_2_3_7_8.symm⟩
  · exact ⟨215, sq_1_4_5_6_7_8.symm⟩
  · exact ⟨603, sq_1_2_3_6_9.symm⟩
  · exact ⟨635, sq_1_4_8_9.symm⟩
  · exact ⟨1917, sq_1_2_3_6_7_8_10.symm⟩
  · exact ⟨1183893, sq_1_2_3_7_8_9_10_11_12_13_14_15.symm⟩

/-- **The largest known solution**, stated on its own. -/
theorem largest_square :
    factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15} = 1183893 ^ 2 :=
  sq_1_2_3_7_8_9_10_11_12_13_14_15

end Erdos1108
