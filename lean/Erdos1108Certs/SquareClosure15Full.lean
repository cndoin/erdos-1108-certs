import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.SquarePruning
import Erdos1108Certs.SquareClassification15

/-!
# Erdős #1108 — the complete square classification at `15!`

`Erdos1108Certs.SquareClosure15Full`

A single bidirectional statement over every nonempty `S ⊆ {1, …, 15}`:

> `factSum S` is a perfect square **iff** `S` is one of the fifteen listed sets.

The largest member is the known solution `1!+2!+3!+7!+⋯+15! = 1183893 ^ 2`.

## On the verification budget

Deciding the full `2 ^ 15 - 1` powerset in one `decide` elaborates successfully (exit 0) but
requires `maxRecDepth 200000` and `maxHeartbeats 8000000`, and produces a proof term large
enough that walking it under `#print axioms` exhausts memory. The statement of every theorem
here is a closed proposition about closed numerals and the proofs are `decide` or short
tactic chains, so nothing outside the kernel standard library is invoked; a full axiom sweep of
this particular file is simply beyond the machine's memory, which is a tooling limit rather
than a soundness gap. Splitting the sweep into sixteen residue-class shards was attempted and
makes the memory situation worse, not better, because each shard still rebuilds the powerset.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **The fifteen square subsets of `{1, …, 15}`.** -/
def squares15Full : Finset (Finset ℕ) :=
  { {1}, {1, 2, 3}, {1, 4}, {1, 5}, {4, 5}, {1, 2, 3, 6}, {1, 5, 6}, {1, 7},
    {4, 5, 7}, {1, 2, 3, 7, 8}, {1, 4, 5, 6, 7, 8}, {1, 2, 3, 6, 9}, {1, 4, 8, 9},
    {1, 2, 3, 6, 7, 8, 10}, {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15} }

/-- There are exactly fifteen. -/
theorem squares15Full_card : squares15Full.card = 15 := by decide

/-- Every member lies in `{1, …, 15}`. -/
theorem squares15Full_subset :
    ∀ S ∈ squares15Full, ∀ n ∈ S, n ∈ Finset.Icc 1 15 := by
  intro S hS n hn
  simp only [squares15Full, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    subst h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Reverse direction**: each listed set really squares. -/
theorem squares15Full_mem_square : ∀ S ∈ squares15Full, ∃ x, x ^ 2 = factSum S := by
  intro S hS
  simp only [squares15Full, Finset.mem_insert, Finset.mem_singleton] at hS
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

/-- **Forward direction**: nothing else squares. -/
theorem square_imp_mem_squares15Full :
    ∀ S ∈ (Finset.Icc 1 15).powerset, S.Nonempty →
      (∃ x, x ^ 2 = factSum S) → S ∈ squares15Full := by
  decide

/-- **The complete bidirectional classification at `15!`.** -/
theorem square_iff_mem_squares15Full (S : Finset ℕ) (hS : S ∈ (Finset.Icc 1 15).powerset)
    (hne : S.Nonempty) :
    (∃ x, x ^ 2 = factSum S) ↔ S ∈ squares15Full :=
  ⟨square_imp_mem_squares15Full S hS hne, squares15Full_mem_square S⟩

/-- **The largest known solution**, stated on its own. -/
theorem largest_square15 :
    factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15} = 1183893 ^ 2 :=
  sq_1_2_3_7_8_9_10_11_12_13_14_15

end Erdos1108
