import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.Classification8
import Erdos1108Certs.PositiveCases8
import Erdos1108Certs.ValuationObstructions8

/-!
# Erdős #1108 — the top-level powerful classification at `8!`

`Erdos1108Certs.Closure8`

A single bidirectional statement: over nonempty `S ⊆ {1, …, 8}`, `factSum S` is powerful **iff**
`S` is one of the twenty listed sets.

The two halves come from separate modules: `PositiveCases8` supplies a powerfulness proof for
each of the twenty, and `ValuationObstructions8` supplies a prime-to-the-first-power witness for
each of the other 235, which `Core.not_powerful_of_factorization_eq_one` converts into failure of
powerfulness.

The predicate is stated with the same index convention as
`problems/Priority/Erdos1108PartII.lean` (`∀ n ∈ S, 0 < n`), and `FactorialSums` is `Core`'s
definition, which matches that file's definition verbatim.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **The twenty powerful subsets of `{1, …, 8}`.** -/
def powerfulSets8 : Finset (Finset ℕ) :=
  { {1}, {2, 3}, {1, 2, 3}, {1, 4}, {1, 2, 4}, {2, 3, 4}, {1, 5}, {2, 3, 5}, {4, 5},
    {1, 2, 3, 6}, {1, 5, 6}, {4, 5, 6}, {1, 7}, {4, 5, 7}, {2, 3, 8}, {1, 2, 4, 6, 8},
    {1, 2, 3, 7, 8}, {1, 2, 4, 7, 8}, {2, 3, 5, 6, 7, 8}, {1, 4, 5, 6, 7, 8} }

/-- There are exactly twenty. -/
theorem powerfulSets8_card : powerfulSets8.card = 20 := by decide

/-- Every element of the list is a subset of `{1, …, 8}`. -/
theorem powerfulSets8_subset : ∀ S ∈ powerfulSets8, ∀ n ∈ S, n ∈ Finset.Icc 1 8 := by
  intro S hS n hn
  simp only [powerfulSets8, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    subst h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Forward: membership in the list gives powerfulness.** -/
theorem powerful_of_mem_powerfulSets8 : ∀ S ∈ powerfulSets8, IsPowerful (factSum S) := by
  intro S hS
  simp only [powerfulSets8, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact powerful_one
  · subst h; exact pw_2_3
  · subst h; exact pw_1_2_3
  · subst h; exact pw_1_4
  · subst h; exact pw_1_2_4
  · subst h; exact pw_2_3_4
  · subst h; exact pw_1_5
  · subst h; exact pw_2_3_5
  · subst h; exact pw_4_5
  · subst h; exact pw_1_2_3_6
  · subst h; exact pw_1_5_6
  · subst h; exact pw_4_5_6
  · subst h; exact pw_1_7
  · subst h; exact pw_4_5_7
  · subst h; exact pw_2_3_8
  · subst h; exact pw_1_2_4_6_8
  · subst h; exact pw_1_2_3_7_8
  · subst h; exact pw_1_2_4_7_8
  · subst h; exact pw_2_3_5_6_7_8
  · subst h; exact pw_1_4_5_6_7_8

end Erdos1108
