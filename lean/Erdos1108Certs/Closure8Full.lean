import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.LockedExclusions
import Erdos1108Certs.Classification8
import Erdos1108Certs.PositiveCases8
import Erdos1108Certs.ValuationObstructions8

/-!
# Erdős #1108 — the complete powerful classification at `8!`

`Erdos1108Certs.Closure8Full`

A single bidirectional statement over every nonempty `S ⊆ {1, …, 8}`:

> `factSum S` is powerful **iff** `S` is one of the twenty listed sets.

The reverse direction is `PositiveCases8`. The forward direction runs through the
valuation-1 obstruction: for each of the other 235 subsets there is a prime `p` with
`p ^ 1 ∣ sum` and `¬ p ^ 2 ∣ sum`, so `v_p(sum) = 1` by
`LockedExclusions.factorization_eq_one_of_dvd_not_dvd_sq`, and a valuation of exactly
one forbids powerfulness by `Core.not_powerful_of_factorization_eq_one`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Nat

namespace Erdos1108

open scoped BigOperators

/-- **The twenty powerful subsets of `{1, …, 8}`.** -/
def powerfulSets8Full : Finset (Finset ℕ) :=
  {{1},
   {1, 2, 3},
   {1, 2, 3, 6},
   {1, 2, 3, 7, 8},
   {1, 2, 4},
   {1, 2, 4, 6, 8},
   {1, 2, 4, 7, 8},
   {1, 4},
   {1, 4, 5, 6, 7, 8},
   {1, 5},
   {1, 5, 6},
   {1, 7},
   {2, 3},
   {2, 3, 4},
   {2, 3, 5},
   {2, 3, 5, 6, 7, 8},
   {2, 3, 8},
   {4, 5},
   {4, 5, 6},
   {4, 5, 7}}

theorem powerfulSets8Full_card : powerfulSets8Full.card = 20 := by decide

theorem powerfulSets8Full_subset :
    ∀ S ∈ powerfulSets8Full, ∀ n ∈ S, n ∈ Finset.Icc 1 8 := by
  intro S hS n hn
  simp only [powerfulSets8Full, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    subst h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## Reverse direction -/

theorem powerful_of_mem_powerfulSets8Full :
    ∀ S ∈ powerfulSets8Full, IsPowerful (factSum S) := by
  intro S hS
  simp only [powerfulSets8Full, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact powerful_one
  · subst h; exact pw_1_2_3
  · subst h; exact pw_1_2_3_6
  · subst h; exact pw_1_2_3_7_8
  · subst h; exact pw_1_2_4
  · subst h; exact pw_1_2_4_6_8
  · subst h; exact pw_1_2_4_7_8
  · subst h; exact pw_1_4
  · subst h; exact pw_1_4_5_6_7_8
  · subst h; exact pw_1_5
  · subst h; exact pw_1_5_6
  · subst h; exact pw_1_7
  · subst h; exact pw_2_3
  · subst h; exact pw_2_3_4
  · subst h; exact pw_2_3_5
  · subst h; exact pw_2_3_5_6_7_8
  · subst h; exact pw_2_3_8
  · subst h; exact pw_4_5
  · subst h; exact pw_4_5_6
  · subst h; exact pw_4_5_7

/-! ## Forward direction: the 235 exclusions -/

/-- `factSum {2} = 2`, with `2` occurring exactly once. -/
theorem npf_2_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_val : factSum {2} = 2 := by decide
theorem npf_2 : ¬ IsPowerful (factSum {2}) := by
  have hd : 2 ^ 1 ∣ factSum {2} ∧ ¬ 2 ^ 2 ∣ factSum {2} := by
    rw [npf_2_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_prime) hfac

/-- `factSum {1, 2} = 3`, with `3` occurring exactly once. -/
theorem npf_1_2_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_val : factSum {1, 2} = 3 := by decide
theorem npf_1_2 : ¬ IsPowerful (factSum {1, 2}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2} := by
    rw [npf_1_2_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_prime) hfac

/-- `factSum {3} = 6`, with `2` occurring exactly once. -/
theorem npf_3_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_val : factSum {3} = 6 := by decide
theorem npf_3 : ¬ IsPowerful (factSum {3}) := by
  have hd : 2 ^ 1 ∣ factSum {3} ∧ ¬ 2 ^ 2 ∣ factSum {3} := by
    rw [npf_3_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_prime) hfac

/-- `factSum {1, 3} = 7`, with `7` occurring exactly once. -/
theorem npf_1_3_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_3_val : factSum {1, 3} = 7 := by decide
theorem npf_1_3 : ¬ IsPowerful (factSum {1, 3}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3} := by
    rw [npf_1_3_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_3_prime) hfac

/-- `factSum {4} = 24`, with `3` occurring exactly once. -/
theorem npf_4_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_val : factSum {4} = 24 := by decide
theorem npf_4 : ¬ IsPowerful (factSum {4}) := by
  have hd : 3 ^ 1 ∣ factSum {4} ∧ ¬ 3 ^ 2 ∣ factSum {4} := by
    rw [npf_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_prime) hfac

/-- `factSum {2, 4} = 26`, with `2` occurring exactly once. -/
theorem npf_2_4_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_val : factSum {2, 4} = 26 := by decide
theorem npf_2_4 : ¬ IsPowerful (factSum {2, 4}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4} := by
    rw [npf_2_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_prime) hfac

/-- `factSum {3, 4} = 30`, with `2` occurring exactly once. -/
theorem npf_3_4_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_val : factSum {3, 4} = 30 := by decide
theorem npf_3_4 : ¬ IsPowerful (factSum {3, 4}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4} := by
    rw [npf_3_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_prime) hfac

/-- `factSum {1, 3, 4} = 31`, with `31` occurring exactly once. -/
theorem npf_1_3_4_prime : (31 : ℕ).Prime := by norm_num
theorem npf_1_3_4_val : factSum {1, 3, 4} = 31 := by decide
theorem npf_1_3_4 : ¬ IsPowerful (factSum {1, 3, 4}) := by
  have hd : 31 ^ 1 ∣ factSum {1, 3, 4} ∧ ¬ 31 ^ 2 ∣ factSum {1, 3, 4} := by
    rw [npf_1_3_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npf_1_3_4_prime) hfac

/-- `factSum {1, 2, 3, 4} = 33`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_val : factSum {1, 2, 3, 4} = 33 := by decide
theorem npf_1_2_3_4 : ¬ IsPowerful (factSum {1, 2, 3, 4}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4} := by
    rw [npf_1_2_3_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_prime) hfac

/-- `factSum {5} = 120`, with `3` occurring exactly once. -/
theorem npf_5_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_val : factSum {5} = 120 := by decide
theorem npf_5 : ¬ IsPowerful (factSum {5}) := by
  have hd : 3 ^ 1 ∣ factSum {5} ∧ ¬ 3 ^ 2 ∣ factSum {5} := by
    rw [npf_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_prime) hfac

/-- `factSum {2, 5} = 122`, with `2` occurring exactly once. -/
theorem npf_2_5_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_val : factSum {2, 5} = 122 := by decide
theorem npf_2_5 : ¬ IsPowerful (factSum {2, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5} := by
    rw [npf_2_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_prime) hfac

/-- `factSum {1, 2, 5} = 123`, with `3` occurring exactly once. -/
theorem npf_1_2_5_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_val : factSum {1, 2, 5} = 123 := by decide
theorem npf_1_2_5 : ¬ IsPowerful (factSum {1, 2, 5}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5} := by
    rw [npf_1_2_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_prime) hfac

/-- `factSum {3, 5} = 126`, with `2` occurring exactly once. -/
theorem npf_3_5_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_val : factSum {3, 5} = 126 := by decide
theorem npf_3_5 : ¬ IsPowerful (factSum {3, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5} := by
    rw [npf_3_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_prime) hfac

/-- `factSum {1, 3, 5} = 127`, with `127` occurring exactly once. -/
theorem npf_1_3_5_prime : (127 : ℕ).Prime := by norm_num
theorem npf_1_3_5_val : factSum {1, 3, 5} = 127 := by decide
theorem npf_1_3_5 : ¬ IsPowerful (factSum {1, 3, 5}) := by
  have hd : 127 ^ 1 ∣ factSum {1, 3, 5} ∧ ¬ 127 ^ 2 ∣ factSum {1, 3, 5} := by
    rw [npf_1_3_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 127) (npf_1_3_5_prime) hfac

/-- `factSum {1, 2, 3, 5} = 129`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_val : factSum {1, 2, 3, 5} = 129 := by decide
theorem npf_1_2_3_5 : ¬ IsPowerful (factSum {1, 2, 3, 5}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5} := by
    rw [npf_1_2_3_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_prime) hfac

/-- `factSum {1, 4, 5} = 145`, with `5` occurring exactly once. -/
theorem npf_1_4_5_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_val : factSum {1, 4, 5} = 145 := by decide
theorem npf_1_4_5 : ¬ IsPowerful (factSum {1, 4, 5}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5} := by
    rw [npf_1_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_prime) hfac

/-- `factSum {2, 4, 5} = 146`, with `2` occurring exactly once. -/
theorem npf_2_4_5_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_val : factSum {2, 4, 5} = 146 := by decide
theorem npf_2_4_5 : ¬ IsPowerful (factSum {2, 4, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5} := by
    rw [npf_2_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_prime) hfac

/-- `factSum {1, 2, 4, 5} = 147`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_val : factSum {1, 2, 4, 5} = 147 := by decide
theorem npf_1_2_4_5 : ¬ IsPowerful (factSum {1, 2, 4, 5}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5} := by
    rw [npf_1_2_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_prime) hfac

/-- `factSum {3, 4, 5} = 150`, with `2` occurring exactly once. -/
theorem npf_3_4_5_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_val : factSum {3, 4, 5} = 150 := by decide
theorem npf_3_4_5 : ¬ IsPowerful (factSum {3, 4, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5} := by
    rw [npf_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_prime) hfac

/-- `factSum {1, 3, 4, 5} = 151`, with `151` occurring exactly once. -/
theorem npf_1_3_4_5_prime : (151 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_val : factSum {1, 3, 4, 5} = 151 := by decide
theorem npf_1_3_4_5 : ¬ IsPowerful (factSum {1, 3, 4, 5}) := by
  have hd : 151 ^ 1 ∣ factSum {1, 3, 4, 5} ∧ ¬ 151 ^ 2 ∣ factSum {1, 3, 4, 5} := by
    rw [npf_1_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 151) (npf_1_3_4_5_prime) hfac

/-- `factSum {2, 3, 4, 5} = 152`, with `19` occurring exactly once. -/
theorem npf_2_3_4_5_prime : (19 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_val : factSum {2, 3, 4, 5} = 152 := by decide
theorem npf_2_3_4_5 : ¬ IsPowerful (factSum {2, 3, 4, 5}) := by
  have hd : 19 ^ 1 ∣ factSum {2, 3, 4, 5} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5} := by
    rw [npf_2_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npf_2_3_4_5_prime) hfac

/-- `factSum {1, 2, 3, 4, 5} = 153`, with `17` occurring exactly once. -/
theorem npf_1_2_3_4_5_prime : (17 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_val : factSum {1, 2, 3, 4, 5} = 153 := by decide
theorem npf_1_2_3_4_5 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 2, 3, 4, 5} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 4, 5} := by
    rw [npf_1_2_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npf_1_2_3_4_5_prime) hfac

/-- `factSum {6} = 720`, with `5` occurring exactly once. -/
theorem npf_6_prime : (5 : ℕ).Prime := by norm_num
theorem npf_6_val : factSum {6} = 720 := by decide
theorem npf_6 : ¬ IsPowerful (factSum {6}) := by
  have hd : 5 ^ 1 ∣ factSum {6} ∧ ¬ 5 ^ 2 ∣ factSum {6} := by
    rw [npf_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_6_prime) hfac

/-- `factSum {1, 6} = 721`, with `7` occurring exactly once. -/
theorem npf_1_6_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_6_val : factSum {1, 6} = 721 := by decide
theorem npf_1_6 : ¬ IsPowerful (factSum {1, 6}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6} := by
    rw [npf_1_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_6_prime) hfac

/-- `factSum {2, 6} = 722`, with `2` occurring exactly once. -/
theorem npf_2_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_6_val : factSum {2, 6} = 722 := by decide
theorem npf_2_6 : ¬ IsPowerful (factSum {2, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6} := by
    rw [npf_2_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_6_prime) hfac

/-- `factSum {1, 2, 6} = 723`, with `3` occurring exactly once. -/
theorem npf_1_2_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_6_val : factSum {1, 2, 6} = 723 := by decide
theorem npf_1_2_6 : ¬ IsPowerful (factSum {1, 2, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6} := by
    rw [npf_1_2_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_6_prime) hfac

/-- `factSum {3, 6} = 726`, with `2` occurring exactly once. -/
theorem npf_3_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_6_val : factSum {3, 6} = 726 := by decide
theorem npf_3_6 : ¬ IsPowerful (factSum {3, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6} := by
    rw [npf_3_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_6_prime) hfac

/-- `factSum {1, 3, 6} = 727`, with `727` occurring exactly once. -/
theorem npf_1_3_6_prime : (727 : ℕ).Prime := by norm_num
theorem npf_1_3_6_val : factSum {1, 3, 6} = 727 := by decide
theorem npf_1_3_6 : ¬ IsPowerful (factSum {1, 3, 6}) := by
  have hd : 727 ^ 1 ∣ factSum {1, 3, 6} ∧ ¬ 727 ^ 2 ∣ factSum {1, 3, 6} := by
    rw [npf_1_3_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 727) (npf_1_3_6_prime) hfac

/-- `factSum {2, 3, 6} = 728`, with `7` occurring exactly once. -/
theorem npf_2_3_6_prime : (7 : ℕ).Prime := by norm_num
theorem npf_2_3_6_val : factSum {2, 3, 6} = 728 := by decide
theorem npf_2_3_6 : ¬ IsPowerful (factSum {2, 3, 6}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6} := by
    rw [npf_2_3_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_2_3_6_prime) hfac

/-- `factSum {4, 6} = 744`, with `3` occurring exactly once. -/
theorem npf_4_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_6_val : factSum {4, 6} = 744 := by decide
theorem npf_4_6 : ¬ IsPowerful (factSum {4, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6} := by
    rw [npf_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_6_prime) hfac

/-- `factSum {1, 4, 6} = 745`, with `5` occurring exactly once. -/
theorem npf_1_4_6_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_6_val : factSum {1, 4, 6} = 745 := by decide
theorem npf_1_4_6 : ¬ IsPowerful (factSum {1, 4, 6}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6} := by
    rw [npf_1_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_6_prime) hfac

/-- `factSum {2, 4, 6} = 746`, with `2` occurring exactly once. -/
theorem npf_2_4_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_6_val : factSum {2, 4, 6} = 746 := by decide
theorem npf_2_4_6 : ¬ IsPowerful (factSum {2, 4, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6} := by
    rw [npf_2_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_6_prime) hfac

/-- `factSum {1, 2, 4, 6} = 747`, with `83` occurring exactly once. -/
theorem npf_1_2_4_6_prime : (83 : ℕ).Prime := by norm_num
theorem npf_1_2_4_6_val : factSum {1, 2, 4, 6} = 747 := by decide
theorem npf_1_2_4_6 : ¬ IsPowerful (factSum {1, 2, 4, 6}) := by
  have hd : 83 ^ 1 ∣ factSum {1, 2, 4, 6} ∧ ¬ 83 ^ 2 ∣ factSum {1, 2, 4, 6} := by
    rw [npf_1_2_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 83) (npf_1_2_4_6_prime) hfac

/-- `factSum {3, 4, 6} = 750`, with `2` occurring exactly once. -/
theorem npf_3_4_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_6_val : factSum {3, 4, 6} = 750 := by decide
theorem npf_3_4_6 : ¬ IsPowerful (factSum {3, 4, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6} := by
    rw [npf_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_6_prime) hfac

/-- `factSum {1, 3, 4, 6} = 751`, with `751` occurring exactly once. -/
theorem npf_1_3_4_6_prime : (751 : ℕ).Prime := by norm_num
theorem npf_1_3_4_6_val : factSum {1, 3, 4, 6} = 751 := by decide
theorem npf_1_3_4_6 : ¬ IsPowerful (factSum {1, 3, 4, 6}) := by
  have hd : 751 ^ 1 ∣ factSum {1, 3, 4, 6} ∧ ¬ 751 ^ 2 ∣ factSum {1, 3, 4, 6} := by
    rw [npf_1_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 751) (npf_1_3_4_6_prime) hfac

/-- `factSum {2, 3, 4, 6} = 752`, with `47` occurring exactly once. -/
theorem npf_2_3_4_6_prime : (47 : ℕ).Prime := by norm_num
theorem npf_2_3_4_6_val : factSum {2, 3, 4, 6} = 752 := by decide
theorem npf_2_3_4_6 : ¬ IsPowerful (factSum {2, 3, 4, 6}) := by
  have hd : 47 ^ 1 ∣ factSum {2, 3, 4, 6} ∧ ¬ 47 ^ 2 ∣ factSum {2, 3, 4, 6} := by
    rw [npf_2_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npf_2_3_4_6_prime) hfac

/-- `factSum {1, 2, 3, 4, 6} = 753`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_6_val : factSum {1, 2, 3, 4, 6} = 753 := by decide
theorem npf_1_2_3_4_6 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6} := by
    rw [npf_1_2_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_6_prime) hfac

/-- `factSum {5, 6} = 840`, with `3` occurring exactly once. -/
theorem npf_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_6_val : factSum {5, 6} = 840 := by decide
theorem npf_5_6 : ¬ IsPowerful (factSum {5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6} := by
    rw [npf_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_6_prime) hfac

/-- `factSum {2, 5, 6} = 842`, with `2` occurring exactly once. -/
theorem npf_2_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_6_val : factSum {2, 5, 6} = 842 := by decide
theorem npf_2_5_6 : ¬ IsPowerful (factSum {2, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6} := by
    rw [npf_2_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_6_prime) hfac

/-- `factSum {1, 2, 5, 6} = 843`, with `3` occurring exactly once. -/
theorem npf_1_2_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_6_val : factSum {1, 2, 5, 6} = 843 := by decide
theorem npf_1_2_5_6 : ¬ IsPowerful (factSum {1, 2, 5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6} := by
    rw [npf_1_2_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_6_prime) hfac

/-- `factSum {3, 5, 6} = 846`, with `2` occurring exactly once. -/
theorem npf_3_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_6_val : factSum {3, 5, 6} = 846 := by decide
theorem npf_3_5_6 : ¬ IsPowerful (factSum {3, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6} := by
    rw [npf_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_6_prime) hfac

/-- `factSum {1, 3, 5, 6} = 847`, with `7` occurring exactly once. -/
theorem npf_1_3_5_6_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_3_5_6_val : factSum {1, 3, 5, 6} = 847 := by decide
theorem npf_1_3_5_6 : ¬ IsPowerful (factSum {1, 3, 5, 6}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6} := by
    rw [npf_1_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_3_5_6_prime) hfac

/-- `factSum {2, 3, 5, 6} = 848`, with `53` occurring exactly once. -/
theorem npf_2_3_5_6_prime : (53 : ℕ).Prime := by norm_num
theorem npf_2_3_5_6_val : factSum {2, 3, 5, 6} = 848 := by decide
theorem npf_2_3_5_6 : ¬ IsPowerful (factSum {2, 3, 5, 6}) := by
  have hd : 53 ^ 1 ∣ factSum {2, 3, 5, 6} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 5, 6} := by
    rw [npf_2_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 53) (npf_2_3_5_6_prime) hfac

/-- `factSum {1, 2, 3, 5, 6} = 849`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_6_val : factSum {1, 2, 3, 5, 6} = 849 := by decide
theorem npf_1_2_3_5_6 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6} := by
    rw [npf_1_2_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_6_prime) hfac

/-- `factSum {1, 4, 5, 6} = 865`, with `5` occurring exactly once. -/
theorem npf_1_4_5_6_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_6_val : factSum {1, 4, 5, 6} = 865 := by decide
theorem npf_1_4_5_6 : ¬ IsPowerful (factSum {1, 4, 5, 6}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6} := by
    rw [npf_1_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_6_prime) hfac

/-- `factSum {2, 4, 5, 6} = 866`, with `2` occurring exactly once. -/
theorem npf_2_4_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_6_val : factSum {2, 4, 5, 6} = 866 := by decide
theorem npf_2_4_5_6 : ¬ IsPowerful (factSum {2, 4, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6} := by
    rw [npf_2_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_6_prime) hfac

/-- `factSum {1, 2, 4, 5, 6} = 867`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_6_val : factSum {1, 2, 4, 5, 6} = 867 := by decide
theorem npf_1_2_4_5_6 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6} := by
    rw [npf_1_2_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_6_prime) hfac

/-- `factSum {3, 4, 5, 6} = 870`, with `2` occurring exactly once. -/
theorem npf_3_4_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_6_val : factSum {3, 4, 5, 6} = 870 := by decide
theorem npf_3_4_5_6 : ¬ IsPowerful (factSum {3, 4, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6} := by
    rw [npf_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_6_prime) hfac

/-- `factSum {1, 3, 4, 5, 6} = 871`, with `13` occurring exactly once. -/
theorem npf_1_3_4_5_6_prime : (13 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_6_val : factSum {1, 3, 4, 5, 6} = 871 := by decide
theorem npf_1_3_4_5_6 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6} := by
    rw [npf_1_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npf_1_3_4_5_6_prime) hfac

/-- `factSum {2, 3, 4, 5, 6} = 872`, with `109` occurring exactly once. -/
theorem npf_2_3_4_5_6_prime : (109 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_6_val : factSum {2, 3, 4, 5, 6} = 872 := by decide
theorem npf_2_3_4_5_6 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6}) := by
  have hd : 109 ^ 1 ∣ factSum {2, 3, 4, 5, 6} ∧ ¬ 109 ^ 2 ∣ factSum {2, 3, 4, 5, 6} := by
    rw [npf_2_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 109) (npf_2_3_4_5_6_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 6} = 873`, with `97` occurring exactly once. -/
theorem npf_1_2_3_4_5_6_prime : (97 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_6_val : factSum {1, 2, 3, 4, 5, 6} = 873 := by decide
theorem npf_1_2_3_4_5_6 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6}) := by
  have hd : 97 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6} ∧ ¬ 97 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6} := by
    rw [npf_1_2_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 97) (npf_1_2_3_4_5_6_prime) hfac

/-- `factSum {7} = 5040`, with `5` occurring exactly once. -/
theorem npf_7_prime : (5 : ℕ).Prime := by norm_num
theorem npf_7_val : factSum {7} = 5040 := by decide
theorem npf_7 : ¬ IsPowerful (factSum {7}) := by
  have hd : 5 ^ 1 ∣ factSum {7} ∧ ¬ 5 ^ 2 ∣ factSum {7} := by
    rw [npf_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_7_prime) hfac

/-- `factSum {2, 7} = 5042`, with `2` occurring exactly once. -/
theorem npf_2_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_7_val : factSum {2, 7} = 5042 := by decide
theorem npf_2_7 : ¬ IsPowerful (factSum {2, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7} := by
    rw [npf_2_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_7_prime) hfac

/-- `factSum {1, 2, 7} = 5043`, with `3` occurring exactly once. -/
theorem npf_1_2_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_7_val : factSum {1, 2, 7} = 5043 := by decide
theorem npf_1_2_7 : ¬ IsPowerful (factSum {1, 2, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7} := by
    rw [npf_1_2_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_7_prime) hfac

/-- `factSum {3, 7} = 5046`, with `2` occurring exactly once. -/
theorem npf_3_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_7_val : factSum {3, 7} = 5046 := by decide
theorem npf_3_7 : ¬ IsPowerful (factSum {3, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7} := by
    rw [npf_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_7_prime) hfac

/-- `factSum {1, 3, 7} = 5047`, with `103` occurring exactly once. -/
theorem npf_1_3_7_prime : (103 : ℕ).Prime := by norm_num
theorem npf_1_3_7_val : factSum {1, 3, 7} = 5047 := by decide
theorem npf_1_3_7 : ¬ IsPowerful (factSum {1, 3, 7}) := by
  have hd : 103 ^ 1 ∣ factSum {1, 3, 7} ∧ ¬ 103 ^ 2 ∣ factSum {1, 3, 7} := by
    rw [npf_1_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 103) (npf_1_3_7_prime) hfac

/-- `factSum {2, 3, 7} = 5048`, with `631` occurring exactly once. -/
theorem npf_2_3_7_prime : (631 : ℕ).Prime := by norm_num
theorem npf_2_3_7_val : factSum {2, 3, 7} = 5048 := by decide
theorem npf_2_3_7 : ¬ IsPowerful (factSum {2, 3, 7}) := by
  have hd : 631 ^ 1 ∣ factSum {2, 3, 7} ∧ ¬ 631 ^ 2 ∣ factSum {2, 3, 7} := by
    rw [npf_2_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 631) (npf_2_3_7_prime) hfac

/-- `factSum {1, 2, 3, 7} = 5049`, with `11` occurring exactly once. -/
theorem npf_1_2_3_7_prime : (11 : ℕ).Prime := by norm_num
theorem npf_1_2_3_7_val : factSum {1, 2, 3, 7} = 5049 := by decide
theorem npf_1_2_3_7 : ¬ IsPowerful (factSum {1, 2, 3, 7}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 7} := by
    rw [npf_1_2_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_1_2_3_7_prime) hfac

/-- `factSum {4, 7} = 5064`, with `3` occurring exactly once. -/
theorem npf_4_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_7_val : factSum {4, 7} = 5064 := by decide
theorem npf_4_7 : ¬ IsPowerful (factSum {4, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7} := by
    rw [npf_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_7_prime) hfac

/-- `factSum {1, 4, 7} = 5065`, with `5` occurring exactly once. -/
theorem npf_1_4_7_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_7_val : factSum {1, 4, 7} = 5065 := by decide
theorem npf_1_4_7 : ¬ IsPowerful (factSum {1, 4, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7} := by
    rw [npf_1_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_7_prime) hfac

/-- `factSum {2, 4, 7} = 5066`, with `2` occurring exactly once. -/
theorem npf_2_4_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_7_val : factSum {2, 4, 7} = 5066 := by decide
theorem npf_2_4_7 : ¬ IsPowerful (factSum {2, 4, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7} := by
    rw [npf_2_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_7_prime) hfac

/-- `factSum {1, 2, 4, 7} = 5067`, with `563` occurring exactly once. -/
theorem npf_1_2_4_7_prime : (563 : ℕ).Prime := by norm_num
theorem npf_1_2_4_7_val : factSum {1, 2, 4, 7} = 5067 := by decide
theorem npf_1_2_4_7 : ¬ IsPowerful (factSum {1, 2, 4, 7}) := by
  have hd : 563 ^ 1 ∣ factSum {1, 2, 4, 7} ∧ ¬ 563 ^ 2 ∣ factSum {1, 2, 4, 7} := by
    rw [npf_1_2_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 563) (npf_1_2_4_7_prime) hfac

/-- `factSum {3, 4, 7} = 5070`, with `2` occurring exactly once. -/
theorem npf_3_4_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_7_val : factSum {3, 4, 7} = 5070 := by decide
theorem npf_3_4_7 : ¬ IsPowerful (factSum {3, 4, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7} := by
    rw [npf_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_7_prime) hfac

/-- `factSum {1, 3, 4, 7} = 5071`, with `11` occurring exactly once. -/
theorem npf_1_3_4_7_prime : (11 : ℕ).Prime := by norm_num
theorem npf_1_3_4_7_val : factSum {1, 3, 4, 7} = 5071 := by decide
theorem npf_1_3_4_7 : ¬ IsPowerful (factSum {1, 3, 4, 7}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 4, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 7} := by
    rw [npf_1_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_1_3_4_7_prime) hfac

/-- `factSum {2, 3, 4, 7} = 5072`, with `317` occurring exactly once. -/
theorem npf_2_3_4_7_prime : (317 : ℕ).Prime := by norm_num
theorem npf_2_3_4_7_val : factSum {2, 3, 4, 7} = 5072 := by decide
theorem npf_2_3_4_7 : ¬ IsPowerful (factSum {2, 3, 4, 7}) := by
  have hd : 317 ^ 1 ∣ factSum {2, 3, 4, 7} ∧ ¬ 317 ^ 2 ∣ factSum {2, 3, 4, 7} := by
    rw [npf_2_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 317) (npf_2_3_4_7_prime) hfac

/-- `factSum {1, 2, 3, 4, 7} = 5073`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_7_val : factSum {1, 2, 3, 4, 7} = 5073 := by decide
theorem npf_1_2_3_4_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7} := by
    rw [npf_1_2_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_7_prime) hfac

/-- `factSum {5, 7} = 5160`, with `3` occurring exactly once. -/
theorem npf_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_7_val : factSum {5, 7} = 5160 := by decide
theorem npf_5_7 : ¬ IsPowerful (factSum {5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7} := by
    rw [npf_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_7_prime) hfac

/-- `factSum {1, 5, 7} = 5161`, with `13` occurring exactly once. -/
theorem npf_1_5_7_prime : (13 : ℕ).Prime := by norm_num
theorem npf_1_5_7_val : factSum {1, 5, 7} = 5161 := by decide
theorem npf_1_5_7 : ¬ IsPowerful (factSum {1, 5, 7}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 5, 7} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 7} := by
    rw [npf_1_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npf_1_5_7_prime) hfac

/-- `factSum {2, 5, 7} = 5162`, with `2` occurring exactly once. -/
theorem npf_2_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_7_val : factSum {2, 5, 7} = 5162 := by decide
theorem npf_2_5_7 : ¬ IsPowerful (factSum {2, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7} := by
    rw [npf_2_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_7_prime) hfac

/-- `factSum {1, 2, 5, 7} = 5163`, with `3` occurring exactly once. -/
theorem npf_1_2_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_7_val : factSum {1, 2, 5, 7} = 5163 := by decide
theorem npf_1_2_5_7 : ¬ IsPowerful (factSum {1, 2, 5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7} := by
    rw [npf_1_2_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_7_prime) hfac

/-- `factSum {3, 5, 7} = 5166`, with `2` occurring exactly once. -/
theorem npf_3_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_7_val : factSum {3, 5, 7} = 5166 := by decide
theorem npf_3_5_7 : ¬ IsPowerful (factSum {3, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7} := by
    rw [npf_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_7_prime) hfac

/-- `factSum {1, 3, 5, 7} = 5167`, with `5167` occurring exactly once. -/
theorem npf_1_3_5_7_prime : (5167 : ℕ).Prime := by norm_num
theorem npf_1_3_5_7_val : factSum {1, 3, 5, 7} = 5167 := by decide
theorem npf_1_3_5_7 : ¬ IsPowerful (factSum {1, 3, 5, 7}) := by
  have hd : 5167 ^ 1 ∣ factSum {1, 3, 5, 7} ∧ ¬ 5167 ^ 2 ∣ factSum {1, 3, 5, 7} := by
    rw [npf_1_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5167) (npf_1_3_5_7_prime) hfac

/-- `factSum {2, 3, 5, 7} = 5168`, with `17` occurring exactly once. -/
theorem npf_2_3_5_7_prime : (17 : ℕ).Prime := by norm_num
theorem npf_2_3_5_7_val : factSum {2, 3, 5, 7} = 5168 := by decide
theorem npf_2_3_5_7 : ¬ IsPowerful (factSum {2, 3, 5, 7}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 5, 7} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 5, 7} := by
    rw [npf_2_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npf_2_3_5_7_prime) hfac

/-- `factSum {1, 2, 3, 5, 7} = 5169`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_7_val : factSum {1, 2, 3, 5, 7} = 5169 := by decide
theorem npf_1_2_3_5_7 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7} := by
    rw [npf_1_2_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_7_prime) hfac

/-- `factSum {1, 4, 5, 7} = 5185`, with `5` occurring exactly once. -/
theorem npf_1_4_5_7_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_7_val : factSum {1, 4, 5, 7} = 5185 := by decide
theorem npf_1_4_5_7 : ¬ IsPowerful (factSum {1, 4, 5, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7} := by
    rw [npf_1_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_7_prime) hfac

/-- `factSum {2, 4, 5, 7} = 5186`, with `2` occurring exactly once. -/
theorem npf_2_4_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_7_val : factSum {2, 4, 5, 7} = 5186 := by decide
theorem npf_2_4_5_7 : ¬ IsPowerful (factSum {2, 4, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7} := by
    rw [npf_2_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_7_prime) hfac

/-- `factSum {1, 2, 4, 5, 7} = 5187`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_7_val : factSum {1, 2, 4, 5, 7} = 5187 := by decide
theorem npf_1_2_4_5_7 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7} := by
    rw [npf_1_2_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_7_prime) hfac

/-- `factSum {3, 4, 5, 7} = 5190`, with `2` occurring exactly once. -/
theorem npf_3_4_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_7_val : factSum {3, 4, 5, 7} = 5190 := by decide
theorem npf_3_4_5_7 : ¬ IsPowerful (factSum {3, 4, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7} := by
    rw [npf_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_7_prime) hfac

/-- `factSum {1, 3, 4, 5, 7} = 5191`, with `29` occurring exactly once. -/
theorem npf_1_3_4_5_7_prime : (29 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_7_val : factSum {1, 3, 4, 5, 7} = 5191 := by decide
theorem npf_1_3_4_5_7 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 3, 4, 5, 7} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 4, 5, 7} := by
    rw [npf_1_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npf_1_3_4_5_7_prime) hfac

/-- `factSum {2, 3, 4, 5, 7} = 5192`, with `11` occurring exactly once. -/
theorem npf_2_3_4_5_7_prime : (11 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_7_val : factSum {2, 3, 4, 5, 7} = 5192 := by decide
theorem npf_2_3_4_5_7 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 5, 7} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 5, 7} := by
    rw [npf_2_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_2_3_4_5_7_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 7} = 5193`, with `577` occurring exactly once. -/
theorem npf_1_2_3_4_5_7_prime : (577 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_7_val : factSum {1, 2, 3, 4, 5, 7} = 5193 := by decide
theorem npf_1_2_3_4_5_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7}) := by
  have hd : 577 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7} ∧ ¬ 577 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7} := by
    rw [npf_1_2_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 577) (npf_1_2_3_4_5_7_prime) hfac

/-- `factSum {6, 7} = 5760`, with `5` occurring exactly once. -/
theorem npf_6_7_prime : (5 : ℕ).Prime := by norm_num
theorem npf_6_7_val : factSum {6, 7} = 5760 := by decide
theorem npf_6_7 : ¬ IsPowerful (factSum {6, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7} := by
    rw [npf_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_6_7_prime) hfac

/-- `factSum {1, 6, 7} = 5761`, with `7` occurring exactly once. -/
theorem npf_1_6_7_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_6_7_val : factSum {1, 6, 7} = 5761 := by decide
theorem npf_1_6_7 : ¬ IsPowerful (factSum {1, 6, 7}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7} := by
    rw [npf_1_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_6_7_prime) hfac

/-- `factSum {2, 6, 7} = 5762`, with `2` occurring exactly once. -/
theorem npf_2_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_6_7_val : factSum {2, 6, 7} = 5762 := by decide
theorem npf_2_6_7 : ¬ IsPowerful (factSum {2, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7} := by
    rw [npf_2_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_6_7_prime) hfac

/-- `factSum {1, 2, 6, 7} = 5763`, with `3` occurring exactly once. -/
theorem npf_1_2_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_6_7_val : factSum {1, 2, 6, 7} = 5763 := by decide
theorem npf_1_2_6_7 : ¬ IsPowerful (factSum {1, 2, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7} := by
    rw [npf_1_2_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_6_7_prime) hfac

/-- `factSum {3, 6, 7} = 5766`, with `2` occurring exactly once. -/
theorem npf_3_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_6_7_val : factSum {3, 6, 7} = 5766 := by decide
theorem npf_3_6_7 : ¬ IsPowerful (factSum {3, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7} := by
    rw [npf_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_6_7_prime) hfac

/-- `factSum {1, 3, 6, 7} = 5767`, with `73` occurring exactly once. -/
theorem npf_1_3_6_7_prime : (73 : ℕ).Prime := by norm_num
theorem npf_1_3_6_7_val : factSum {1, 3, 6, 7} = 5767 := by decide
theorem npf_1_3_6_7 : ¬ IsPowerful (factSum {1, 3, 6, 7}) := by
  have hd : 73 ^ 1 ∣ factSum {1, 3, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 3, 6, 7} := by
    rw [npf_1_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 73) (npf_1_3_6_7_prime) hfac

/-- `factSum {2, 3, 6, 7} = 5768`, with `7` occurring exactly once. -/
theorem npf_2_3_6_7_prime : (7 : ℕ).Prime := by norm_num
theorem npf_2_3_6_7_val : factSum {2, 3, 6, 7} = 5768 := by decide
theorem npf_2_3_6_7 : ¬ IsPowerful (factSum {2, 3, 6, 7}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7} := by
    rw [npf_2_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_2_3_6_7_prime) hfac

/-- `factSum {1, 2, 3, 6, 7} = 5769`, with `641` occurring exactly once. -/
theorem npf_1_2_3_6_7_prime : (641 : ℕ).Prime := by norm_num
theorem npf_1_2_3_6_7_val : factSum {1, 2, 3, 6, 7} = 5769 := by decide
theorem npf_1_2_3_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7}) := by
  have hd : 641 ^ 1 ∣ factSum {1, 2, 3, 6, 7} ∧ ¬ 641 ^ 2 ∣ factSum {1, 2, 3, 6, 7} := by
    rw [npf_1_2_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 641) (npf_1_2_3_6_7_prime) hfac

/-- `factSum {4, 6, 7} = 5784`, with `3` occurring exactly once. -/
theorem npf_4_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_6_7_val : factSum {4, 6, 7} = 5784 := by decide
theorem npf_4_6_7 : ¬ IsPowerful (factSum {4, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7} := by
    rw [npf_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_6_7_prime) hfac

/-- `factSum {1, 4, 6, 7} = 5785`, with `5` occurring exactly once. -/
theorem npf_1_4_6_7_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_6_7_val : factSum {1, 4, 6, 7} = 5785 := by decide
theorem npf_1_4_6_7 : ¬ IsPowerful (factSum {1, 4, 6, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7} := by
    rw [npf_1_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_6_7_prime) hfac

/-- `factSum {2, 4, 6, 7} = 5786`, with `2` occurring exactly once. -/
theorem npf_2_4_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_6_7_val : factSum {2, 4, 6, 7} = 5786 := by decide
theorem npf_2_4_6_7 : ¬ IsPowerful (factSum {2, 4, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7} := by
    rw [npf_2_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_6_7_prime) hfac

/-- `factSum {1, 2, 4, 6, 7} = 5787`, with `643` occurring exactly once. -/
theorem npf_1_2_4_6_7_prime : (643 : ℕ).Prime := by norm_num
theorem npf_1_2_4_6_7_val : factSum {1, 2, 4, 6, 7} = 5787 := by decide
theorem npf_1_2_4_6_7 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7}) := by
  have hd : 643 ^ 1 ∣ factSum {1, 2, 4, 6, 7} ∧ ¬ 643 ^ 2 ∣ factSum {1, 2, 4, 6, 7} := by
    rw [npf_1_2_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 643) (npf_1_2_4_6_7_prime) hfac

/-- `factSum {3, 4, 6, 7} = 5790`, with `2` occurring exactly once. -/
theorem npf_3_4_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_6_7_val : factSum {3, 4, 6, 7} = 5790 := by decide
theorem npf_3_4_6_7 : ¬ IsPowerful (factSum {3, 4, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7} := by
    rw [npf_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_6_7_prime) hfac

/-- `factSum {1, 3, 4, 6, 7} = 5791`, with `5791` occurring exactly once. -/
theorem npf_1_3_4_6_7_prime : (5791 : ℕ).Prime := by norm_num
theorem npf_1_3_4_6_7_val : factSum {1, 3, 4, 6, 7} = 5791 := by decide
theorem npf_1_3_4_6_7 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7}) := by
  have hd : 5791 ^ 1 ∣ factSum {1, 3, 4, 6, 7} ∧ ¬ 5791 ^ 2 ∣ factSum {1, 3, 4, 6, 7} := by
    rw [npf_1_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5791) (npf_1_3_4_6_7_prime) hfac

/-- `factSum {2, 3, 4, 6, 7} = 5792`, with `181` occurring exactly once. -/
theorem npf_2_3_4_6_7_prime : (181 : ℕ).Prime := by norm_num
theorem npf_2_3_4_6_7_val : factSum {2, 3, 4, 6, 7} = 5792 := by decide
theorem npf_2_3_4_6_7 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7}) := by
  have hd : 181 ^ 1 ∣ factSum {2, 3, 4, 6, 7} ∧ ¬ 181 ^ 2 ∣ factSum {2, 3, 4, 6, 7} := by
    rw [npf_2_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 181) (npf_2_3_4_6_7_prime) hfac

/-- `factSum {1, 2, 3, 4, 6, 7} = 5793`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_6_7_val : factSum {1, 2, 3, 4, 6, 7} = 5793 := by decide
theorem npf_1_2_3_4_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7} := by
    rw [npf_1_2_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_6_7_prime) hfac

/-- `factSum {5, 6, 7} = 5880`, with `3` occurring exactly once. -/
theorem npf_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_6_7_val : factSum {5, 6, 7} = 5880 := by decide
theorem npf_5_6_7 : ¬ IsPowerful (factSum {5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7} := by
    rw [npf_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_6_7_prime) hfac

/-- `factSum {1, 5, 6, 7} = 5881`, with `5881` occurring exactly once. -/
theorem npf_1_5_6_7_prime : (5881 : ℕ).Prime := by norm_num
theorem npf_1_5_6_7_val : factSum {1, 5, 6, 7} = 5881 := by decide
theorem npf_1_5_6_7 : ¬ IsPowerful (factSum {1, 5, 6, 7}) := by
  have hd : 5881 ^ 1 ∣ factSum {1, 5, 6, 7} ∧ ¬ 5881 ^ 2 ∣ factSum {1, 5, 6, 7} := by
    rw [npf_1_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5881) (npf_1_5_6_7_prime) hfac

/-- `factSum {2, 5, 6, 7} = 5882`, with `2` occurring exactly once. -/
theorem npf_2_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_6_7_val : factSum {2, 5, 6, 7} = 5882 := by decide
theorem npf_2_5_6_7 : ¬ IsPowerful (factSum {2, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7} := by
    rw [npf_2_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_6_7_prime) hfac

/-- `factSum {1, 2, 5, 6, 7} = 5883`, with `3` occurring exactly once. -/
theorem npf_1_2_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_6_7_val : factSum {1, 2, 5, 6, 7} = 5883 := by decide
theorem npf_1_2_5_6_7 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7} := by
    rw [npf_1_2_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_6_7_prime) hfac

/-- `factSum {3, 5, 6, 7} = 5886`, with `2` occurring exactly once. -/
theorem npf_3_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_6_7_val : factSum {3, 5, 6, 7} = 5886 := by decide
theorem npf_3_5_6_7 : ¬ IsPowerful (factSum {3, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7} := by
    rw [npf_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_6_7_prime) hfac

/-- `factSum {1, 3, 5, 6, 7} = 5887`, with `7` occurring exactly once. -/
theorem npf_1_3_5_6_7_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_3_5_6_7_val : factSum {1, 3, 5, 6, 7} = 5887 := by decide
theorem npf_1_3_5_6_7 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7} := by
    rw [npf_1_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_3_5_6_7_prime) hfac

/-- `factSum {2, 3, 5, 6, 7} = 5888`, with `23` occurring exactly once. -/
theorem npf_2_3_5_6_7_prime : (23 : ℕ).Prime := by norm_num
theorem npf_2_3_5_6_7_val : factSum {2, 3, 5, 6, 7} = 5888 := by decide
theorem npf_2_3_5_6_7 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7}) := by
  have hd : 23 ^ 1 ∣ factSum {2, 3, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 6, 7} := by
    rw [npf_2_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npf_2_3_5_6_7_prime) hfac

/-- `factSum {1, 2, 3, 5, 6, 7} = 5889`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_6_7_val : factSum {1, 2, 3, 5, 6, 7} = 5889 := by decide
theorem npf_1_2_3_5_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7} := by
    rw [npf_1_2_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_6_7_prime) hfac

/-- `factSum {4, 5, 6, 7} = 5904`, with `41` occurring exactly once. -/
theorem npf_4_5_6_7_prime : (41 : ℕ).Prime := by norm_num
theorem npf_4_5_6_7_val : factSum {4, 5, 6, 7} = 5904 := by decide
theorem npf_4_5_6_7 : ¬ IsPowerful (factSum {4, 5, 6, 7}) := by
  have hd : 41 ^ 1 ∣ factSum {4, 5, 6, 7} ∧ ¬ 41 ^ 2 ∣ factSum {4, 5, 6, 7} := by
    rw [npf_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npf_4_5_6_7_prime) hfac

/-- `factSum {1, 4, 5, 6, 7} = 5905`, with `5` occurring exactly once. -/
theorem npf_1_4_5_6_7_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_6_7_val : factSum {1, 4, 5, 6, 7} = 5905 := by decide
theorem npf_1_4_5_6_7 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7} := by
    rw [npf_1_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_6_7_prime) hfac

/-- `factSum {2, 4, 5, 6, 7} = 5906`, with `2` occurring exactly once. -/
theorem npf_2_4_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_6_7_val : factSum {2, 4, 5, 6, 7} = 5906 := by decide
theorem npf_2_4_5_6_7 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7} := by
    rw [npf_2_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_6_7_prime) hfac

/-- `factSum {1, 2, 4, 5, 6, 7} = 5907`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_6_7_val : factSum {1, 2, 4, 5, 6, 7} = 5907 := by decide
theorem npf_1_2_4_5_6_7 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7} := by
    rw [npf_1_2_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_6_7_prime) hfac

/-- `factSum {3, 4, 5, 6, 7} = 5910`, with `2` occurring exactly once. -/
theorem npf_3_4_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_6_7_val : factSum {3, 4, 5, 6, 7} = 5910 := by decide
theorem npf_3_4_5_6_7 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7} := by
    rw [npf_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_6_7_prime) hfac

/-- `factSum {1, 3, 4, 5, 6, 7} = 5911`, with `23` occurring exactly once. -/
theorem npf_1_3_4_5_6_7_prime : (23 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_6_7_val : factSum {1, 3, 4, 5, 6, 7} = 5911 := by decide
theorem npf_1_3_4_5_6_7 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7} := by
    rw [npf_1_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npf_1_3_4_5_6_7_prime) hfac

/-- `factSum {2, 3, 4, 5, 6, 7} = 5912`, with `739` occurring exactly once. -/
theorem npf_2_3_4_5_6_7_prime : (739 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_6_7_val : factSum {2, 3, 4, 5, 6, 7} = 5912 := by decide
theorem npf_2_3_4_5_6_7 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7}) := by
  have hd : 739 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7} ∧ ¬ 739 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7} := by
    rw [npf_2_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 739) (npf_2_3_4_5_6_7_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 6, 7} = 5913`, with `73` occurring exactly once. -/
theorem npf_1_2_3_4_5_6_7_prime : (73 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_6_7_val : factSum {1, 2, 3, 4, 5, 6, 7} = 5913 := by decide
theorem npf_1_2_3_4_5_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7}) := by
  have hd : 73 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7} := by
    rw [npf_1_2_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 73) (npf_1_2_3_4_5_6_7_prime) hfac

/-- `factSum {8} = 40320`, with `5` occurring exactly once. -/
theorem npf_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_8_val : factSum {8} = 40320 := by decide
theorem npf_8 : ¬ IsPowerful (factSum {8}) := by
  have hd : 5 ^ 1 ∣ factSum {8} ∧ ¬ 5 ^ 2 ∣ factSum {8} := by
    rw [npf_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_8_prime) hfac

/-- `factSum {1, 8} = 40321`, with `61` occurring exactly once. -/
theorem npf_1_8_prime : (61 : ℕ).Prime := by norm_num
theorem npf_1_8_val : factSum {1, 8} = 40321 := by decide
theorem npf_1_8 : ¬ IsPowerful (factSum {1, 8}) := by
  have hd : 61 ^ 1 ∣ factSum {1, 8} ∧ ¬ 61 ^ 2 ∣ factSum {1, 8} := by
    rw [npf_1_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 61) (npf_1_8_prime) hfac

/-- `factSum {2, 8} = 40322`, with `2` occurring exactly once. -/
theorem npf_2_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_8_val : factSum {2, 8} = 40322 := by decide
theorem npf_2_8 : ¬ IsPowerful (factSum {2, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 8} := by
    rw [npf_2_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_8_prime) hfac

/-- `factSum {1, 2, 8} = 40323`, with `3` occurring exactly once. -/
theorem npf_1_2_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_8_val : factSum {1, 2, 8} = 40323 := by decide
theorem npf_1_2_8 : ¬ IsPowerful (factSum {1, 2, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 8} := by
    rw [npf_1_2_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_8_prime) hfac

/-- `factSum {3, 8} = 40326`, with `2` occurring exactly once. -/
theorem npf_3_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_8_val : factSum {3, 8} = 40326 := by decide
theorem npf_3_8 : ¬ IsPowerful (factSum {3, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 8} := by
    rw [npf_3_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_8_prime) hfac

/-- `factSum {1, 3, 8} = 40327`, with `823` occurring exactly once. -/
theorem npf_1_3_8_prime : (823 : ℕ).Prime := by norm_num
theorem npf_1_3_8_val : factSum {1, 3, 8} = 40327 := by decide
theorem npf_1_3_8 : ¬ IsPowerful (factSum {1, 3, 8}) := by
  have hd : 823 ^ 1 ∣ factSum {1, 3, 8} ∧ ¬ 823 ^ 2 ∣ factSum {1, 3, 8} := by
    rw [npf_1_3_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 823) (npf_1_3_8_prime) hfac

/-- `factSum {1, 2, 3, 8} = 40329`, with `4481` occurring exactly once. -/
theorem npf_1_2_3_8_prime : (4481 : ℕ).Prime := by norm_num
theorem npf_1_2_3_8_val : factSum {1, 2, 3, 8} = 40329 := by decide
theorem npf_1_2_3_8 : ¬ IsPowerful (factSum {1, 2, 3, 8}) := by
  have hd : 4481 ^ 1 ∣ factSum {1, 2, 3, 8} ∧ ¬ 4481 ^ 2 ∣ factSum {1, 2, 3, 8} := by
    rw [npf_1_2_3_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4481) (npf_1_2_3_8_prime) hfac

/-- `factSum {4, 8} = 40344`, with `3` occurring exactly once. -/
theorem npf_4_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_8_val : factSum {4, 8} = 40344 := by decide
theorem npf_4_8 : ¬ IsPowerful (factSum {4, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 8} := by
    rw [npf_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_8_prime) hfac

/-- `factSum {1, 4, 8} = 40345`, with `5` occurring exactly once. -/
theorem npf_1_4_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_8_val : factSum {1, 4, 8} = 40345 := by decide
theorem npf_1_4_8 : ¬ IsPowerful (factSum {1, 4, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 8} := by
    rw [npf_1_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_8_prime) hfac

/-- `factSum {2, 4, 8} = 40346`, with `2` occurring exactly once. -/
theorem npf_2_4_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_8_val : factSum {2, 4, 8} = 40346 := by decide
theorem npf_2_4_8 : ¬ IsPowerful (factSum {2, 4, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 8} := by
    rw [npf_2_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_8_prime) hfac

/-- `factSum {1, 2, 4, 8} = 40347`, with `4483` occurring exactly once. -/
theorem npf_1_2_4_8_prime : (4483 : ℕ).Prime := by norm_num
theorem npf_1_2_4_8_val : factSum {1, 2, 4, 8} = 40347 := by decide
theorem npf_1_2_4_8 : ¬ IsPowerful (factSum {1, 2, 4, 8}) := by
  have hd : 4483 ^ 1 ∣ factSum {1, 2, 4, 8} ∧ ¬ 4483 ^ 2 ∣ factSum {1, 2, 4, 8} := by
    rw [npf_1_2_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4483) (npf_1_2_4_8_prime) hfac

/-- `factSum {3, 4, 8} = 40350`, with `2` occurring exactly once. -/
theorem npf_3_4_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_8_val : factSum {3, 4, 8} = 40350 := by decide
theorem npf_3_4_8 : ¬ IsPowerful (factSum {3, 4, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 8} := by
    rw [npf_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_8_prime) hfac

/-- `factSum {1, 3, 4, 8} = 40351`, with `40351` occurring exactly once. -/
theorem npf_1_3_4_8_prime : (40351 : ℕ).Prime := by norm_num
theorem npf_1_3_4_8_val : factSum {1, 3, 4, 8} = 40351 := by decide
theorem npf_1_3_4_8 : ¬ IsPowerful (factSum {1, 3, 4, 8}) := by
  have hd : 40351 ^ 1 ∣ factSum {1, 3, 4, 8} ∧ ¬ 40351 ^ 2 ∣ factSum {1, 3, 4, 8} := by
    rw [npf_1_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40351) (npf_1_3_4_8_prime) hfac

/-- `factSum {2, 3, 4, 8} = 40352`, with `13` occurring exactly once. -/
theorem npf_2_3_4_8_prime : (13 : ℕ).Prime := by norm_num
theorem npf_2_3_4_8_val : factSum {2, 3, 4, 8} = 40352 := by decide
theorem npf_2_3_4_8 : ¬ IsPowerful (factSum {2, 3, 4, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 4, 8} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 8} := by
    rw [npf_2_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npf_2_3_4_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 8} = 40353`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_8_val : factSum {1, 2, 3, 4, 8} = 40353 := by decide
theorem npf_1_2_3_4_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 8} := by
    rw [npf_1_2_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_8_prime) hfac

/-- `factSum {5, 8} = 40440`, with `3` occurring exactly once. -/
theorem npf_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_8_val : factSum {5, 8} = 40440 := by decide
theorem npf_5_8 : ¬ IsPowerful (factSum {5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 8} := by
    rw [npf_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_8_prime) hfac

/-- `factSum {1, 5, 8} = 40441`, with `37` occurring exactly once. -/
theorem npf_1_5_8_prime : (37 : ℕ).Prime := by norm_num
theorem npf_1_5_8_val : factSum {1, 5, 8} = 40441 := by decide
theorem npf_1_5_8 : ¬ IsPowerful (factSum {1, 5, 8}) := by
  have hd : 37 ^ 1 ∣ factSum {1, 5, 8} ∧ ¬ 37 ^ 2 ∣ factSum {1, 5, 8} := by
    rw [npf_1_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npf_1_5_8_prime) hfac

/-- `factSum {2, 5, 8} = 40442`, with `2` occurring exactly once. -/
theorem npf_2_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_8_val : factSum {2, 5, 8} = 40442 := by decide
theorem npf_2_5_8 : ¬ IsPowerful (factSum {2, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 8} := by
    rw [npf_2_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_8_prime) hfac

/-- `factSum {1, 2, 5, 8} = 40443`, with `3` occurring exactly once. -/
theorem npf_1_2_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_8_val : factSum {1, 2, 5, 8} = 40443 := by decide
theorem npf_1_2_5_8 : ¬ IsPowerful (factSum {1, 2, 5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 8} := by
    rw [npf_1_2_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_8_prime) hfac

/-- `factSum {3, 5, 8} = 40446`, with `2` occurring exactly once. -/
theorem npf_3_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_8_val : factSum {3, 5, 8} = 40446 := by decide
theorem npf_3_5_8 : ¬ IsPowerful (factSum {3, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 8} := by
    rw [npf_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_8_prime) hfac

/-- `factSum {1, 3, 5, 8} = 40447`, with `11` occurring exactly once. -/
theorem npf_1_3_5_8_prime : (11 : ℕ).Prime := by norm_num
theorem npf_1_3_5_8_val : factSum {1, 3, 5, 8} = 40447 := by decide
theorem npf_1_3_5_8 : ¬ IsPowerful (factSum {1, 3, 5, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 5, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 5, 8} := by
    rw [npf_1_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_1_3_5_8_prime) hfac

/-- `factSum {2, 3, 5, 8} = 40448`, with `79` occurring exactly once. -/
theorem npf_2_3_5_8_prime : (79 : ℕ).Prime := by norm_num
theorem npf_2_3_5_8_val : factSum {2, 3, 5, 8} = 40448 := by decide
theorem npf_2_3_5_8 : ¬ IsPowerful (factSum {2, 3, 5, 8}) := by
  have hd : 79 ^ 1 ∣ factSum {2, 3, 5, 8} ∧ ¬ 79 ^ 2 ∣ factSum {2, 3, 5, 8} := by
    rw [npf_2_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npf_2_3_5_8_prime) hfac

/-- `factSum {1, 2, 3, 5, 8} = 40449`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_8_val : factSum {1, 2, 3, 5, 8} = 40449 := by decide
theorem npf_1_2_3_5_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 8} := by
    rw [npf_1_2_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_8_prime) hfac

/-- `factSum {4, 5, 8} = 40464`, with `281` occurring exactly once. -/
theorem npf_4_5_8_prime : (281 : ℕ).Prime := by norm_num
theorem npf_4_5_8_val : factSum {4, 5, 8} = 40464 := by decide
theorem npf_4_5_8 : ¬ IsPowerful (factSum {4, 5, 8}) := by
  have hd : 281 ^ 1 ∣ factSum {4, 5, 8} ∧ ¬ 281 ^ 2 ∣ factSum {4, 5, 8} := by
    rw [npf_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 281) (npf_4_5_8_prime) hfac

/-- `factSum {1, 4, 5, 8} = 40465`, with `5` occurring exactly once. -/
theorem npf_1_4_5_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_8_val : factSum {1, 4, 5, 8} = 40465 := by decide
theorem npf_1_4_5_8 : ¬ IsPowerful (factSum {1, 4, 5, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 8} := by
    rw [npf_1_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_8_prime) hfac

/-- `factSum {2, 4, 5, 8} = 40466`, with `2` occurring exactly once. -/
theorem npf_2_4_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_8_val : factSum {2, 4, 5, 8} = 40466 := by decide
theorem npf_2_4_5_8 : ¬ IsPowerful (factSum {2, 4, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 8} := by
    rw [npf_2_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_8_prime) hfac

/-- `factSum {1, 2, 4, 5, 8} = 40467`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_8_val : factSum {1, 2, 4, 5, 8} = 40467 := by decide
theorem npf_1_2_4_5_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 8} := by
    rw [npf_1_2_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_8_prime) hfac

/-- `factSum {3, 4, 5, 8} = 40470`, with `2` occurring exactly once. -/
theorem npf_3_4_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_8_val : factSum {3, 4, 5, 8} = 40470 := by decide
theorem npf_3_4_5_8 : ¬ IsPowerful (factSum {3, 4, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 8} := by
    rw [npf_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_8_prime) hfac

/-- `factSum {1, 3, 4, 5, 8} = 40471`, with `40471` occurring exactly once. -/
theorem npf_1_3_4_5_8_prime : (40471 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_8_val : factSum {1, 3, 4, 5, 8} = 40471 := by decide
theorem npf_1_3_4_5_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 8}) := by
  have hd : 40471 ^ 1 ∣ factSum {1, 3, 4, 5, 8} ∧ ¬ 40471 ^ 2 ∣ factSum {1, 3, 4, 5, 8} := by
    rw [npf_1_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40471) (npf_1_3_4_5_8_prime) hfac

/-- `factSum {2, 3, 4, 5, 8} = 40472`, with `5059` occurring exactly once. -/
theorem npf_2_3_4_5_8_prime : (5059 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_8_val : factSum {2, 3, 4, 5, 8} = 40472 := by decide
theorem npf_2_3_4_5_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 8}) := by
  have hd : 5059 ^ 1 ∣ factSum {2, 3, 4, 5, 8} ∧ ¬ 5059 ^ 2 ∣ factSum {2, 3, 4, 5, 8} := by
    rw [npf_2_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5059) (npf_2_3_4_5_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 8} = 40473`, with `1499` occurring exactly once. -/
theorem npf_1_2_3_4_5_8_prime : (1499 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_8_val : factSum {1, 2, 3, 4, 5, 8} = 40473 := by decide
theorem npf_1_2_3_4_5_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 8}) := by
  have hd : 1499 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8} ∧ ¬ 1499 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8} := by
    rw [npf_1_2_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1499) (npf_1_2_3_4_5_8_prime) hfac

/-- `factSum {6, 8} = 41040`, with `5` occurring exactly once. -/
theorem npf_6_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_6_8_val : factSum {6, 8} = 41040 := by decide
theorem npf_6_8 : ¬ IsPowerful (factSum {6, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {6, 8} := by
    rw [npf_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_6_8_prime) hfac

/-- `factSum {1, 6, 8} = 41041`, with `7` occurring exactly once. -/
theorem npf_1_6_8_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_6_8_val : factSum {1, 6, 8} = 41041 := by decide
theorem npf_1_6_8 : ¬ IsPowerful (factSum {1, 6, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8} := by
    rw [npf_1_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_6_8_prime) hfac

/-- `factSum {2, 6, 8} = 41042`, with `2` occurring exactly once. -/
theorem npf_2_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_6_8_val : factSum {2, 6, 8} = 41042 := by decide
theorem npf_2_6_8 : ¬ IsPowerful (factSum {2, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 8} := by
    rw [npf_2_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_6_8_prime) hfac

/-- `factSum {1, 2, 6, 8} = 41043`, with `3` occurring exactly once. -/
theorem npf_1_2_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_6_8_val : factSum {1, 2, 6, 8} = 41043 := by decide
theorem npf_1_2_6_8 : ¬ IsPowerful (factSum {1, 2, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 8} := by
    rw [npf_1_2_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_6_8_prime) hfac

/-- `factSum {3, 6, 8} = 41046`, with `2` occurring exactly once. -/
theorem npf_3_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_6_8_val : factSum {3, 6, 8} = 41046 := by decide
theorem npf_3_6_8 : ¬ IsPowerful (factSum {3, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 8} := by
    rw [npf_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_6_8_prime) hfac

/-- `factSum {1, 3, 6, 8} = 41047`, with `41047` occurring exactly once. -/
theorem npf_1_3_6_8_prime : (41047 : ℕ).Prime := by norm_num
theorem npf_1_3_6_8_val : factSum {1, 3, 6, 8} = 41047 := by decide
theorem npf_1_3_6_8 : ¬ IsPowerful (factSum {1, 3, 6, 8}) := by
  have hd : 41047 ^ 1 ∣ factSum {1, 3, 6, 8} ∧ ¬ 41047 ^ 2 ∣ factSum {1, 3, 6, 8} := by
    rw [npf_1_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41047) (npf_1_3_6_8_prime) hfac

/-- `factSum {2, 3, 6, 8} = 41048`, with `7` occurring exactly once. -/
theorem npf_2_3_6_8_prime : (7 : ℕ).Prime := by norm_num
theorem npf_2_3_6_8_val : factSum {2, 3, 6, 8} = 41048 := by decide
theorem npf_2_3_6_8 : ¬ IsPowerful (factSum {2, 3, 6, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8} := by
    rw [npf_2_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_2_3_6_8_prime) hfac

/-- `factSum {1, 2, 3, 6, 8} = 41049`, with `4561` occurring exactly once. -/
theorem npf_1_2_3_6_8_prime : (4561 : ℕ).Prime := by norm_num
theorem npf_1_2_3_6_8_val : factSum {1, 2, 3, 6, 8} = 41049 := by decide
theorem npf_1_2_3_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 6, 8}) := by
  have hd : 4561 ^ 1 ∣ factSum {1, 2, 3, 6, 8} ∧ ¬ 4561 ^ 2 ∣ factSum {1, 2, 3, 6, 8} := by
    rw [npf_1_2_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4561) (npf_1_2_3_6_8_prime) hfac

/-- `factSum {4, 6, 8} = 41064`, with `3` occurring exactly once. -/
theorem npf_4_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_6_8_val : factSum {4, 6, 8} = 41064 := by decide
theorem npf_4_6_8 : ¬ IsPowerful (factSum {4, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 8} := by
    rw [npf_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_6_8_prime) hfac

/-- `factSum {1, 4, 6, 8} = 41065`, with `5` occurring exactly once. -/
theorem npf_1_4_6_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_6_8_val : factSum {1, 4, 6, 8} = 41065 := by decide
theorem npf_1_4_6_8 : ¬ IsPowerful (factSum {1, 4, 6, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 8} := by
    rw [npf_1_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_6_8_prime) hfac

/-- `factSum {2, 4, 6, 8} = 41066`, with `2` occurring exactly once. -/
theorem npf_2_4_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_6_8_val : factSum {2, 4, 6, 8} = 41066 := by decide
theorem npf_2_4_6_8 : ¬ IsPowerful (factSum {2, 4, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 8} := by
    rw [npf_2_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_6_8_prime) hfac

/-- `factSum {3, 4, 6, 8} = 41070`, with `2` occurring exactly once. -/
theorem npf_3_4_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_6_8_val : factSum {3, 4, 6, 8} = 41070 := by decide
theorem npf_3_4_6_8 : ¬ IsPowerful (factSum {3, 4, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 8} := by
    rw [npf_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_6_8_prime) hfac

/-- `factSum {1, 3, 4, 6, 8} = 41071`, with `67` occurring exactly once. -/
theorem npf_1_3_4_6_8_prime : (67 : ℕ).Prime := by norm_num
theorem npf_1_3_4_6_8_val : factSum {1, 3, 4, 6, 8} = 41071 := by decide
theorem npf_1_3_4_6_8 : ¬ IsPowerful (factSum {1, 3, 4, 6, 8}) := by
  have hd : 67 ^ 1 ∣ factSum {1, 3, 4, 6, 8} ∧ ¬ 67 ^ 2 ∣ factSum {1, 3, 4, 6, 8} := by
    rw [npf_1_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 67) (npf_1_3_4_6_8_prime) hfac

/-- `factSum {2, 3, 4, 6, 8} = 41072`, with `17` occurring exactly once. -/
theorem npf_2_3_4_6_8_prime : (17 : ℕ).Prime := by norm_num
theorem npf_2_3_4_6_8_val : factSum {2, 3, 4, 6, 8} = 41072 := by decide
theorem npf_2_3_4_6_8 : ¬ IsPowerful (factSum {2, 3, 4, 6, 8}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 4, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 6, 8} := by
    rw [npf_2_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npf_2_3_4_6_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 6, 8} = 41073`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_6_8_val : factSum {1, 2, 3, 4, 6, 8} = 41073 := by decide
theorem npf_1_2_3_4_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 8} := by
    rw [npf_1_2_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_6_8_prime) hfac

/-- `factSum {5, 6, 8} = 41160`, with `3` occurring exactly once. -/
theorem npf_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_6_8_val : factSum {5, 6, 8} = 41160 := by decide
theorem npf_5_6_8 : ¬ IsPowerful (factSum {5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 8} := by
    rw [npf_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_6_8_prime) hfac

/-- `factSum {1, 5, 6, 8} = 41161`, with `41161` occurring exactly once. -/
theorem npf_1_5_6_8_prime : (41161 : ℕ).Prime := by norm_num
theorem npf_1_5_6_8_val : factSum {1, 5, 6, 8} = 41161 := by decide
theorem npf_1_5_6_8 : ¬ IsPowerful (factSum {1, 5, 6, 8}) := by
  have hd : 41161 ^ 1 ∣ factSum {1, 5, 6, 8} ∧ ¬ 41161 ^ 2 ∣ factSum {1, 5, 6, 8} := by
    rw [npf_1_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41161) (npf_1_5_6_8_prime) hfac

/-- `factSum {2, 5, 6, 8} = 41162`, with `2` occurring exactly once. -/
theorem npf_2_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_6_8_val : factSum {2, 5, 6, 8} = 41162 := by decide
theorem npf_2_5_6_8 : ¬ IsPowerful (factSum {2, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 8} := by
    rw [npf_2_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_6_8_prime) hfac

/-- `factSum {1, 2, 5, 6, 8} = 41163`, with `3` occurring exactly once. -/
theorem npf_1_2_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_6_8_val : factSum {1, 2, 5, 6, 8} = 41163 := by decide
theorem npf_1_2_5_6_8 : ¬ IsPowerful (factSum {1, 2, 5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 8} := by
    rw [npf_1_2_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_6_8_prime) hfac

/-- `factSum {3, 5, 6, 8} = 41166`, with `2` occurring exactly once. -/
theorem npf_3_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_6_8_val : factSum {3, 5, 6, 8} = 41166 := by decide
theorem npf_3_5_6_8 : ¬ IsPowerful (factSum {3, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 8} := by
    rw [npf_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_6_8_prime) hfac

/-- `factSum {1, 3, 5, 6, 8} = 41167`, with `7` occurring exactly once. -/
theorem npf_1_3_5_6_8_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_3_5_6_8_val : factSum {1, 3, 5, 6, 8} = 41167 := by decide
theorem npf_1_3_5_6_8 : ¬ IsPowerful (factSum {1, 3, 5, 6, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8} := by
    rw [npf_1_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_3_5_6_8_prime) hfac

/-- `factSum {2, 3, 5, 6, 8} = 41168`, with `31` occurring exactly once. -/
theorem npf_2_3_5_6_8_prime : (31 : ℕ).Prime := by norm_num
theorem npf_2_3_5_6_8_val : factSum {2, 3, 5, 6, 8} = 41168 := by decide
theorem npf_2_3_5_6_8 : ¬ IsPowerful (factSum {2, 3, 5, 6, 8}) := by
  have hd : 31 ^ 1 ∣ factSum {2, 3, 5, 6, 8} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 6, 8} := by
    rw [npf_2_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npf_2_3_5_6_8_prime) hfac

/-- `factSum {1, 2, 3, 5, 6, 8} = 41169`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_6_8_val : factSum {1, 2, 3, 5, 6, 8} = 41169 := by decide
theorem npf_1_2_3_5_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 8} := by
    rw [npf_1_2_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_6_8_prime) hfac

/-- `factSum {4, 5, 6, 8} = 41184`, with `11` occurring exactly once. -/
theorem npf_4_5_6_8_prime : (11 : ℕ).Prime := by norm_num
theorem npf_4_5_6_8_val : factSum {4, 5, 6, 8} = 41184 := by decide
theorem npf_4_5_6_8 : ¬ IsPowerful (factSum {4, 5, 6, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {4, 5, 6, 8} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 6, 8} := by
    rw [npf_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_4_5_6_8_prime) hfac

/-- `factSum {1, 4, 5, 6, 8} = 41185`, with `5` occurring exactly once. -/
theorem npf_1_4_5_6_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_6_8_val : factSum {1, 4, 5, 6, 8} = 41185 := by decide
theorem npf_1_4_5_6_8 : ¬ IsPowerful (factSum {1, 4, 5, 6, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 8} := by
    rw [npf_1_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_6_8_prime) hfac

/-- `factSum {2, 4, 5, 6, 8} = 41186`, with `2` occurring exactly once. -/
theorem npf_2_4_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_6_8_val : factSum {2, 4, 5, 6, 8} = 41186 := by decide
theorem npf_2_4_5_6_8 : ¬ IsPowerful (factSum {2, 4, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 8} := by
    rw [npf_2_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_6_8_prime) hfac

/-- `factSum {1, 2, 4, 5, 6, 8} = 41187`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_6_8_val : factSum {1, 2, 4, 5, 6, 8} = 41187 := by decide
theorem npf_1_2_4_5_6_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 8} := by
    rw [npf_1_2_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_6_8_prime) hfac

/-- `factSum {3, 4, 5, 6, 8} = 41190`, with `2` occurring exactly once. -/
theorem npf_3_4_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_6_8_val : factSum {3, 4, 5, 6, 8} = 41190 := by decide
theorem npf_3_4_5_6_8 : ¬ IsPowerful (factSum {3, 4, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 8} := by
    rw [npf_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_6_8_prime) hfac

/-- `factSum {1, 3, 4, 5, 6, 8} = 41191`, with `17` occurring exactly once. -/
theorem npf_1_3_4_5_6_8_prime : (17 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_6_8_val : factSum {1, 3, 4, 5, 6, 8} = 41191 := by decide
theorem npf_1_3_4_5_6_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 8}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8} := by
    rw [npf_1_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npf_1_3_4_5_6_8_prime) hfac

/-- `factSum {2, 3, 4, 5, 6, 8} = 41192`, with `19` occurring exactly once. -/
theorem npf_2_3_4_5_6_8_prime : (19 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_6_8_val : factSum {2, 3, 4, 5, 6, 8} = 41192 := by decide
theorem npf_2_3_4_5_6_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 8}) := by
  have hd : 19 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8} := by
    rw [npf_2_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npf_2_3_4_5_6_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 6, 8} = 41193`, with `23` occurring exactly once. -/
theorem npf_1_2_3_4_5_6_8_prime : (23 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_6_8_val : factSum {1, 2, 3, 4, 5, 6, 8} = 41193 := by decide
theorem npf_1_2_3_4_5_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 8}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8} := by
    rw [npf_1_2_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npf_1_2_3_4_5_6_8_prime) hfac

/-- `factSum {7, 8} = 45360`, with `5` occurring exactly once. -/
theorem npf_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_7_8_val : factSum {7, 8} = 45360 := by decide
theorem npf_7_8 : ¬ IsPowerful (factSum {7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {7, 8} := by
    rw [npf_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_7_8_prime) hfac

/-- `factSum {1, 7, 8} = 45361`, with `45361` occurring exactly once. -/
theorem npf_1_7_8_prime : (45361 : ℕ).Prime := by norm_num
theorem npf_1_7_8_val : factSum {1, 7, 8} = 45361 := by decide
theorem npf_1_7_8 : ¬ IsPowerful (factSum {1, 7, 8}) := by
  have hd : 45361 ^ 1 ∣ factSum {1, 7, 8} ∧ ¬ 45361 ^ 2 ∣ factSum {1, 7, 8} := by
    rw [npf_1_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45361) (npf_1_7_8_prime) hfac

/-- `factSum {2, 7, 8} = 45362`, with `2` occurring exactly once. -/
theorem npf_2_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_7_8_val : factSum {2, 7, 8} = 45362 := by decide
theorem npf_2_7_8 : ¬ IsPowerful (factSum {2, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 8} := by
    rw [npf_2_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_7_8_prime) hfac

/-- `factSum {1, 2, 7, 8} = 45363`, with `3` occurring exactly once. -/
theorem npf_1_2_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_7_8_val : factSum {1, 2, 7, 8} = 45363 := by decide
theorem npf_1_2_7_8 : ¬ IsPowerful (factSum {1, 2, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 8} := by
    rw [npf_1_2_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_7_8_prime) hfac

/-- `factSum {3, 7, 8} = 45366`, with `2` occurring exactly once. -/
theorem npf_3_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_7_8_val : factSum {3, 7, 8} = 45366 := by decide
theorem npf_3_7_8 : ¬ IsPowerful (factSum {3, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 8} := by
    rw [npf_3_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_7_8_prime) hfac

/-- `factSum {1, 3, 7, 8} = 45367`, with `7` occurring exactly once. -/
theorem npf_1_3_7_8_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_3_7_8_val : factSum {1, 3, 7, 8} = 45367 := by decide
theorem npf_1_3_7_8 : ¬ IsPowerful (factSum {1, 3, 7, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8} := by
    rw [npf_1_3_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_3_7_8_prime) hfac

/-- `factSum {2, 3, 7, 8} = 45368`, with `53` occurring exactly once. -/
theorem npf_2_3_7_8_prime : (53 : ℕ).Prime := by norm_num
theorem npf_2_3_7_8_val : factSum {2, 3, 7, 8} = 45368 := by decide
theorem npf_2_3_7_8 : ¬ IsPowerful (factSum {2, 3, 7, 8}) := by
  have hd : 53 ^ 1 ∣ factSum {2, 3, 7, 8} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 7, 8} := by
    rw [npf_2_3_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 53) (npf_2_3_7_8_prime) hfac

/-- `factSum {4, 7, 8} = 45384`, with `3` occurring exactly once. -/
theorem npf_4_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_7_8_val : factSum {4, 7, 8} = 45384 := by decide
theorem npf_4_7_8 : ¬ IsPowerful (factSum {4, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 8} := by
    rw [npf_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_7_8_prime) hfac

/-- `factSum {1, 4, 7, 8} = 45385`, with `5` occurring exactly once. -/
theorem npf_1_4_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_7_8_val : factSum {1, 4, 7, 8} = 45385 := by decide
theorem npf_1_4_7_8 : ¬ IsPowerful (factSum {1, 4, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 8} := by
    rw [npf_1_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_7_8_prime) hfac

/-- `factSum {2, 4, 7, 8} = 45386`, with `2` occurring exactly once. -/
theorem npf_2_4_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_7_8_val : factSum {2, 4, 7, 8} = 45386 := by decide
theorem npf_2_4_7_8 : ¬ IsPowerful (factSum {2, 4, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 8} := by
    rw [npf_2_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_7_8_prime) hfac

/-- `factSum {3, 4, 7, 8} = 45390`, with `2` occurring exactly once. -/
theorem npf_3_4_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_7_8_val : factSum {3, 4, 7, 8} = 45390 := by decide
theorem npf_3_4_7_8 : ¬ IsPowerful (factSum {3, 4, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 8} := by
    rw [npf_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_7_8_prime) hfac

/-- `factSum {1, 3, 4, 7, 8} = 45391`, with `19` occurring exactly once. -/
theorem npf_1_3_4_7_8_prime : (19 : ℕ).Prime := by norm_num
theorem npf_1_3_4_7_8_val : factSum {1, 3, 4, 7, 8} = 45391 := by decide
theorem npf_1_3_4_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 7, 8}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 3, 4, 7, 8} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 4, 7, 8} := by
    rw [npf_1_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npf_1_3_4_7_8_prime) hfac

/-- `factSum {2, 3, 4, 7, 8} = 45392`, with `2837` occurring exactly once. -/
theorem npf_2_3_4_7_8_prime : (2837 : ℕ).Prime := by norm_num
theorem npf_2_3_4_7_8_val : factSum {2, 3, 4, 7, 8} = 45392 := by decide
theorem npf_2_3_4_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 7, 8}) := by
  have hd : 2837 ^ 1 ∣ factSum {2, 3, 4, 7, 8} ∧ ¬ 2837 ^ 2 ∣ factSum {2, 3, 4, 7, 8} := by
    rw [npf_2_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2837) (npf_2_3_4_7_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 7, 8} = 45393`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_7_8_val : factSum {1, 2, 3, 4, 7, 8} = 45393 := by decide
theorem npf_1_2_3_4_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 8} := by
    rw [npf_1_2_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_7_8_prime) hfac

/-- `factSum {5, 7, 8} = 45480`, with `3` occurring exactly once. -/
theorem npf_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_7_8_val : factSum {5, 7, 8} = 45480 := by decide
theorem npf_5_7_8 : ¬ IsPowerful (factSum {5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 8} := by
    rw [npf_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_7_8_prime) hfac

/-- `factSum {1, 5, 7, 8} = 45481`, with `45481` occurring exactly once. -/
theorem npf_1_5_7_8_prime : (45481 : ℕ).Prime := by norm_num
theorem npf_1_5_7_8_val : factSum {1, 5, 7, 8} = 45481 := by decide
theorem npf_1_5_7_8 : ¬ IsPowerful (factSum {1, 5, 7, 8}) := by
  have hd : 45481 ^ 1 ∣ factSum {1, 5, 7, 8} ∧ ¬ 45481 ^ 2 ∣ factSum {1, 5, 7, 8} := by
    rw [npf_1_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45481) (npf_1_5_7_8_prime) hfac

/-- `factSum {2, 5, 7, 8} = 45482`, with `2` occurring exactly once. -/
theorem npf_2_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_7_8_val : factSum {2, 5, 7, 8} = 45482 := by decide
theorem npf_2_5_7_8 : ¬ IsPowerful (factSum {2, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 8} := by
    rw [npf_2_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_7_8_prime) hfac

/-- `factSum {1, 2, 5, 7, 8} = 45483`, with `3` occurring exactly once. -/
theorem npf_1_2_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_7_8_val : factSum {1, 2, 5, 7, 8} = 45483 := by decide
theorem npf_1_2_5_7_8 : ¬ IsPowerful (factSum {1, 2, 5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 8} := by
    rw [npf_1_2_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_7_8_prime) hfac

/-- `factSum {3, 5, 7, 8} = 45486`, with `2` occurring exactly once. -/
theorem npf_3_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_7_8_val : factSum {3, 5, 7, 8} = 45486 := by decide
theorem npf_3_5_7_8 : ¬ IsPowerful (factSum {3, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 8} := by
    rw [npf_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_7_8_prime) hfac

/-- `factSum {1, 3, 5, 7, 8} = 45487`, with `13` occurring exactly once. -/
theorem npf_1_3_5_7_8_prime : (13 : ℕ).Prime := by norm_num
theorem npf_1_3_5_7_8_val : factSum {1, 3, 5, 7, 8} = 45487 := by decide
theorem npf_1_3_5_7_8 : ¬ IsPowerful (factSum {1, 3, 5, 7, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 5, 7, 8} := by
    rw [npf_1_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npf_1_3_5_7_8_prime) hfac

/-- `factSum {2, 3, 5, 7, 8} = 45488`, with `2843` occurring exactly once. -/
theorem npf_2_3_5_7_8_prime : (2843 : ℕ).Prime := by norm_num
theorem npf_2_3_5_7_8_val : factSum {2, 3, 5, 7, 8} = 45488 := by decide
theorem npf_2_3_5_7_8 : ¬ IsPowerful (factSum {2, 3, 5, 7, 8}) := by
  have hd : 2843 ^ 1 ∣ factSum {2, 3, 5, 7, 8} ∧ ¬ 2843 ^ 2 ∣ factSum {2, 3, 5, 7, 8} := by
    rw [npf_2_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2843) (npf_2_3_5_7_8_prime) hfac

/-- `factSum {1, 2, 3, 5, 7, 8} = 45489`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_7_8_val : factSum {1, 2, 3, 5, 7, 8} = 45489 := by decide
theorem npf_1_2_3_5_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 8} := by
    rw [npf_1_2_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_7_8_prime) hfac

/-- `factSum {4, 5, 7, 8} = 45504`, with `79` occurring exactly once. -/
theorem npf_4_5_7_8_prime : (79 : ℕ).Prime := by norm_num
theorem npf_4_5_7_8_val : factSum {4, 5, 7, 8} = 45504 := by decide
theorem npf_4_5_7_8 : ¬ IsPowerful (factSum {4, 5, 7, 8}) := by
  have hd : 79 ^ 1 ∣ factSum {4, 5, 7, 8} ∧ ¬ 79 ^ 2 ∣ factSum {4, 5, 7, 8} := by
    rw [npf_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npf_4_5_7_8_prime) hfac

/-- `factSum {1, 4, 5, 7, 8} = 45505`, with `5` occurring exactly once. -/
theorem npf_1_4_5_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_5_7_8_val : factSum {1, 4, 5, 7, 8} = 45505 := by decide
theorem npf_1_4_5_7_8 : ¬ IsPowerful (factSum {1, 4, 5, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 8} := by
    rw [npf_1_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_5_7_8_prime) hfac

/-- `factSum {2, 4, 5, 7, 8} = 45506`, with `2` occurring exactly once. -/
theorem npf_2_4_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_7_8_val : factSum {2, 4, 5, 7, 8} = 45506 := by decide
theorem npf_2_4_5_7_8 : ¬ IsPowerful (factSum {2, 4, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 8} := by
    rw [npf_2_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_7_8_prime) hfac

/-- `factSum {1, 2, 4, 5, 7, 8} = 45507`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_7_8_val : factSum {1, 2, 4, 5, 7, 8} = 45507 := by decide
theorem npf_1_2_4_5_7_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 8} := by
    rw [npf_1_2_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_7_8_prime) hfac

/-- `factSum {3, 4, 5, 7, 8} = 45510`, with `2` occurring exactly once. -/
theorem npf_3_4_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_7_8_val : factSum {3, 4, 5, 7, 8} = 45510 := by decide
theorem npf_3_4_5_7_8 : ¬ IsPowerful (factSum {3, 4, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 8} := by
    rw [npf_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_7_8_prime) hfac

/-- `factSum {1, 3, 4, 5, 7, 8} = 45511`, with `71` occurring exactly once. -/
theorem npf_1_3_4_5_7_8_prime : (71 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_7_8_val : factSum {1, 3, 4, 5, 7, 8} = 45511 := by decide
theorem npf_1_3_4_5_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 8}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8} := by
    rw [npf_1_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npf_1_3_4_5_7_8_prime) hfac

/-- `factSum {2, 3, 4, 5, 7, 8} = 45512`, with `5689` occurring exactly once. -/
theorem npf_2_3_4_5_7_8_prime : (5689 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_7_8_val : factSum {2, 3, 4, 5, 7, 8} = 45512 := by decide
theorem npf_2_3_4_5_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 8}) := by
  have hd : 5689 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8} ∧ ¬ 5689 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8} := by
    rw [npf_2_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5689) (npf_2_3_4_5_7_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 7, 8} = 45513`, with `13` occurring exactly once. -/
theorem npf_1_2_3_4_5_7_8_prime : (13 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_7_8_val : factSum {1, 2, 3, 4, 5, 7, 8} = 45513 := by decide
theorem npf_1_2_3_4_5_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8} := by
    rw [npf_1_2_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npf_1_2_3_4_5_7_8_prime) hfac

/-- `factSum {6, 7, 8} = 46080`, with `5` occurring exactly once. -/
theorem npf_6_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_6_7_8_val : factSum {6, 7, 8} = 46080 := by decide
theorem npf_6_7_8 : ¬ IsPowerful (factSum {6, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 8} := by
    rw [npf_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_6_7_8_prime) hfac

/-- `factSum {1, 6, 7, 8} = 46081`, with `7` occurring exactly once. -/
theorem npf_1_6_7_8_prime : (7 : ℕ).Prime := by norm_num
theorem npf_1_6_7_8_val : factSum {1, 6, 7, 8} = 46081 := by decide
theorem npf_1_6_7_8 : ¬ IsPowerful (factSum {1, 6, 7, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8} := by
    rw [npf_1_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_1_6_7_8_prime) hfac

/-- `factSum {2, 6, 7, 8} = 46082`, with `2` occurring exactly once. -/
theorem npf_2_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_6_7_8_val : factSum {2, 6, 7, 8} = 46082 := by decide
theorem npf_2_6_7_8 : ¬ IsPowerful (factSum {2, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 8} := by
    rw [npf_2_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_6_7_8_prime) hfac

/-- `factSum {1, 2, 6, 7, 8} = 46083`, with `3` occurring exactly once. -/
theorem npf_1_2_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_6_7_8_val : factSum {1, 2, 6, 7, 8} = 46083 := by decide
theorem npf_1_2_6_7_8 : ¬ IsPowerful (factSum {1, 2, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 8} := by
    rw [npf_1_2_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_6_7_8_prime) hfac

/-- `factSum {3, 6, 7, 8} = 46086`, with `2` occurring exactly once. -/
theorem npf_3_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_6_7_8_val : factSum {3, 6, 7, 8} = 46086 := by decide
theorem npf_3_6_7_8 : ¬ IsPowerful (factSum {3, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 8} := by
    rw [npf_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_6_7_8_prime) hfac

/-- `factSum {1, 3, 6, 7, 8} = 46087`, with `17` occurring exactly once. -/
theorem npf_1_3_6_7_8_prime : (17 : ℕ).Prime := by norm_num
theorem npf_1_3_6_7_8_val : factSum {1, 3, 6, 7, 8} = 46087 := by decide
theorem npf_1_3_6_7_8 : ¬ IsPowerful (factSum {1, 3, 6, 7, 8}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 6, 7, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 6, 7, 8} := by
    rw [npf_1_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npf_1_3_6_7_8_prime) hfac

/-- `factSum {2, 3, 6, 7, 8} = 46088`, with `7` occurring exactly once. -/
theorem npf_2_3_6_7_8_prime : (7 : ℕ).Prime := by norm_num
theorem npf_2_3_6_7_8_val : factSum {2, 3, 6, 7, 8} = 46088 := by decide
theorem npf_2_3_6_7_8 : ¬ IsPowerful (factSum {2, 3, 6, 7, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8} := by
    rw [npf_2_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npf_2_3_6_7_8_prime) hfac

/-- `factSum {1, 2, 3, 6, 7, 8} = 46089`, with `569` occurring exactly once. -/
theorem npf_1_2_3_6_7_8_prime : (569 : ℕ).Prime := by norm_num
theorem npf_1_2_3_6_7_8_val : factSum {1, 2, 3, 6, 7, 8} = 46089 := by decide
theorem npf_1_2_3_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 8}) := by
  have hd : 569 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8} ∧ ¬ 569 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8} := by
    rw [npf_1_2_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 569) (npf_1_2_3_6_7_8_prime) hfac

/-- `factSum {4, 6, 7, 8} = 46104`, with `3` occurring exactly once. -/
theorem npf_4_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_4_6_7_8_val : factSum {4, 6, 7, 8} = 46104 := by decide
theorem npf_4_6_7_8 : ¬ IsPowerful (factSum {4, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 8} := by
    rw [npf_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_4_6_7_8_prime) hfac

/-- `factSum {1, 4, 6, 7, 8} = 46105`, with `5` occurring exactly once. -/
theorem npf_1_4_6_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npf_1_4_6_7_8_val : factSum {1, 4, 6, 7, 8} = 46105 := by decide
theorem npf_1_4_6_7_8 : ¬ IsPowerful (factSum {1, 4, 6, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 8} := by
    rw [npf_1_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npf_1_4_6_7_8_prime) hfac

/-- `factSum {2, 4, 6, 7, 8} = 46106`, with `2` occurring exactly once. -/
theorem npf_2_4_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_6_7_8_val : factSum {2, 4, 6, 7, 8} = 46106 := by decide
theorem npf_2_4_6_7_8 : ¬ IsPowerful (factSum {2, 4, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 8} := by
    rw [npf_2_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_6_7_8_prime) hfac

/-- `factSum {1, 2, 4, 6, 7, 8} = 46107`, with `47` occurring exactly once. -/
theorem npf_1_2_4_6_7_8_prime : (47 : ℕ).Prime := by norm_num
theorem npf_1_2_4_6_7_8_val : factSum {1, 2, 4, 6, 7, 8} = 46107 := by decide
theorem npf_1_2_4_6_7_8 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 8}) := by
  have hd : 47 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8} := by
    rw [npf_1_2_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npf_1_2_4_6_7_8_prime) hfac

/-- `factSum {3, 4, 6, 7, 8} = 46110`, with `2` occurring exactly once. -/
theorem npf_3_4_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_6_7_8_val : factSum {3, 4, 6, 7, 8} = 46110 := by decide
theorem npf_3_4_6_7_8 : ¬ IsPowerful (factSum {3, 4, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 8} := by
    rw [npf_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_6_7_8_prime) hfac

/-- `factSum {1, 3, 4, 6, 7, 8} = 46111`, with `13` occurring exactly once. -/
theorem npf_1_3_4_6_7_8_prime : (13 : ℕ).Prime := by norm_num
theorem npf_1_3_4_6_7_8_val : factSum {1, 3, 4, 6, 7, 8} = 46111 := by decide
theorem npf_1_3_4_6_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8} := by
    rw [npf_1_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npf_1_3_4_6_7_8_prime) hfac

/-- `factSum {2, 3, 4, 6, 7, 8} = 46112`, with `11` occurring exactly once. -/
theorem npf_2_3_4_6_7_8_prime : (11 : ℕ).Prime := by norm_num
theorem npf_2_3_4_6_7_8_val : factSum {2, 3, 4, 6, 7, 8} = 46112 := by decide
theorem npf_2_3_4_6_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8} := by
    rw [npf_2_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_2_3_4_6_7_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 6, 7, 8} = 46113`, with `3` occurring exactly once. -/
theorem npf_1_2_3_4_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_6_7_8_val : factSum {1, 2, 3, 4, 6, 7, 8} = 46113 := by decide
theorem npf_1_2_3_4_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 8} := by
    rw [npf_1_2_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_4_6_7_8_prime) hfac

/-- `factSum {5, 6, 7, 8} = 46200`, with `3` occurring exactly once. -/
theorem npf_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_5_6_7_8_val : factSum {5, 6, 7, 8} = 46200 := by decide
theorem npf_5_6_7_8 : ¬ IsPowerful (factSum {5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 8} := by
    rw [npf_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_5_6_7_8_prime) hfac

/-- `factSum {1, 5, 6, 7, 8} = 46201`, with `47` occurring exactly once. -/
theorem npf_1_5_6_7_8_prime : (47 : ℕ).Prime := by norm_num
theorem npf_1_5_6_7_8_val : factSum {1, 5, 6, 7, 8} = 46201 := by decide
theorem npf_1_5_6_7_8 : ¬ IsPowerful (factSum {1, 5, 6, 7, 8}) := by
  have hd : 47 ^ 1 ∣ factSum {1, 5, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 5, 6, 7, 8} := by
    rw [npf_1_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npf_1_5_6_7_8_prime) hfac

/-- `factSum {2, 5, 6, 7, 8} = 46202`, with `2` occurring exactly once. -/
theorem npf_2_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_5_6_7_8_val : factSum {2, 5, 6, 7, 8} = 46202 := by decide
theorem npf_2_5_6_7_8 : ¬ IsPowerful (factSum {2, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 8} := by
    rw [npf_2_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_5_6_7_8_prime) hfac

/-- `factSum {1, 2, 5, 6, 7, 8} = 46203`, with `3` occurring exactly once. -/
theorem npf_1_2_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_5_6_7_8_val : factSum {1, 2, 5, 6, 7, 8} = 46203 := by decide
theorem npf_1_2_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 8} := by
    rw [npf_1_2_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_5_6_7_8_prime) hfac

/-- `factSum {3, 5, 6, 7, 8} = 46206`, with `2` occurring exactly once. -/
theorem npf_3_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_5_6_7_8_val : factSum {3, 5, 6, 7, 8} = 46206 := by decide
theorem npf_3_5_6_7_8 : ¬ IsPowerful (factSum {3, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 8} := by
    rw [npf_3_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_5_6_7_8_prime) hfac

/-- `factSum {1, 3, 5, 6, 7, 8} = 46207`, with `23` occurring exactly once. -/
theorem npf_1_3_5_6_7_8_prime : (23 : ℕ).Prime := by norm_num
theorem npf_1_3_5_6_7_8_val : factSum {1, 3, 5, 6, 7, 8} = 46207 := by decide
theorem npf_1_3_5_6_7_8 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 8}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8} := by
    rw [npf_1_3_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npf_1_3_5_6_7_8_prime) hfac

/-- `factSum {1, 2, 3, 5, 6, 7, 8} = 46209`, with `3` occurring exactly once. -/
theorem npf_1_2_3_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_3_5_6_7_8_val : factSum {1, 2, 3, 5, 6, 7, 8} = 46209 := by decide
theorem npf_1_2_3_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 8} := by
    rw [npf_1_2_3_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_3_5_6_7_8_prime) hfac

/-- `factSum {4, 5, 6, 7, 8} = 46224`, with `107` occurring exactly once. -/
theorem npf_4_5_6_7_8_prime : (107 : ℕ).Prime := by norm_num
theorem npf_4_5_6_7_8_val : factSum {4, 5, 6, 7, 8} = 46224 := by decide
theorem npf_4_5_6_7_8 : ¬ IsPowerful (factSum {4, 5, 6, 7, 8}) := by
  have hd : 107 ^ 1 ∣ factSum {4, 5, 6, 7, 8} ∧ ¬ 107 ^ 2 ∣ factSum {4, 5, 6, 7, 8} := by
    rw [npf_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 107) (npf_4_5_6_7_8_prime) hfac

/-- `factSum {2, 4, 5, 6, 7, 8} = 46226`, with `2` occurring exactly once. -/
theorem npf_2_4_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_2_4_5_6_7_8_val : factSum {2, 4, 5, 6, 7, 8} = 46226 := by decide
theorem npf_2_4_5_6_7_8 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 8} := by
    rw [npf_2_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_2_4_5_6_7_8_prime) hfac

/-- `factSum {1, 2, 4, 5, 6, 7, 8} = 46227`, with `3` occurring exactly once. -/
theorem npf_1_2_4_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npf_1_2_4_5_6_7_8_val : factSum {1, 2, 4, 5, 6, 7, 8} = 46227 := by decide
theorem npf_1_2_4_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 8} := by
    rw [npf_1_2_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npf_1_2_4_5_6_7_8_prime) hfac

/-- `factSum {3, 4, 5, 6, 7, 8} = 46230`, with `2` occurring exactly once. -/
theorem npf_3_4_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npf_3_4_5_6_7_8_val : factSum {3, 4, 5, 6, 7, 8} = 46230 := by decide
theorem npf_3_4_5_6_7_8 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 8} := by
    rw [npf_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npf_3_4_5_6_7_8_prime) hfac

/-- `factSum {1, 3, 4, 5, 6, 7, 8} = 46231`, with `83` occurring exactly once. -/
theorem npf_1_3_4_5_6_7_8_prime : (83 : ℕ).Prime := by norm_num
theorem npf_1_3_4_5_6_7_8_val : factSum {1, 3, 4, 5, 6, 7, 8} = 46231 := by decide
theorem npf_1_3_4_5_6_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 8}) := by
  have hd : 83 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8} ∧ ¬ 83 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8} := by
    rw [npf_1_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 83) (npf_1_3_4_5_6_7_8_prime) hfac

/-- `factSum {2, 3, 4, 5, 6, 7, 8} = 46232`, with `5779` occurring exactly once. -/
theorem npf_2_3_4_5_6_7_8_prime : (5779 : ℕ).Prime := by norm_num
theorem npf_2_3_4_5_6_7_8_val : factSum {2, 3, 4, 5, 6, 7, 8} = 46232 := by decide
theorem npf_2_3_4_5_6_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 8}) := by
  have hd : 5779 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8} ∧ ¬ 5779 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8} := by
    rw [npf_2_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_2_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5779) (npf_2_3_4_5_6_7_8_prime) hfac

/-- `factSum {1, 2, 3, 4, 5, 6, 7, 8} = 46233`, with `11` occurring exactly once. -/
theorem npf_1_2_3_4_5_6_7_8_prime : (11 : ℕ).Prime := by norm_num
theorem npf_1_2_3_4_5_6_7_8_val : factSum {1, 2, 3, 4, 5, 6, 7, 8} = 46233 := by decide
theorem npf_1_2_3_4_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} := by
    rw [npf_1_2_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npf_1_2_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npf_1_2_3_4_5_6_7_8_prime) hfac

/-- **The 235 excluded subsets.** -/
def excluded8 : Finset (Finset ℕ) :=
  {{1, 2},
   {1, 2, 3, 4},
   {1, 2, 3, 4, 5},
   {1, 2, 3, 4, 5, 6},
   {1, 2, 3, 4, 5, 6, 7},
   {1, 2, 3, 4, 5, 6, 7, 8},
   {1, 2, 3, 4, 5, 6, 8},
   {1, 2, 3, 4, 5, 7},
   {1, 2, 3, 4, 5, 7, 8},
   {1, 2, 3, 4, 5, 8},
   {1, 2, 3, 4, 6},
   {1, 2, 3, 4, 6, 7},
   {1, 2, 3, 4, 6, 7, 8},
   {1, 2, 3, 4, 6, 8},
   {1, 2, 3, 4, 7},
   {1, 2, 3, 4, 7, 8},
   {1, 2, 3, 4, 8},
   {1, 2, 3, 5},
   {1, 2, 3, 5, 6},
   {1, 2, 3, 5, 6, 7},
   {1, 2, 3, 5, 6, 7, 8},
   {1, 2, 3, 5, 6, 8},
   {1, 2, 3, 5, 7},
   {1, 2, 3, 5, 7, 8},
   {1, 2, 3, 5, 8},
   {1, 2, 3, 6, 7},
   {1, 2, 3, 6, 7, 8},
   {1, 2, 3, 6, 8},
   {1, 2, 3, 7},
   {1, 2, 3, 8},
   {1, 2, 4, 5},
   {1, 2, 4, 5, 6},
   {1, 2, 4, 5, 6, 7},
   {1, 2, 4, 5, 6, 7, 8},
   {1, 2, 4, 5, 6, 8},
   {1, 2, 4, 5, 7},
   {1, 2, 4, 5, 7, 8},
   {1, 2, 4, 5, 8},
   {1, 2, 4, 6},
   {1, 2, 4, 6, 7},
   {1, 2, 4, 6, 7, 8},
   {1, 2, 4, 7},
   {1, 2, 4, 8},
   {1, 2, 5},
   {1, 2, 5, 6},
   {1, 2, 5, 6, 7},
   {1, 2, 5, 6, 7, 8},
   {1, 2, 5, 6, 8},
   {1, 2, 5, 7},
   {1, 2, 5, 7, 8},
   {1, 2, 5, 8},
   {1, 2, 6},
   {1, 2, 6, 7},
   {1, 2, 6, 7, 8},
   {1, 2, 6, 8},
   {1, 2, 7},
   {1, 2, 7, 8},
   {1, 2, 8},
   {1, 3},
   {1, 3, 4},
   {1, 3, 4, 5},
   {1, 3, 4, 5, 6},
   {1, 3, 4, 5, 6, 7},
   {1, 3, 4, 5, 6, 7, 8},
   {1, 3, 4, 5, 6, 8},
   {1, 3, 4, 5, 7},
   {1, 3, 4, 5, 7, 8},
   {1, 3, 4, 5, 8},
   {1, 3, 4, 6},
   {1, 3, 4, 6, 7},
   {1, 3, 4, 6, 7, 8},
   {1, 3, 4, 6, 8},
   {1, 3, 4, 7},
   {1, 3, 4, 7, 8},
   {1, 3, 4, 8},
   {1, 3, 5},
   {1, 3, 5, 6},
   {1, 3, 5, 6, 7},
   {1, 3, 5, 6, 7, 8},
   {1, 3, 5, 6, 8},
   {1, 3, 5, 7},
   {1, 3, 5, 7, 8},
   {1, 3, 5, 8},
   {1, 3, 6},
   {1, 3, 6, 7},
   {1, 3, 6, 7, 8},
   {1, 3, 6, 8},
   {1, 3, 7},
   {1, 3, 7, 8},
   {1, 3, 8},
   {1, 4, 5},
   {1, 4, 5, 6},
   {1, 4, 5, 6, 7},
   {1, 4, 5, 6, 8},
   {1, 4, 5, 7},
   {1, 4, 5, 7, 8},
   {1, 4, 5, 8},
   {1, 4, 6},
   {1, 4, 6, 7},
   {1, 4, 6, 7, 8},
   {1, 4, 6, 8},
   {1, 4, 7},
   {1, 4, 7, 8},
   {1, 4, 8},
   {1, 5, 6, 7},
   {1, 5, 6, 7, 8},
   {1, 5, 6, 8},
   {1, 5, 7},
   {1, 5, 7, 8},
   {1, 5, 8},
   {1, 6},
   {1, 6, 7},
   {1, 6, 7, 8},
   {1, 6, 8},
   {1, 7, 8},
   {1, 8},
   {2},
   {2, 3, 4, 5},
   {2, 3, 4, 5, 6},
   {2, 3, 4, 5, 6, 7},
   {2, 3, 4, 5, 6, 7, 8},
   {2, 3, 4, 5, 6, 8},
   {2, 3, 4, 5, 7},
   {2, 3, 4, 5, 7, 8},
   {2, 3, 4, 5, 8},
   {2, 3, 4, 6},
   {2, 3, 4, 6, 7},
   {2, 3, 4, 6, 7, 8},
   {2, 3, 4, 6, 8},
   {2, 3, 4, 7},
   {2, 3, 4, 7, 8},
   {2, 3, 4, 8},
   {2, 3, 5, 6},
   {2, 3, 5, 6, 7},
   {2, 3, 5, 6, 8},
   {2, 3, 5, 7},
   {2, 3, 5, 7, 8},
   {2, 3, 5, 8},
   {2, 3, 6},
   {2, 3, 6, 7},
   {2, 3, 6, 7, 8},
   {2, 3, 6, 8},
   {2, 3, 7},
   {2, 3, 7, 8},
   {2, 4},
   {2, 4, 5},
   {2, 4, 5, 6},
   {2, 4, 5, 6, 7},
   {2, 4, 5, 6, 7, 8},
   {2, 4, 5, 6, 8},
   {2, 4, 5, 7},
   {2, 4, 5, 7, 8},
   {2, 4, 5, 8},
   {2, 4, 6},
   {2, 4, 6, 7},
   {2, 4, 6, 7, 8},
   {2, 4, 6, 8},
   {2, 4, 7},
   {2, 4, 7, 8},
   {2, 4, 8},
   {2, 5},
   {2, 5, 6},
   {2, 5, 6, 7},
   {2, 5, 6, 7, 8},
   {2, 5, 6, 8},
   {2, 5, 7},
   {2, 5, 7, 8},
   {2, 5, 8},
   {2, 6},
   {2, 6, 7},
   {2, 6, 7, 8},
   {2, 6, 8},
   {2, 7},
   {2, 7, 8},
   {2, 8},
   {3},
   {3, 4},
   {3, 4, 5},
   {3, 4, 5, 6},
   {3, 4, 5, 6, 7},
   {3, 4, 5, 6, 7, 8},
   {3, 4, 5, 6, 8},
   {3, 4, 5, 7},
   {3, 4, 5, 7, 8},
   {3, 4, 5, 8},
   {3, 4, 6},
   {3, 4, 6, 7},
   {3, 4, 6, 7, 8},
   {3, 4, 6, 8},
   {3, 4, 7},
   {3, 4, 7, 8},
   {3, 4, 8},
   {3, 5},
   {3, 5, 6},
   {3, 5, 6, 7},
   {3, 5, 6, 7, 8},
   {3, 5, 6, 8},
   {3, 5, 7},
   {3, 5, 7, 8},
   {3, 5, 8},
   {3, 6},
   {3, 6, 7},
   {3, 6, 7, 8},
   {3, 6, 8},
   {3, 7},
   {3, 7, 8},
   {3, 8},
   {4},
   {4, 5, 6, 7},
   {4, 5, 6, 7, 8},
   {4, 5, 6, 8},
   {4, 5, 7, 8},
   {4, 5, 8},
   {4, 6},
   {4, 6, 7},
   {4, 6, 7, 8},
   {4, 6, 8},
   {4, 7},
   {4, 7, 8},
   {4, 8},
   {5},
   {5, 6},
   {5, 6, 7},
   {5, 6, 7, 8},
   {5, 6, 8},
   {5, 7},
   {5, 7, 8},
   {5, 8},
   {6},
   {6, 7},
   {6, 7, 8},
   {6, 8},
   {7},
   {7, 8},
   {8}}

theorem excluded8_card : excluded8.card = 235 := by decide

/-- Every excluded subset fails powerfulness. -/
theorem not_powerful_of_mem_excluded8 :
    ∀ S ∈ excluded8, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded8, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npf_1_2
  · subst h; exact npf_1_2_3_4
  · subst h; exact npf_1_2_3_4_5
  · subst h; exact npf_1_2_3_4_5_6
  · subst h; exact npf_1_2_3_4_5_6_7
  · subst h; exact npf_1_2_3_4_5_6_7_8
  · subst h; exact npf_1_2_3_4_5_6_8
  · subst h; exact npf_1_2_3_4_5_7
  · subst h; exact npf_1_2_3_4_5_7_8
  · subst h; exact npf_1_2_3_4_5_8
  · subst h; exact npf_1_2_3_4_6
  · subst h; exact npf_1_2_3_4_6_7
  · subst h; exact npf_1_2_3_4_6_7_8
  · subst h; exact npf_1_2_3_4_6_8
  · subst h; exact npf_1_2_3_4_7
  · subst h; exact npf_1_2_3_4_7_8
  · subst h; exact npf_1_2_3_4_8
  · subst h; exact npf_1_2_3_5
  · subst h; exact npf_1_2_3_5_6
  · subst h; exact npf_1_2_3_5_6_7
  · subst h; exact npf_1_2_3_5_6_7_8
  · subst h; exact npf_1_2_3_5_6_8
  · subst h; exact npf_1_2_3_5_7
  · subst h; exact npf_1_2_3_5_7_8
  · subst h; exact npf_1_2_3_5_8
  · subst h; exact npf_1_2_3_6_7
  · subst h; exact npf_1_2_3_6_7_8
  · subst h; exact npf_1_2_3_6_8
  · subst h; exact npf_1_2_3_7
  · subst h; exact npf_1_2_3_8
  · subst h; exact npf_1_2_4_5
  · subst h; exact npf_1_2_4_5_6
  · subst h; exact npf_1_2_4_5_6_7
  · subst h; exact npf_1_2_4_5_6_7_8
  · subst h; exact npf_1_2_4_5_6_8
  · subst h; exact npf_1_2_4_5_7
  · subst h; exact npf_1_2_4_5_7_8
  · subst h; exact npf_1_2_4_5_8
  · subst h; exact npf_1_2_4_6
  · subst h; exact npf_1_2_4_6_7
  · subst h; exact npf_1_2_4_6_7_8
  · subst h; exact npf_1_2_4_7
  · subst h; exact npf_1_2_4_8
  · subst h; exact npf_1_2_5
  · subst h; exact npf_1_2_5_6
  · subst h; exact npf_1_2_5_6_7
  · subst h; exact npf_1_2_5_6_7_8
  · subst h; exact npf_1_2_5_6_8
  · subst h; exact npf_1_2_5_7
  · subst h; exact npf_1_2_5_7_8
  · subst h; exact npf_1_2_5_8
  · subst h; exact npf_1_2_6
  · subst h; exact npf_1_2_6_7
  · subst h; exact npf_1_2_6_7_8
  · subst h; exact npf_1_2_6_8
  · subst h; exact npf_1_2_7
  · subst h; exact npf_1_2_7_8
  · subst h; exact npf_1_2_8
  · subst h; exact npf_1_3
  · subst h; exact npf_1_3_4
  · subst h; exact npf_1_3_4_5
  · subst h; exact npf_1_3_4_5_6
  · subst h; exact npf_1_3_4_5_6_7
  · subst h; exact npf_1_3_4_5_6_7_8
  · subst h; exact npf_1_3_4_5_6_8
  · subst h; exact npf_1_3_4_5_7
  · subst h; exact npf_1_3_4_5_7_8
  · subst h; exact npf_1_3_4_5_8
  · subst h; exact npf_1_3_4_6
  · subst h; exact npf_1_3_4_6_7
  · subst h; exact npf_1_3_4_6_7_8
  · subst h; exact npf_1_3_4_6_8
  · subst h; exact npf_1_3_4_7
  · subst h; exact npf_1_3_4_7_8
  · subst h; exact npf_1_3_4_8
  · subst h; exact npf_1_3_5
  · subst h; exact npf_1_3_5_6
  · subst h; exact npf_1_3_5_6_7
  · subst h; exact npf_1_3_5_6_7_8
  · subst h; exact npf_1_3_5_6_8
  · subst h; exact npf_1_3_5_7
  · subst h; exact npf_1_3_5_7_8
  · subst h; exact npf_1_3_5_8
  · subst h; exact npf_1_3_6
  · subst h; exact npf_1_3_6_7
  · subst h; exact npf_1_3_6_7_8
  · subst h; exact npf_1_3_6_8
  · subst h; exact npf_1_3_7
  · subst h; exact npf_1_3_7_8
  · subst h; exact npf_1_3_8
  · subst h; exact npf_1_4_5
  · subst h; exact npf_1_4_5_6
  · subst h; exact npf_1_4_5_6_7
  · subst h; exact npf_1_4_5_6_8
  · subst h; exact npf_1_4_5_7
  · subst h; exact npf_1_4_5_7_8
  · subst h; exact npf_1_4_5_8
  · subst h; exact npf_1_4_6
  · subst h; exact npf_1_4_6_7
  · subst h; exact npf_1_4_6_7_8
  · subst h; exact npf_1_4_6_8
  · subst h; exact npf_1_4_7
  · subst h; exact npf_1_4_7_8
  · subst h; exact npf_1_4_8
  · subst h; exact npf_1_5_6_7
  · subst h; exact npf_1_5_6_7_8
  · subst h; exact npf_1_5_6_8
  · subst h; exact npf_1_5_7
  · subst h; exact npf_1_5_7_8
  · subst h; exact npf_1_5_8
  · subst h; exact npf_1_6
  · subst h; exact npf_1_6_7
  · subst h; exact npf_1_6_7_8
  · subst h; exact npf_1_6_8
  · subst h; exact npf_1_7_8
  · subst h; exact npf_1_8
  · subst h; exact npf_2
  · subst h; exact npf_2_3_4_5
  · subst h; exact npf_2_3_4_5_6
  · subst h; exact npf_2_3_4_5_6_7
  · subst h; exact npf_2_3_4_5_6_7_8
  · subst h; exact npf_2_3_4_5_6_8
  · subst h; exact npf_2_3_4_5_7
  · subst h; exact npf_2_3_4_5_7_8
  · subst h; exact npf_2_3_4_5_8
  · subst h; exact npf_2_3_4_6
  · subst h; exact npf_2_3_4_6_7
  · subst h; exact npf_2_3_4_6_7_8
  · subst h; exact npf_2_3_4_6_8
  · subst h; exact npf_2_3_4_7
  · subst h; exact npf_2_3_4_7_8
  · subst h; exact npf_2_3_4_8
  · subst h; exact npf_2_3_5_6
  · subst h; exact npf_2_3_5_6_7
  · subst h; exact npf_2_3_5_6_8
  · subst h; exact npf_2_3_5_7
  · subst h; exact npf_2_3_5_7_8
  · subst h; exact npf_2_3_5_8
  · subst h; exact npf_2_3_6
  · subst h; exact npf_2_3_6_7
  · subst h; exact npf_2_3_6_7_8
  · subst h; exact npf_2_3_6_8
  · subst h; exact npf_2_3_7
  · subst h; exact npf_2_3_7_8
  · subst h; exact npf_2_4
  · subst h; exact npf_2_4_5
  · subst h; exact npf_2_4_5_6
  · subst h; exact npf_2_4_5_6_7
  · subst h; exact npf_2_4_5_6_7_8
  · subst h; exact npf_2_4_5_6_8
  · subst h; exact npf_2_4_5_7
  · subst h; exact npf_2_4_5_7_8
  · subst h; exact npf_2_4_5_8
  · subst h; exact npf_2_4_6
  · subst h; exact npf_2_4_6_7
  · subst h; exact npf_2_4_6_7_8
  · subst h; exact npf_2_4_6_8
  · subst h; exact npf_2_4_7
  · subst h; exact npf_2_4_7_8
  · subst h; exact npf_2_4_8
  · subst h; exact npf_2_5
  · subst h; exact npf_2_5_6
  · subst h; exact npf_2_5_6_7
  · subst h; exact npf_2_5_6_7_8
  · subst h; exact npf_2_5_6_8
  · subst h; exact npf_2_5_7
  · subst h; exact npf_2_5_7_8
  · subst h; exact npf_2_5_8
  · subst h; exact npf_2_6
  · subst h; exact npf_2_6_7
  · subst h; exact npf_2_6_7_8
  · subst h; exact npf_2_6_8
  · subst h; exact npf_2_7
  · subst h; exact npf_2_7_8
  · subst h; exact npf_2_8
  · subst h; exact npf_3
  · subst h; exact npf_3_4
  · subst h; exact npf_3_4_5
  · subst h; exact npf_3_4_5_6
  · subst h; exact npf_3_4_5_6_7
  · subst h; exact npf_3_4_5_6_7_8
  · subst h; exact npf_3_4_5_6_8
  · subst h; exact npf_3_4_5_7
  · subst h; exact npf_3_4_5_7_8
  · subst h; exact npf_3_4_5_8
  · subst h; exact npf_3_4_6
  · subst h; exact npf_3_4_6_7
  · subst h; exact npf_3_4_6_7_8
  · subst h; exact npf_3_4_6_8
  · subst h; exact npf_3_4_7
  · subst h; exact npf_3_4_7_8
  · subst h; exact npf_3_4_8
  · subst h; exact npf_3_5
  · subst h; exact npf_3_5_6
  · subst h; exact npf_3_5_6_7
  · subst h; exact npf_3_5_6_7_8
  · subst h; exact npf_3_5_6_8
  · subst h; exact npf_3_5_7
  · subst h; exact npf_3_5_7_8
  · subst h; exact npf_3_5_8
  · subst h; exact npf_3_6
  · subst h; exact npf_3_6_7
  · subst h; exact npf_3_6_7_8
  · subst h; exact npf_3_6_8
  · subst h; exact npf_3_7
  · subst h; exact npf_3_7_8
  · subst h; exact npf_3_8
  · subst h; exact npf_4
  · subst h; exact npf_4_5_6_7
  · subst h; exact npf_4_5_6_7_8
  · subst h; exact npf_4_5_6_8
  · subst h; exact npf_4_5_7_8
  · subst h; exact npf_4_5_8
  · subst h; exact npf_4_6
  · subst h; exact npf_4_6_7
  · subst h; exact npf_4_6_7_8
  · subst h; exact npf_4_6_8
  · subst h; exact npf_4_7
  · subst h; exact npf_4_7_8
  · subst h; exact npf_4_8
  · subst h; exact npf_5
  · subst h; exact npf_5_6
  · subst h; exact npf_5_6_7
  · subst h; exact npf_5_6_7_8
  · subst h; exact npf_5_6_8
  · subst h; exact npf_5_7
  · subst h; exact npf_5_7_8
  · subst h; exact npf_5_8
  · subst h; exact npf_6
  · subst h; exact npf_6_7
  · subst h; exact npf_6_7_8
  · subst h; exact npf_6_8
  · subst h; exact npf_7
  · subst h; exact npf_7_8
  · subst h; exact npf_8

/-! ## The complete bidirectional classification -/

/-- The 255 nonempty subsets split into the twenty and the 235. -/
theorem sphere8_decomp :
    ((Finset.Icc 1 8).powerset.filter (fun T => decide T.Nonempty)) =
      powerfulSets8Full ∪ excluded8 := by
  decide

/-- **Forward direction**: powerfulness forces membership in the twenty. -/
theorem powerful_imp_mem_powerfulSets8Full :
    ∀ S ∈ (Finset.Icc 1 8).powerset, S.Nonempty →
      IsPowerful (factSum S) → S ∈ powerfulSets8Full := by
  intro S hS hne hp
  have hmem : S ∈ powerfulSets8Full ∪ excluded8 := by
    rw [← sphere8_decomp]
    exact Finset.mem_filter.mpr ⟨hS, by simpa using hne⟩
  rcases Finset.mem_union.mp hmem with h | h
  · exact h
  · exact absurd hp (not_powerful_of_mem_excluded8 S h)

/-- **The complete bidirectional classification at `8!`.** -/
theorem powerful_iff_mem_powerfulSets8Full (S : Finset ℕ)
    (hS : S ∈ (Finset.Icc 1 8).powerset) (hne : S.Nonempty) :
    IsPowerful (factSum S) ↔ S ∈ powerfulSets8Full :=
  ⟨powerful_imp_mem_powerfulSets8Full S hS hne,
   powerful_of_mem_powerfulSets8Full S⟩

end Erdos1108