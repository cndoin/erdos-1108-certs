import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.LockedExclusions
import Erdos1108Certs.Classification8

/-!
# Erdős #1108 — the complete powerful classification at `10!`

`Erdos1108Certs.PowerfulClosure10`

Over every nonempty `S ⊆ {1, …, 10}`:

> `factSum S` is powerful **iff** `S` is one of the twenty-three listed sets.

## Why the work is sharded

The classification has 23 positive cases and 1000 negative ones. Emitting a single lemma
with a 1000-way case split does not elaborate: the term is too large. Residue shards
`S.sum % 16 = k` carry about 64 cases each, so every lemma stays small and the sixteen
compose by one 16-way match.

Within a shard, `shard_k_split` is a purely combinatorial `decide` over the subset lists,
and `shard_k` turns it into the real statement using at most ~64 witness lemmas of the
form `p ^ 1 ∣ s ∧ ¬ p ^ 2 ∣ s`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

open Nat

namespace Erdos1108

open scoped BigOperators

/-- The twenty-three powerful subsets of `{1, …, 10}`. -/
def powerfulSets10Full : Finset (Finset ℕ) :=
  {{1},
   {1, 2, 3},
   {1, 2, 3, 6},
   {1, 2, 3, 6, 7, 8, 10},
   {1, 2, 3, 6, 9},
   {1, 2, 3, 7, 8},
   {1, 2, 4},
   {1, 2, 4, 6, 8},
   {1, 2, 4, 7, 8},
   {1, 4},
   {1, 4, 5, 6, 7, 8},
   {1, 4, 8, 9},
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

theorem powerfulSets10Full_card : powerfulSets10Full.card = 23 := by decide

/-! ## The twenty-three are powerful -/

theorem pwf_1_val : factSum {1} = 1 := by decide
theorem pwf_1 : IsPowerful (factSum {1}) := by
  rw [pwf_1_val]; exact powerful_one

theorem pwf_1_2_3_val : factSum {1, 2, 3} = 9 := by decide
theorem pwf_1_2_3 : IsPowerful (factSum {1, 2, 3}) := by
  rw [pwf_1_2_3_val]
  exact powerful_of_prime_pow (a := 3) (i := 2) (by norm_num) (by norm_num)

theorem pwf_1_2_3_6_val : factSum {1, 2, 3, 6} = 729 := by decide
theorem pwf_1_2_3_6 : IsPowerful (factSum {1, 2, 3, 6}) := by
  rw [pwf_1_2_3_6_val]
  exact powerful_of_prime_pow (a := 3) (i := 6) (by norm_num) (by norm_num)

theorem pwf_1_2_3_6_7_8_10_val : factSum {1, 2, 3, 6, 7, 8, 10} = 3674889 := by decide
theorem pwf_1_2_3_6_7_8_10 : IsPowerful (factSum {1, 2, 3, 6, 7, 8, 10}) := by
  rw [pwf_1_2_3_6_7_8_10_val]
  exact powerful_of_prime_pow_mul (a := 3) (b := 71) (i := 6) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_2_3_6_9_val : factSum {1, 2, 3, 6, 9} = 363609 := by decide
theorem pwf_1_2_3_6_9 : IsPowerful (factSum {1, 2, 3, 6, 9}) := by
  rw [pwf_1_2_3_6_9_val]
  exact powerful_of_prime_pow_mul (a := 3) (b := 67) (i := 4) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_2_3_7_8_val : factSum {1, 2, 3, 7, 8} = 45369 := by decide
theorem pwf_1_2_3_7_8 : IsPowerful (factSum {1, 2, 3, 7, 8}) := by
  rw [pwf_1_2_3_7_8_val]
  exact powerful_of_prime_pow_mul (a := 3) (b := 71) (i := 2) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_2_4_val : factSum {1, 2, 4} = 27 := by decide
theorem pwf_1_2_4 : IsPowerful (factSum {1, 2, 4}) := by
  rw [pwf_1_2_4_val]
  exact powerful_of_prime_pow (a := 3) (i := 3) (by norm_num) (by norm_num)

theorem pwf_1_2_4_6_8_val : factSum {1, 2, 4, 6, 8} = 41067 := by decide
theorem pwf_1_2_4_6_8 : IsPowerful (factSum {1, 2, 4, 6, 8}) := by
  rw [pwf_1_2_4_6_8_val]
  exact powerful_of_prime_pow_mul (a := 3) (b := 13) (i := 5) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_2_4_7_8_val : factSum {1, 2, 4, 7, 8} = 45387 := by decide
theorem pwf_1_2_4_7_8 : IsPowerful (factSum {1, 2, 4, 7, 8}) := by
  rw [pwf_1_2_4_7_8_val]
  exact powerful_of_prime_pow_mul (a := 3) (b := 41) (i := 3) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_4_val : factSum {1, 4} = 25 := by decide
theorem pwf_1_4 : IsPowerful (factSum {1, 4}) := by
  rw [pwf_1_4_val]
  exact powerful_of_prime_pow (a := 5) (i := 2) (by norm_num) (by norm_num)

theorem pwf_1_4_5_6_7_8_val : factSum {1, 4, 5, 6, 7, 8} = 46225 := by decide
theorem pwf_1_4_5_6_7_8 : IsPowerful (factSum {1, 4, 5, 6, 7, 8}) := by
  rw [pwf_1_4_5_6_7_8_val]
  exact powerful_of_prime_pow_mul (a := 5) (b := 43) (i := 2) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_4_8_9_val : factSum {1, 4, 8, 9} = 403225 := by decide
theorem pwf_1_4_8_9 : IsPowerful (factSum {1, 4, 8, 9}) := by
  rw [pwf_1_4_8_9_val]
  exact powerful_of_prime_pow_mul (a := 5) (b := 127) (i := 2) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_1_5_val : factSum {1, 5} = 121 := by decide
theorem pwf_1_5 : IsPowerful (factSum {1, 5}) := by
  rw [pwf_1_5_val]
  exact powerful_of_prime_pow (a := 11) (i := 2) (by norm_num) (by norm_num)

theorem pwf_1_5_6_val : factSum {1, 5, 6} = 841 := by decide
theorem pwf_1_5_6 : IsPowerful (factSum {1, 5, 6}) := by
  rw [pwf_1_5_6_val]
  exact powerful_of_prime_pow (a := 29) (i := 2) (by norm_num) (by norm_num)

theorem pwf_1_7_val : factSum {1, 7} = 5041 := by decide
theorem pwf_1_7 : IsPowerful (factSum {1, 7}) := by
  rw [pwf_1_7_val]
  exact powerful_of_prime_pow (a := 71) (i := 2) (by norm_num) (by norm_num)

theorem pwf_2_3_val : factSum {2, 3} = 8 := by decide
theorem pwf_2_3 : IsPowerful (factSum {2, 3}) := by
  rw [pwf_2_3_val]
  exact powerful_of_prime_pow (a := 2) (i := 3) (by norm_num) (by norm_num)

theorem pwf_2_3_4_val : factSum {2, 3, 4} = 32 := by decide
theorem pwf_2_3_4 : IsPowerful (factSum {2, 3, 4}) := by
  rw [pwf_2_3_4_val]
  exact powerful_of_prime_pow (a := 2) (i := 5) (by norm_num) (by norm_num)

theorem pwf_2_3_5_val : factSum {2, 3, 5} = 128 := by decide
theorem pwf_2_3_5 : IsPowerful (factSum {2, 3, 5}) := by
  rw [pwf_2_3_5_val]
  exact powerful_of_prime_pow (a := 2) (i := 7) (by norm_num) (by norm_num)

theorem pwf_2_3_5_6_7_8_val : factSum {2, 3, 5, 6, 7, 8} = 46208 := by decide
theorem pwf_2_3_5_6_7_8 : IsPowerful (factSum {2, 3, 5, 6, 7, 8}) := by
  rw [pwf_2_3_5_6_7_8_val]
  exact powerful_of_prime_pow_mul (a := 2) (b := 19) (i := 7) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_2_3_8_val : factSum {2, 3, 8} = 40328 := by decide
theorem pwf_2_3_8 : IsPowerful (factSum {2, 3, 8}) := by
  rw [pwf_2_3_8_val]
  exact powerful_of_prime_pow_mul (a := 2) (b := 71) (i := 3) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_4_5_val : factSum {4, 5} = 144 := by decide
theorem pwf_4_5 : IsPowerful (factSum {4, 5}) := by
  rw [pwf_4_5_val]
  exact powerful_of_prime_pow_mul (a := 2) (b := 3) (i := 4) (j := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_4_5_6_val : factSum {4, 5, 6} = 864 := by decide
theorem pwf_4_5_6 : IsPowerful (factSum {4, 5, 6}) := by
  rw [pwf_4_5_6_val]
  exact powerful_of_prime_pow_mul (a := 2) (b := 3) (i := 5) (j := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pwf_4_5_7_val : factSum {4, 5, 7} = 5184 := by decide
theorem pwf_4_5_7 : IsPowerful (factSum {4, 5, 7}) := by
  rw [pwf_4_5_7_val]
  exact powerful_of_prime_pow_mul (a := 2) (b := 3) (i := 6) (j := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every member of the list is powerful. -/
theorem powerful_of_mem_powerfulSets10Full :
    ∀ S ∈ powerfulSets10Full, IsPowerful (factSum S) := by
  intro S hS
  simp only [powerfulSets10Full, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact pwf_1
  · subst h; exact pwf_1_2_3
  · subst h; exact pwf_1_2_3_6
  · subst h; exact pwf_1_2_3_6_7_8_10
  · subst h; exact pwf_1_2_3_6_9
  · subst h; exact pwf_1_2_3_7_8
  · subst h; exact pwf_1_2_4
  · subst h; exact pwf_1_2_4_6_8
  · subst h; exact pwf_1_2_4_7_8
  · subst h; exact pwf_1_4
  · subst h; exact pwf_1_4_5_6_7_8
  · subst h; exact pwf_1_4_8_9
  · subst h; exact pwf_1_5
  · subst h; exact pwf_1_5_6
  · subst h; exact pwf_1_7
  · subst h; exact pwf_2_3
  · subst h; exact pwf_2_3_4
  · subst h; exact pwf_2_3_5
  · subst h; exact pwf_2_3_5_6_7_8
  · subst h; exact pwf_2_3_8
  · subst h; exact pwf_4_5
  · subst h; exact pwf_4_5_6
  · subst h; exact pwf_4_5_7

/-! ## Shard 0: `S.sum % 16 = 0` -/

/-- The excluded members of shard 0. -/
def excluded10_0 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 8, 9, 10},
   {1, 2, 3, 4, 5, 7, 10},
   {1, 2, 3, 4, 5, 8, 9},
   {1, 2, 3, 4, 6},
   {1, 2, 3, 4, 6, 7, 9},
   {1, 2, 3, 5, 6, 7, 8},
   {1, 2, 3, 7, 9, 10},
   {1, 2, 3, 10},
   {1, 2, 4, 6, 9, 10},
   {1, 2, 4, 7, 8, 10},
   {1, 2, 4, 9},
   {1, 2, 5, 6, 7, 8, 9, 10},
   {1, 2, 5, 6, 8, 10},
   {1, 2, 5, 7, 8, 9},
   {1, 2, 5, 8},
   {1, 2, 6, 7},
   {1, 3, 4, 5, 9, 10},
   {1, 3, 4, 6, 7, 8, 9, 10},
   {1, 3, 4, 6, 8, 10},
   {1, 3, 4, 7, 8, 9},
   {1, 3, 4, 8},
   {1, 3, 5, 6, 7, 10},
   {1, 3, 5, 6, 8, 9},
   {1, 3, 5, 7},
   {1, 4, 5, 6},
   {1, 4, 5, 6, 7, 9},
   {1, 4, 8, 9, 10},
   {1, 5, 7, 9, 10},
   {1, 5, 10},
   {1, 6, 7, 8, 10},
   {1, 6, 9},
   {1, 7, 8},
   {2, 3, 4, 5, 7, 8, 9, 10},
   {2, 3, 4, 5, 8, 10},
   {2, 3, 4, 6, 7, 10},
   {2, 3, 4, 6, 8, 9},
   {2, 3, 4, 7},
   {2, 3, 5, 6},
   {2, 3, 5, 6, 7, 9},
   {2, 3, 8, 9, 10},
   {2, 4, 5, 6, 7, 8},
   {2, 4, 7, 9, 10},
   {2, 4, 10},
   {2, 5, 6, 9, 10},
   {2, 5, 7, 8, 10},
   {2, 5, 9},
   {2, 6, 7, 8, 9},
   {2, 6, 8},
   {3, 4, 6, 9, 10},
   {3, 4, 7, 8, 10},
   {3, 4, 9},
   {3, 5, 6, 7, 8, 9, 10},
   {3, 5, 6, 8, 10},
   {3, 5, 7, 8, 9},
   {3, 5, 8},
   {3, 6, 7},
   {4, 5, 6, 7, 10},
   {4, 5, 6, 8, 9},
   {5, 8, 9, 10},
   {6, 7, 9, 10},
   {6, 10},
   {7, 9}}

theorem npx0_1_2_3_4_5_6_8_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_4_5_6_8_9_10_val : factSum {1, 2, 3, 4, 5, 6, 8, 9, 10} = 4032873 := by decide
theorem npx0_1_2_3_4_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 8, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9, 10} := by
    rw [npx0_1_2_3_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx0_1_2_3_4_5_6_8_9_10_prime) hfac

theorem npx0_1_2_3_4_5_7_10_prime : (47 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_4_5_7_10_val : factSum {1, 2, 3, 4, 5, 7, 10} = 3633993 := by decide
theorem npx0_1_2_3_4_5_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 10}) := by
  have hd : 47 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 10} ∧ ¬ 47 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 10} := by
    rw [npx0_1_2_3_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx0_1_2_3_4_5_7_10_prime) hfac

theorem npx0_1_2_3_4_5_8_9_prime : (14939 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_4_5_8_9_val : factSum {1, 2, 3, 4, 5, 8, 9} = 403353 := by decide
theorem npx0_1_2_3_4_5_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 8, 9}) := by
  have hd : 14939 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8, 9} ∧ ¬ 14939 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8, 9} := by
    rw [npx0_1_2_3_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 14939) (npx0_1_2_3_4_5_8_9_prime) hfac

theorem npx0_1_2_3_4_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_4_6_val : factSum {1, 2, 3, 4, 6} = 753 := by decide
theorem npx0_1_2_3_4_6 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6} := by
    rw [npx0_1_2_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_3_4_6_prime) hfac

theorem npx0_1_2_3_4_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_4_6_7_9_val : factSum {1, 2, 3, 4, 6, 7, 9} = 368673 := by decide
theorem npx0_1_2_3_4_6_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 9} := by
    rw [npx0_1_2_3_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_3_4_6_7_9_prime) hfac

theorem npx0_1_2_3_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_5_6_7_8_val : factSum {1, 2, 3, 5, 6, 7, 8} = 46209 := by decide
theorem npx0_1_2_3_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 8} := by
    rw [npx0_1_2_3_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_3_5_6_7_8_prime) hfac

theorem npx0_1_2_3_7_9_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_7_9_10_val : factSum {1, 2, 3, 7, 9, 10} = 3996729 := by decide
theorem npx0_1_2_3_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 7, 9, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 7, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 7, 9, 10} := by
    rw [npx0_1_2_3_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx0_1_2_3_7_9_10_prime) hfac

theorem npx0_1_2_3_10_prime : (191 : ℕ).Prime := by norm_num
theorem npx0_1_2_3_10_val : factSum {1, 2, 3, 10} = 3628809 := by decide
theorem npx0_1_2_3_10 : ¬ IsPowerful (factSum {1, 2, 3, 10}) := by
  have hd : 191 ^ 1 ∣ factSum {1, 2, 3, 10} ∧ ¬ 191 ^ 2 ∣ factSum {1, 2, 3, 10} := by
    rw [npx0_1_2_3_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_3_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 191) (npx0_1_2_3_10_prime) hfac

theorem npx0_1_2_4_6_9_10_prime : (443603 : ℕ).Prime := by norm_num
theorem npx0_1_2_4_6_9_10_val : factSum {1, 2, 4, 6, 9, 10} = 3992427 := by decide
theorem npx0_1_2_4_6_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 9, 10}) := by
  have hd : 443603 ^ 1 ∣ factSum {1, 2, 4, 6, 9, 10} ∧ ¬ 443603 ^ 2 ∣ factSum {1, 2, 4, 6, 9, 10} := by
    rw [npx0_1_2_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 443603) (npx0_1_2_4_6_9_10_prime) hfac

theorem npx0_1_2_4_7_8_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx0_1_2_4_7_8_10_val : factSum {1, 2, 4, 7, 8, 10} = 3674187 := by decide
theorem npx0_1_2_4_7_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 7, 8, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 4, 7, 8, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 7, 8, 10} := by
    rw [npx0_1_2_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx0_1_2_4_7_8_10_prime) hfac

theorem npx0_1_2_4_9_prime : (13441 : ℕ).Prime := by norm_num
theorem npx0_1_2_4_9_val : factSum {1, 2, 4, 9} = 362907 := by decide
theorem npx0_1_2_4_9 : ¬ IsPowerful (factSum {1, 2, 4, 9}) := by
  have hd : 13441 ^ 1 ∣ factSum {1, 2, 4, 9} ∧ ¬ 13441 ^ 2 ∣ factSum {1, 2, 4, 9} := by
    rw [npx0_1_2_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13441) (npx0_1_2_4_9_prime) hfac

theorem npx0_1_2_5_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_5_6_7_8_9_10_val : factSum {1, 2, 5, 6, 7, 8, 9, 10} = 4037883 := by decide
theorem npx0_1_2_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 8, 9, 10} := by
    rw [npx0_1_2_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_5_6_7_8_9_10_prime) hfac

theorem npx0_1_2_5_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_5_6_8_10_val : factSum {1, 2, 5, 6, 8, 10} = 3669963 := by decide
theorem npx0_1_2_5_6_8_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 8, 10} := by
    rw [npx0_1_2_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_5_6_8_10_prime) hfac

theorem npx0_1_2_5_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_5_7_8_9_val : factSum {1, 2, 5, 7, 8, 9} = 408363 := by decide
theorem npx0_1_2_5_7_8_9 : ¬ IsPowerful (factSum {1, 2, 5, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 8, 9} := by
    rw [npx0_1_2_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_5_7_8_9_prime) hfac

theorem npx0_1_2_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_5_8_val : factSum {1, 2, 5, 8} = 40443 := by decide
theorem npx0_1_2_5_8 : ¬ IsPowerful (factSum {1, 2, 5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 8} := by
    rw [npx0_1_2_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_5_8_prime) hfac

theorem npx0_1_2_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_1_2_6_7_val : factSum {1, 2, 6, 7} = 5763 := by decide
theorem npx0_1_2_6_7 : ¬ IsPowerful (factSum {1, 2, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7} := by
    rw [npx0_1_2_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_2_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_1_2_6_7_prime) hfac

theorem npx0_1_3_4_5_9_10_prime : (3991831 : ℕ).Prime := by norm_num
theorem npx0_1_3_4_5_9_10_val : factSum {1, 3, 4, 5, 9, 10} = 3991831 := by decide
theorem npx0_1_3_4_5_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 9, 10}) := by
  have hd : 3991831 ^ 1 ∣ factSum {1, 3, 4, 5, 9, 10} ∧ ¬ 3991831 ^ 2 ∣ factSum {1, 3, 4, 5, 9, 10} := by
    rw [npx0_1_3_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3991831) (npx0_1_3_4_5_9_10_prime) hfac

theorem npx0_1_3_4_6_7_8_9_10_prime : (1091 : ℕ).Prime := by norm_num
theorem npx0_1_3_4_6_7_8_9_10_val : factSum {1, 3, 4, 6, 7, 8, 9, 10} = 4037791 := by decide
theorem npx0_1_3_4_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 8, 9, 10}) := by
  have hd : 1091 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8, 9, 10} ∧ ¬ 1091 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8, 9, 10} := by
    rw [npx0_1_3_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1091) (npx0_1_3_4_6_7_8_9_10_prime) hfac

theorem npx0_1_3_4_6_8_10_prime : (251 : ℕ).Prime := by norm_num
theorem npx0_1_3_4_6_8_10_val : factSum {1, 3, 4, 6, 8, 10} = 3669871 := by decide
theorem npx0_1_3_4_6_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 8, 10}) := by
  have hd : 251 ^ 1 ∣ factSum {1, 3, 4, 6, 8, 10} ∧ ¬ 251 ^ 2 ∣ factSum {1, 3, 4, 6, 8, 10} := by
    rw [npx0_1_3_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 251) (npx0_1_3_4_6_8_10_prime) hfac

theorem npx0_1_3_4_7_8_9_prime : (408271 : ℕ).Prime := by norm_num
theorem npx0_1_3_4_7_8_9_val : factSum {1, 3, 4, 7, 8, 9} = 408271 := by decide
theorem npx0_1_3_4_7_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 7, 8, 9}) := by
  have hd : 408271 ^ 1 ∣ factSum {1, 3, 4, 7, 8, 9} ∧ ¬ 408271 ^ 2 ∣ factSum {1, 3, 4, 7, 8, 9} := by
    rw [npx0_1_3_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 408271) (npx0_1_3_4_7_8_9_prime) hfac

theorem npx0_1_3_4_8_prime : (40351 : ℕ).Prime := by norm_num
theorem npx0_1_3_4_8_val : factSum {1, 3, 4, 8} = 40351 := by decide
theorem npx0_1_3_4_8 : ¬ IsPowerful (factSum {1, 3, 4, 8}) := by
  have hd : 40351 ^ 1 ∣ factSum {1, 3, 4, 8} ∧ ¬ 40351 ^ 2 ∣ factSum {1, 3, 4, 8} := by
    rw [npx0_1_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40351) (npx0_1_3_4_8_prime) hfac

theorem npx0_1_3_5_6_7_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx0_1_3_5_6_7_10_val : factSum {1, 3, 5, 6, 7, 10} = 3634687 := by decide
theorem npx0_1_3_5_6_7_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 10} := by
    rw [npx0_1_3_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx0_1_3_5_6_7_10_prime) hfac

theorem npx0_1_3_5_6_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx0_1_3_5_6_8_9_val : factSum {1, 3, 5, 6, 8, 9} = 404047 := by decide
theorem npx0_1_3_5_6_8_9 : ¬ IsPowerful (factSum {1, 3, 5, 6, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8, 9} := by
    rw [npx0_1_3_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx0_1_3_5_6_8_9_prime) hfac

theorem npx0_1_3_5_7_prime : (5167 : ℕ).Prime := by norm_num
theorem npx0_1_3_5_7_val : factSum {1, 3, 5, 7} = 5167 := by decide
theorem npx0_1_3_5_7 : ¬ IsPowerful (factSum {1, 3, 5, 7}) := by
  have hd : 5167 ^ 1 ∣ factSum {1, 3, 5, 7} ∧ ¬ 5167 ^ 2 ∣ factSum {1, 3, 5, 7} := by
    rw [npx0_1_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5167) (npx0_1_3_5_7_prime) hfac

theorem npx0_1_4_5_6_prime : (5 : ℕ).Prime := by norm_num
theorem npx0_1_4_5_6_val : factSum {1, 4, 5, 6} = 865 := by decide
theorem npx0_1_4_5_6 : ¬ IsPowerful (factSum {1, 4, 5, 6}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6} := by
    rw [npx0_1_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx0_1_4_5_6_prime) hfac

theorem npx0_1_4_5_6_7_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx0_1_4_5_6_7_9_val : factSum {1, 4, 5, 6, 7, 9} = 368785 := by decide
theorem npx0_1_4_5_6_7_9 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 9} := by
    rw [npx0_1_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx0_1_4_5_6_7_9_prime) hfac

theorem npx0_1_4_8_9_10_prime : (161281 : ℕ).Prime := by norm_num
theorem npx0_1_4_8_9_10_val : factSum {1, 4, 8, 9, 10} = 4032025 := by decide
theorem npx0_1_4_8_9_10 : ¬ IsPowerful (factSum {1, 4, 8, 9, 10}) := by
  have hd : 161281 ^ 1 ∣ factSum {1, 4, 8, 9, 10} ∧ ¬ 161281 ^ 2 ∣ factSum {1, 4, 8, 9, 10} := by
    rw [npx0_1_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 161281) (npx0_1_4_8_9_10_prime) hfac

theorem npx0_1_5_7_9_10_prime : (419 : ℕ).Prime := by norm_num
theorem npx0_1_5_7_9_10_val : factSum {1, 5, 7, 9, 10} = 3996841 := by decide
theorem npx0_1_5_7_9_10 : ¬ IsPowerful (factSum {1, 5, 7, 9, 10}) := by
  have hd : 419 ^ 1 ∣ factSum {1, 5, 7, 9, 10} ∧ ¬ 419 ^ 2 ∣ factSum {1, 5, 7, 9, 10} := by
    rw [npx0_1_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 419) (npx0_1_5_7_9_10_prime) hfac

theorem npx0_1_5_10_prime : (67 : ℕ).Prime := by norm_num
theorem npx0_1_5_10_val : factSum {1, 5, 10} = 3628921 := by decide
theorem npx0_1_5_10 : ¬ IsPowerful (factSum {1, 5, 10}) := by
  have hd : 67 ^ 1 ∣ factSum {1, 5, 10} ∧ ¬ 67 ^ 2 ∣ factSum {1, 5, 10} := by
    rw [npx0_1_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 67) (npx0_1_5_10_prime) hfac

theorem npx0_1_6_7_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx0_1_6_7_8_10_val : factSum {1, 6, 7, 8, 10} = 3674881 := by decide
theorem npx0_1_6_7_8_10 : ¬ IsPowerful (factSum {1, 6, 7, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8, 10} := by
    rw [npx0_1_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx0_1_6_7_8_10_prime) hfac

theorem npx0_1_6_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx0_1_6_9_val : factSum {1, 6, 9} = 363601 := by decide
theorem npx0_1_6_9 : ¬ IsPowerful (factSum {1, 6, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 9} := by
    rw [npx0_1_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx0_1_6_9_prime) hfac

theorem npx0_1_7_8_prime : (45361 : ℕ).Prime := by norm_num
theorem npx0_1_7_8_val : factSum {1, 7, 8} = 45361 := by decide
theorem npx0_1_7_8 : ¬ IsPowerful (factSum {1, 7, 8}) := by
  have hd : 45361 ^ 1 ∣ factSum {1, 7, 8} ∧ ¬ 45361 ^ 2 ∣ factSum {1, 7, 8} := by
    rw [npx0_1_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_1_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45361) (npx0_1_7_8_prime) hfac

theorem npx0_2_3_4_5_7_8_9_10_prime : (31 : ℕ).Prime := by norm_num
theorem npx0_2_3_4_5_7_8_9_10_val : factSum {2, 3, 4, 5, 7, 8, 9, 10} = 4037192 := by decide
theorem npx0_2_3_4_5_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 8, 9, 10}) := by
  have hd : 31 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8, 9, 10} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8, 9, 10} := by
    rw [npx0_2_3_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx0_2_3_4_5_7_8_9_10_prime) hfac

theorem npx0_2_3_4_5_8_10_prime : (61 : ℕ).Prime := by norm_num
theorem npx0_2_3_4_5_8_10_val : factSum {2, 3, 4, 5, 8, 10} = 3669272 := by decide
theorem npx0_2_3_4_5_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 8, 10}) := by
  have hd : 61 ^ 1 ∣ factSum {2, 3, 4, 5, 8, 10} ∧ ¬ 61 ^ 2 ∣ factSum {2, 3, 4, 5, 8, 10} := by
    rw [npx0_2_3_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 61) (npx0_2_3_4_5_8_10_prime) hfac

theorem npx0_2_3_4_6_7_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx0_2_3_4_6_7_10_val : factSum {2, 3, 4, 6, 7, 10} = 3634592 := by decide
theorem npx0_2_3_4_6_7_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 10} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 10} := by
    rw [npx0_2_3_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx0_2_3_4_6_7_10_prime) hfac

theorem npx0_2_3_4_6_8_9_prime : (25247 : ℕ).Prime := by norm_num
theorem npx0_2_3_4_6_8_9_val : factSum {2, 3, 4, 6, 8, 9} = 403952 := by decide
theorem npx0_2_3_4_6_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 6, 8, 9}) := by
  have hd : 25247 ^ 1 ∣ factSum {2, 3, 4, 6, 8, 9} ∧ ¬ 25247 ^ 2 ∣ factSum {2, 3, 4, 6, 8, 9} := by
    rw [npx0_2_3_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 25247) (npx0_2_3_4_6_8_9_prime) hfac

theorem npx0_2_3_4_7_prime : (317 : ℕ).Prime := by norm_num
theorem npx0_2_3_4_7_val : factSum {2, 3, 4, 7} = 5072 := by decide
theorem npx0_2_3_4_7 : ¬ IsPowerful (factSum {2, 3, 4, 7}) := by
  have hd : 317 ^ 1 ∣ factSum {2, 3, 4, 7} ∧ ¬ 317 ^ 2 ∣ factSum {2, 3, 4, 7} := by
    rw [npx0_2_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 317) (npx0_2_3_4_7_prime) hfac

theorem npx0_2_3_5_6_prime : (53 : ℕ).Prime := by norm_num
theorem npx0_2_3_5_6_val : factSum {2, 3, 5, 6} = 848 := by decide
theorem npx0_2_3_5_6 : ¬ IsPowerful (factSum {2, 3, 5, 6}) := by
  have hd : 53 ^ 1 ∣ factSum {2, 3, 5, 6} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 5, 6} := by
    rw [npx0_2_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 53) (npx0_2_3_5_6_prime) hfac

theorem npx0_2_3_5_6_7_9_prime : (43 : ℕ).Prime := by norm_num
theorem npx0_2_3_5_6_7_9_val : factSum {2, 3, 5, 6, 7, 9} = 368768 := by decide
theorem npx0_2_3_5_6_7_9 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7, 9}) := by
  have hd : 43 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 9} ∧ ¬ 43 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 9} := by
    rw [npx0_2_3_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 43) (npx0_2_3_5_6_7_9_prime) hfac

theorem npx0_2_3_8_9_10_prime : (504001 : ℕ).Prime := by norm_num
theorem npx0_2_3_8_9_10_val : factSum {2, 3, 8, 9, 10} = 4032008 := by decide
theorem npx0_2_3_8_9_10 : ¬ IsPowerful (factSum {2, 3, 8, 9, 10}) := by
  have hd : 504001 ^ 1 ∣ factSum {2, 3, 8, 9, 10} ∧ ¬ 504001 ^ 2 ∣ factSum {2, 3, 8, 9, 10} := by
    rw [npx0_2_3_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_3_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 504001) (npx0_2_3_8_9_10_prime) hfac

theorem npx0_2_4_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_4_5_6_7_8_val : factSum {2, 4, 5, 6, 7, 8} = 46226 := by decide
theorem npx0_2_4_5_6_7_8 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 8} := by
    rw [npx0_2_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_4_5_6_7_8_prime) hfac

theorem npx0_2_4_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_4_7_9_10_val : factSum {2, 4, 7, 9, 10} = 3996746 := by decide
theorem npx0_2_4_7_9_10 : ¬ IsPowerful (factSum {2, 4, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 9, 10} := by
    rw [npx0_2_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_4_7_9_10_prime) hfac

theorem npx0_2_4_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_4_10_val : factSum {2, 4, 10} = 3628826 := by decide
theorem npx0_2_4_10 : ¬ IsPowerful (factSum {2, 4, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 10} := by
    rw [npx0_2_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_4_10_prime) hfac

theorem npx0_2_5_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_5_6_9_10_val : factSum {2, 5, 6, 9, 10} = 3992522 := by decide
theorem npx0_2_5_6_9_10 : ¬ IsPowerful (factSum {2, 5, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 9, 10} := by
    rw [npx0_2_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_5_6_9_10_prime) hfac

theorem npx0_2_5_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_5_7_8_10_val : factSum {2, 5, 7, 8, 10} = 3674282 := by decide
theorem npx0_2_5_7_8_10 : ¬ IsPowerful (factSum {2, 5, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 8, 10} := by
    rw [npx0_2_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_5_7_8_10_prime) hfac

theorem npx0_2_5_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_5_9_val : factSum {2, 5, 9} = 363002 := by decide
theorem npx0_2_5_9 : ¬ IsPowerful (factSum {2, 5, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 9} := by
    rw [npx0_2_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_5_9_prime) hfac

theorem npx0_2_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_6_7_8_9_val : factSum {2, 6, 7, 8, 9} = 408962 := by decide
theorem npx0_2_6_7_8_9 : ¬ IsPowerful (factSum {2, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 8, 9} := by
    rw [npx0_2_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_6_7_8_9_prime) hfac

theorem npx0_2_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_2_6_8_val : factSum {2, 6, 8} = 41042 := by decide
theorem npx0_2_6_8 : ¬ IsPowerful (factSum {2, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 8} := by
    rw [npx0_2_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_2_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_2_6_8_prime) hfac

theorem npx0_3_4_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_4_6_9_10_val : factSum {3, 4, 6, 9, 10} = 3992430 := by decide
theorem npx0_3_4_6_9_10 : ¬ IsPowerful (factSum {3, 4, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 9, 10} := by
    rw [npx0_3_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_4_6_9_10_prime) hfac

theorem npx0_3_4_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_4_7_8_10_val : factSum {3, 4, 7, 8, 10} = 3674190 := by decide
theorem npx0_3_4_7_8_10 : ¬ IsPowerful (factSum {3, 4, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 8, 10} := by
    rw [npx0_3_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_4_7_8_10_prime) hfac

theorem npx0_3_4_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_4_9_val : factSum {3, 4, 9} = 362910 := by decide
theorem npx0_3_4_9 : ¬ IsPowerful (factSum {3, 4, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 9} := by
    rw [npx0_3_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_4_9_prime) hfac

theorem npx0_3_5_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_5_6_7_8_9_10_val : factSum {3, 5, 6, 7, 8, 9, 10} = 4037886 := by decide
theorem npx0_3_5_6_7_8_9_10 : ¬ IsPowerful (factSum {3, 5, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 8, 9, 10} := by
    rw [npx0_3_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_5_6_7_8_9_10_prime) hfac

theorem npx0_3_5_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_5_6_8_10_val : factSum {3, 5, 6, 8, 10} = 3669966 := by decide
theorem npx0_3_5_6_8_10 : ¬ IsPowerful (factSum {3, 5, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 8, 10} := by
    rw [npx0_3_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_5_6_8_10_prime) hfac

theorem npx0_3_5_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_5_7_8_9_val : factSum {3, 5, 7, 8, 9} = 408366 := by decide
theorem npx0_3_5_7_8_9 : ¬ IsPowerful (factSum {3, 5, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 8, 9} := by
    rw [npx0_3_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_5_7_8_9_prime) hfac

theorem npx0_3_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_5_8_val : factSum {3, 5, 8} = 40446 := by decide
theorem npx0_3_5_8 : ¬ IsPowerful (factSum {3, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 8} := by
    rw [npx0_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_5_8_prime) hfac

theorem npx0_3_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx0_3_6_7_val : factSum {3, 6, 7} = 5766 := by decide
theorem npx0_3_6_7 : ¬ IsPowerful (factSum {3, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7} := by
    rw [npx0_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx0_3_6_7_prime) hfac

theorem npx0_4_5_6_7_10_prime : (43 : ℕ).Prime := by norm_num
theorem npx0_4_5_6_7_10_val : factSum {4, 5, 6, 7, 10} = 3634704 := by decide
theorem npx0_4_5_6_7_10 : ¬ IsPowerful (factSum {4, 5, 6, 7, 10}) := by
  have hd : 43 ^ 1 ∣ factSum {4, 5, 6, 7, 10} ∧ ¬ 43 ^ 2 ∣ factSum {4, 5, 6, 7, 10} := by
    rw [npx0_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 43) (npx0_4_5_6_7_10_prime) hfac

theorem npx0_4_5_6_8_9_prime : (23 : ℕ).Prime := by norm_num
theorem npx0_4_5_6_8_9_val : factSum {4, 5, 6, 8, 9} = 404064 := by decide
theorem npx0_4_5_6_8_9 : ¬ IsPowerful (factSum {4, 5, 6, 8, 9}) := by
  have hd : 23 ^ 1 ∣ factSum {4, 5, 6, 8, 9} ∧ ¬ 23 ^ 2 ∣ factSum {4, 5, 6, 8, 9} := by
    rw [npx0_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx0_4_5_6_8_9_prime) hfac

theorem npx0_5_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx0_5_8_9_10_val : factSum {5, 8, 9, 10} = 4032120 := by decide
theorem npx0_5_8_9_10 : ¬ IsPowerful (factSum {5, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 8, 9, 10} := by
    rw [npx0_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx0_5_8_9_10_prime) hfac

theorem npx0_6_7_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx0_6_7_9_10_val : factSum {6, 7, 9, 10} = 3997440 := by decide
theorem npx0_6_7_9_10 : ¬ IsPowerful (factSum {6, 7, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 9, 10} := by
    rw [npx0_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx0_6_7_9_10_prime) hfac

theorem npx0_6_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx0_6_10_val : factSum {6, 10} = 3629520 := by decide
theorem npx0_6_10 : ¬ IsPowerful (factSum {6, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 10} := by
    rw [npx0_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx0_6_10_prime) hfac

theorem npx0_7_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx0_7_9_val : factSum {7, 9} = 367920 := by decide
theorem npx0_7_9 : ¬ IsPowerful (factSum {7, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 9} ∧ ¬ 5 ^ 2 ∣ factSum {7, 9} := by
    rw [npx0_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx0_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx0_7_9_prime) hfac

/-- Shard 0: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_0_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 0)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_0 := by
  decide

/-- Every member of `excluded10_0` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_0 :
    ∀ S ∈ excluded10_0, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_0, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx0_1_2_3_4_5_6_8_9_10
  · subst h; exact npx0_1_2_3_4_5_7_10
  · subst h; exact npx0_1_2_3_4_5_8_9
  · subst h; exact npx0_1_2_3_4_6
  · subst h; exact npx0_1_2_3_4_6_7_9
  · subst h; exact npx0_1_2_3_5_6_7_8
  · subst h; exact npx0_1_2_3_7_9_10
  · subst h; exact npx0_1_2_3_10
  · subst h; exact npx0_1_2_4_6_9_10
  · subst h; exact npx0_1_2_4_7_8_10
  · subst h; exact npx0_1_2_4_9
  · subst h; exact npx0_1_2_5_6_7_8_9_10
  · subst h; exact npx0_1_2_5_6_8_10
  · subst h; exact npx0_1_2_5_7_8_9
  · subst h; exact npx0_1_2_5_8
  · subst h; exact npx0_1_2_6_7
  · subst h; exact npx0_1_3_4_5_9_10
  · subst h; exact npx0_1_3_4_6_7_8_9_10
  · subst h; exact npx0_1_3_4_6_8_10
  · subst h; exact npx0_1_3_4_7_8_9
  · subst h; exact npx0_1_3_4_8
  · subst h; exact npx0_1_3_5_6_7_10
  · subst h; exact npx0_1_3_5_6_8_9
  · subst h; exact npx0_1_3_5_7
  · subst h; exact npx0_1_4_5_6
  · subst h; exact npx0_1_4_5_6_7_9
  · subst h; exact npx0_1_4_8_9_10
  · subst h; exact npx0_1_5_7_9_10
  · subst h; exact npx0_1_5_10
  · subst h; exact npx0_1_6_7_8_10
  · subst h; exact npx0_1_6_9
  · subst h; exact npx0_1_7_8
  · subst h; exact npx0_2_3_4_5_7_8_9_10
  · subst h; exact npx0_2_3_4_5_8_10
  · subst h; exact npx0_2_3_4_6_7_10
  · subst h; exact npx0_2_3_4_6_8_9
  · subst h; exact npx0_2_3_4_7
  · subst h; exact npx0_2_3_5_6
  · subst h; exact npx0_2_3_5_6_7_9
  · subst h; exact npx0_2_3_8_9_10
  · subst h; exact npx0_2_4_5_6_7_8
  · subst h; exact npx0_2_4_7_9_10
  · subst h; exact npx0_2_4_10
  · subst h; exact npx0_2_5_6_9_10
  · subst h; exact npx0_2_5_7_8_10
  · subst h; exact npx0_2_5_9
  · subst h; exact npx0_2_6_7_8_9
  · subst h; exact npx0_2_6_8
  · subst h; exact npx0_3_4_6_9_10
  · subst h; exact npx0_3_4_7_8_10
  · subst h; exact npx0_3_4_9
  · subst h; exact npx0_3_5_6_7_8_9_10
  · subst h; exact npx0_3_5_6_8_10
  · subst h; exact npx0_3_5_7_8_9
  · subst h; exact npx0_3_5_8
  · subst h; exact npx0_3_6_7
  · subst h; exact npx0_4_5_6_7_10
  · subst h; exact npx0_4_5_6_8_9
  · subst h; exact npx0_5_8_9_10
  · subst h; exact npx0_6_7_9_10
  · subst h; exact npx0_6_10
  · subst h; exact npx0_7_9

/-- Shard 0: powerfulness forces membership in the twenty-three. -/
theorem shard_0 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 0)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_0_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_0 S hex)

/-! ## Shard 1: `S.sum % 16 = 1` -/

/-- The excluded members of shard 1. -/
def excluded10_1 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 7, 8, 9, 10},
   {1, 2, 3, 4, 5, 8, 10},
   {1, 2, 3, 4, 6, 7, 10},
   {1, 2, 3, 4, 6, 8, 9},
   {1, 2, 3, 4, 7},
   {1, 2, 3, 5, 6},
   {1, 2, 3, 5, 6, 7, 9},
   {1, 2, 3, 8, 9, 10},
   {1, 2, 4, 5, 6, 7, 8},
   {1, 2, 4, 7, 9, 10},
   {1, 2, 4, 10},
   {1, 2, 5, 6, 9, 10},
   {1, 2, 5, 7, 8, 10},
   {1, 2, 5, 9},
   {1, 2, 6, 7, 8, 9},
   {1, 2, 6, 8},
   {1, 3, 4, 6, 9, 10},
   {1, 3, 4, 7, 8, 10},
   {1, 3, 4, 9},
   {1, 3, 5, 6, 7, 8, 9, 10},
   {1, 3, 5, 6, 8, 10},
   {1, 3, 5, 7, 8, 9},
   {1, 3, 5, 8},
   {1, 3, 6, 7},
   {1, 4, 5, 6, 7, 10},
   {1, 4, 5, 6, 8, 9},
   {1, 4, 5, 7},
   {1, 5, 8, 9, 10},
   {1, 6, 7, 9, 10},
   {1, 6, 10},
   {1, 7, 9},
   {2, 3, 4, 5, 9, 10},
   {2, 3, 4, 6, 7, 8, 9, 10},
   {2, 3, 4, 6, 8, 10},
   {2, 3, 4, 7, 8, 9},
   {2, 3, 4, 8},
   {2, 3, 5, 6, 7, 10},
   {2, 3, 5, 6, 8, 9},
   {2, 3, 5, 7},
   {2, 4, 5, 6},
   {2, 4, 5, 6, 7, 9},
   {2, 4, 8, 9, 10},
   {2, 5, 7, 9, 10},
   {2, 5, 10},
   {2, 6, 7, 8, 10},
   {2, 6, 9},
   {2, 7, 8},
   {3, 4, 5, 6, 7, 8},
   {3, 4, 7, 9, 10},
   {3, 4, 10},
   {3, 5, 6, 9, 10},
   {3, 5, 7, 8, 10},
   {3, 5, 9},
   {3, 6, 7, 8, 9},
   {3, 6, 8},
   {4, 5, 6, 7, 8, 9, 10},
   {4, 5, 6, 8, 10},
   {4, 5, 7, 8, 9},
   {4, 5, 8},
   {4, 6, 7},
   {6, 8, 9, 10},
   {7, 10},
   {8, 9}}

theorem npx1_1_2_3_4_5_7_8_9_10_prime : (59 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_4_5_7_8_9_10_val : factSum {1, 2, 3, 4, 5, 7, 8, 9, 10} = 4037193 := by decide
theorem npx1_1_2_3_4_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 8, 9, 10}) := by
  have hd : 59 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9, 10} ∧ ¬ 59 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9, 10} := by
    rw [npx1_1_2_3_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 59) (npx1_1_2_3_4_5_7_8_9_10_prime) hfac

theorem npx1_1_2_3_4_5_8_10_prime : (135899 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_4_5_8_10_val : factSum {1, 2, 3, 4, 5, 8, 10} = 3669273 := by decide
theorem npx1_1_2_3_4_5_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 8, 10}) := by
  have hd : 135899 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8, 10} ∧ ¬ 135899 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8, 10} := by
    rw [npx1_1_2_3_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 135899) (npx1_1_2_3_4_5_8_10_prime) hfac

theorem npx1_1_2_3_4_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_4_6_7_10_val : factSum {1, 2, 3, 4, 6, 7, 10} = 3634593 := by decide
theorem npx1_1_2_3_4_6_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 10} := by
    rw [npx1_1_2_3_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_3_4_6_7_10_prime) hfac

theorem npx1_1_2_3_4_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_4_6_8_9_val : factSum {1, 2, 3, 4, 6, 8, 9} = 403953 := by decide
theorem npx1_1_2_3_4_6_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 8, 9} := by
    rw [npx1_1_2_3_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_3_4_6_8_9_prime) hfac

theorem npx1_1_2_3_4_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_4_7_val : factSum {1, 2, 3, 4, 7} = 5073 := by decide
theorem npx1_1_2_3_4_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7} := by
    rw [npx1_1_2_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_3_4_7_prime) hfac

theorem npx1_1_2_3_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_5_6_val : factSum {1, 2, 3, 5, 6} = 849 := by decide
theorem npx1_1_2_3_5_6 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6} := by
    rw [npx1_1_2_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_3_5_6_prime) hfac

theorem npx1_1_2_3_5_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_5_6_7_9_val : factSum {1, 2, 3, 5, 6, 7, 9} = 368769 := by decide
theorem npx1_1_2_3_5_6_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 9} := by
    rw [npx1_1_2_3_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_3_5_6_7_9_prime) hfac

theorem npx1_1_2_3_8_9_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx1_1_2_3_8_9_10_val : factSum {1, 2, 3, 8, 9, 10} = 4032009 := by decide
theorem npx1_1_2_3_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 8, 9, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 2, 3, 8, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 8, 9, 10} := by
    rw [npx1_1_2_3_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_3_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx1_1_2_3_8_9_10_prime) hfac

theorem npx1_1_2_4_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_4_5_6_7_8_val : factSum {1, 2, 4, 5, 6, 7, 8} = 46227 := by decide
theorem npx1_1_2_4_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 8} := by
    rw [npx1_1_2_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_4_5_6_7_8_prime) hfac

theorem npx1_1_2_4_7_9_10_prime : (359 : ℕ).Prime := by norm_num
theorem npx1_1_2_4_7_9_10_val : factSum {1, 2, 4, 7, 9, 10} = 3996747 := by decide
theorem npx1_1_2_4_7_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 7, 9, 10}) := by
  have hd : 359 ^ 1 ∣ factSum {1, 2, 4, 7, 9, 10} ∧ ¬ 359 ^ 2 ∣ factSum {1, 2, 4, 7, 9, 10} := by
    rw [npx1_1_2_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 359) (npx1_1_2_4_7_9_10_prime) hfac

theorem npx1_1_2_4_10_prime : (134401 : ℕ).Prime := by norm_num
theorem npx1_1_2_4_10_val : factSum {1, 2, 4, 10} = 3628827 := by decide
theorem npx1_1_2_4_10 : ¬ IsPowerful (factSum {1, 2, 4, 10}) := by
  have hd : 134401 ^ 1 ∣ factSum {1, 2, 4, 10} ∧ ¬ 134401 ^ 2 ∣ factSum {1, 2, 4, 10} := by
    rw [npx1_1_2_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 134401) (npx1_1_2_4_10_prime) hfac

theorem npx1_1_2_5_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_5_6_9_10_val : factSum {1, 2, 5, 6, 9, 10} = 3992523 := by decide
theorem npx1_1_2_5_6_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 9, 10} := by
    rw [npx1_1_2_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_5_6_9_10_prime) hfac

theorem npx1_1_2_5_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_5_7_8_10_val : factSum {1, 2, 5, 7, 8, 10} = 3674283 := by decide
theorem npx1_1_2_5_7_8_10 : ¬ IsPowerful (factSum {1, 2, 5, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 8, 10} := by
    rw [npx1_1_2_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_5_7_8_10_prime) hfac

theorem npx1_1_2_5_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_5_9_val : factSum {1, 2, 5, 9} = 363003 := by decide
theorem npx1_1_2_5_9 : ¬ IsPowerful (factSum {1, 2, 5, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 9} := by
    rw [npx1_1_2_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_5_9_prime) hfac

theorem npx1_1_2_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_6_7_8_9_val : factSum {1, 2, 6, 7, 8, 9} = 408963 := by decide
theorem npx1_1_2_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 8, 9} := by
    rw [npx1_1_2_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_6_7_8_9_prime) hfac

theorem npx1_1_2_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_1_2_6_8_val : factSum {1, 2, 6, 8} = 41043 := by decide
theorem npx1_1_2_6_8 : ¬ IsPowerful (factSum {1, 2, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 8} := by
    rw [npx1_1_2_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_2_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_1_2_6_8_prime) hfac

theorem npx1_1_3_4_6_9_10_prime : (1913 : ℕ).Prime := by norm_num
theorem npx1_1_3_4_6_9_10_val : factSum {1, 3, 4, 6, 9, 10} = 3992431 := by decide
theorem npx1_1_3_4_6_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 9, 10}) := by
  have hd : 1913 ^ 1 ∣ factSum {1, 3, 4, 6, 9, 10} ∧ ¬ 1913 ^ 2 ∣ factSum {1, 3, 4, 6, 9, 10} := by
    rw [npx1_1_3_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1913) (npx1_1_3_4_6_9_10_prime) hfac

theorem npx1_1_3_4_7_8_10_prime : (149 : ℕ).Prime := by norm_num
theorem npx1_1_3_4_7_8_10_val : factSum {1, 3, 4, 7, 8, 10} = 3674191 := by decide
theorem npx1_1_3_4_7_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 7, 8, 10}) := by
  have hd : 149 ^ 1 ∣ factSum {1, 3, 4, 7, 8, 10} ∧ ¬ 149 ^ 2 ∣ factSum {1, 3, 4, 7, 8, 10} := by
    rw [npx1_1_3_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 149) (npx1_1_3_4_7_8_10_prime) hfac

theorem npx1_1_3_4_9_prime : (362911 : ℕ).Prime := by norm_num
theorem npx1_1_3_4_9_val : factSum {1, 3, 4, 9} = 362911 := by decide
theorem npx1_1_3_4_9 : ¬ IsPowerful (factSum {1, 3, 4, 9}) := by
  have hd : 362911 ^ 1 ∣ factSum {1, 3, 4, 9} ∧ ¬ 362911 ^ 2 ∣ factSum {1, 3, 4, 9} := by
    rw [npx1_1_3_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 362911) (npx1_1_3_4_9_prime) hfac

theorem npx1_1_3_5_6_7_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx1_1_3_5_6_7_8_9_10_val : factSum {1, 3, 5, 6, 7, 8, 9, 10} = 4037887 := by decide
theorem npx1_1_3_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8, 9, 10} := by
    rw [npx1_1_3_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx1_1_3_5_6_7_8_9_10_prime) hfac

theorem npx1_1_3_5_6_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx1_1_3_5_6_8_10_val : factSum {1, 3, 5, 6, 8, 10} = 3669967 := by decide
theorem npx1_1_3_5_6_8_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8, 10} := by
    rw [npx1_1_3_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx1_1_3_5_6_8_10_prime) hfac

theorem npx1_1_3_5_7_8_9_prime : (19 : ℕ).Prime := by norm_num
theorem npx1_1_3_5_7_8_9_val : factSum {1, 3, 5, 7, 8, 9} = 408367 := by decide
theorem npx1_1_3_5_7_8_9 : ¬ IsPowerful (factSum {1, 3, 5, 7, 8, 9}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 3, 5, 7, 8, 9} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 5, 7, 8, 9} := by
    rw [npx1_1_3_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx1_1_3_5_7_8_9_prime) hfac

theorem npx1_1_3_5_8_prime : (11 : ℕ).Prime := by norm_num
theorem npx1_1_3_5_8_val : factSum {1, 3, 5, 8} = 40447 := by decide
theorem npx1_1_3_5_8 : ¬ IsPowerful (factSum {1, 3, 5, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 5, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 5, 8} := by
    rw [npx1_1_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx1_1_3_5_8_prime) hfac

theorem npx1_1_3_6_7_prime : (73 : ℕ).Prime := by norm_num
theorem npx1_1_3_6_7_val : factSum {1, 3, 6, 7} = 5767 := by decide
theorem npx1_1_3_6_7 : ¬ IsPowerful (factSum {1, 3, 6, 7}) := by
  have hd : 73 ^ 1 ∣ factSum {1, 3, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 3, 6, 7} := by
    rw [npx1_1_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 73) (npx1_1_3_6_7_prime) hfac

theorem npx1_1_4_5_6_7_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx1_1_4_5_6_7_10_val : factSum {1, 4, 5, 6, 7, 10} = 3634705 := by decide
theorem npx1_1_4_5_6_7_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 10} := by
    rw [npx1_1_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx1_1_4_5_6_7_10_prime) hfac

theorem npx1_1_4_5_6_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx1_1_4_5_6_8_9_val : factSum {1, 4, 5, 6, 8, 9} = 404065 := by decide
theorem npx1_1_4_5_6_8_9 : ¬ IsPowerful (factSum {1, 4, 5, 6, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 8, 9} := by
    rw [npx1_1_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx1_1_4_5_6_8_9_prime) hfac

theorem npx1_1_4_5_7_prime : (5 : ℕ).Prime := by norm_num
theorem npx1_1_4_5_7_val : factSum {1, 4, 5, 7} = 5185 := by decide
theorem npx1_1_4_5_7 : ¬ IsPowerful (factSum {1, 4, 5, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7} := by
    rw [npx1_1_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx1_1_4_5_7_prime) hfac

theorem npx1_1_5_8_9_10_prime : (1163 : ℕ).Prime := by norm_num
theorem npx1_1_5_8_9_10_val : factSum {1, 5, 8, 9, 10} = 4032121 := by decide
theorem npx1_1_5_8_9_10 : ¬ IsPowerful (factSum {1, 5, 8, 9, 10}) := by
  have hd : 1163 ^ 1 ∣ factSum {1, 5, 8, 9, 10} ∧ ¬ 1163 ^ 2 ∣ factSum {1, 5, 8, 9, 10} := by
    rw [npx1_1_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1163) (npx1_1_5_8_9_10_prime) hfac

theorem npx1_1_6_7_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx1_1_6_7_9_10_val : factSum {1, 6, 7, 9, 10} = 3997441 := by decide
theorem npx1_1_6_7_9_10 : ¬ IsPowerful (factSum {1, 6, 7, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 9, 10} := by
    rw [npx1_1_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx1_1_6_7_9_10_prime) hfac

theorem npx1_1_6_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx1_1_6_10_val : factSum {1, 6, 10} = 3629521 := by decide
theorem npx1_1_6_10 : ¬ IsPowerful (factSum {1, 6, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 10} := by
    rw [npx1_1_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx1_1_6_10_prime) hfac

theorem npx1_1_7_9_prime : (97 : ℕ).Prime := by norm_num
theorem npx1_1_7_9_val : factSum {1, 7, 9} = 367921 := by decide
theorem npx1_1_7_9 : ¬ IsPowerful (factSum {1, 7, 9}) := by
  have hd : 97 ^ 1 ∣ factSum {1, 7, 9} ∧ ¬ 97 ^ 2 ∣ factSum {1, 7, 9} := by
    rw [npx1_1_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_1_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 97) (npx1_1_7_9_prime) hfac

theorem npx1_2_3_4_5_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx1_2_3_4_5_9_10_val : factSum {2, 3, 4, 5, 9, 10} = 3991832 := by decide
theorem npx1_2_3_4_5_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 4, 5, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 5, 9, 10} := by
    rw [npx1_2_3_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx1_2_3_4_5_9_10_prime) hfac

theorem npx1_2_3_4_6_7_8_9_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx1_2_3_4_6_7_8_9_10_val : factSum {2, 3, 4, 6, 7, 8, 9, 10} = 4037792 := by decide
theorem npx1_2_3_4_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 8, 9, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8, 9, 10} := by
    rw [npx1_2_3_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx1_2_3_4_6_7_8_9_10_prime) hfac

theorem npx1_2_3_4_6_8_10_prime : (347 : ℕ).Prime := by norm_num
theorem npx1_2_3_4_6_8_10_val : factSum {2, 3, 4, 6, 8, 10} = 3669872 := by decide
theorem npx1_2_3_4_6_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 8, 10}) := by
  have hd : 347 ^ 1 ∣ factSum {2, 3, 4, 6, 8, 10} ∧ ¬ 347 ^ 2 ∣ factSum {2, 3, 4, 6, 8, 10} := by
    rw [npx1_2_3_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 347) (npx1_2_3_4_6_8_10_prime) hfac

theorem npx1_2_3_4_7_8_9_prime : (17 : ℕ).Prime := by norm_num
theorem npx1_2_3_4_7_8_9_val : factSum {2, 3, 4, 7, 8, 9} = 408272 := by decide
theorem npx1_2_3_4_7_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 7, 8, 9}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 4, 7, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 7, 8, 9} := by
    rw [npx1_2_3_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx1_2_3_4_7_8_9_prime) hfac

theorem npx1_2_3_4_8_prime : (13 : ℕ).Prime := by norm_num
theorem npx1_2_3_4_8_val : factSum {2, 3, 4, 8} = 40352 := by decide
theorem npx1_2_3_4_8 : ¬ IsPowerful (factSum {2, 3, 4, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 4, 8} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 8} := by
    rw [npx1_2_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx1_2_3_4_8_prime) hfac

theorem npx1_2_3_5_6_7_10_prime : (31 : ℕ).Prime := by norm_num
theorem npx1_2_3_5_6_7_10_val : factSum {2, 3, 5, 6, 7, 10} = 3634688 := by decide
theorem npx1_2_3_5_6_7_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7, 10}) := by
  have hd : 31 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 10} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 10} := by
    rw [npx1_2_3_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx1_2_3_5_6_7_10_prime) hfac

theorem npx1_2_3_5_6_8_9_prime : (25253 : ℕ).Prime := by norm_num
theorem npx1_2_3_5_6_8_9_val : factSum {2, 3, 5, 6, 8, 9} = 404048 := by decide
theorem npx1_2_3_5_6_8_9 : ¬ IsPowerful (factSum {2, 3, 5, 6, 8, 9}) := by
  have hd : 25253 ^ 1 ∣ factSum {2, 3, 5, 6, 8, 9} ∧ ¬ 25253 ^ 2 ∣ factSum {2, 3, 5, 6, 8, 9} := by
    rw [npx1_2_3_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 25253) (npx1_2_3_5_6_8_9_prime) hfac

theorem npx1_2_3_5_7_prime : (17 : ℕ).Prime := by norm_num
theorem npx1_2_3_5_7_val : factSum {2, 3, 5, 7} = 5168 := by decide
theorem npx1_2_3_5_7 : ¬ IsPowerful (factSum {2, 3, 5, 7}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 5, 7} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 5, 7} := by
    rw [npx1_2_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx1_2_3_5_7_prime) hfac

theorem npx1_2_4_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_4_5_6_val : factSum {2, 4, 5, 6} = 866 := by decide
theorem npx1_2_4_5_6 : ¬ IsPowerful (factSum {2, 4, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6} := by
    rw [npx1_2_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_4_5_6_prime) hfac

theorem npx1_2_4_5_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_4_5_6_7_9_val : factSum {2, 4, 5, 6, 7, 9} = 368786 := by decide
theorem npx1_2_4_5_6_7_9 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 9} := by
    rw [npx1_2_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_4_5_6_7_9_prime) hfac

theorem npx1_2_4_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_4_8_9_10_val : factSum {2, 4, 8, 9, 10} = 4032026 := by decide
theorem npx1_2_4_8_9_10 : ¬ IsPowerful (factSum {2, 4, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 8, 9, 10} := by
    rw [npx1_2_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_4_8_9_10_prime) hfac

theorem npx1_2_5_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_5_7_9_10_val : factSum {2, 5, 7, 9, 10} = 3996842 := by decide
theorem npx1_2_5_7_9_10 : ¬ IsPowerful (factSum {2, 5, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 9, 10} := by
    rw [npx1_2_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_5_7_9_10_prime) hfac

theorem npx1_2_5_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_5_10_val : factSum {2, 5, 10} = 3628922 := by decide
theorem npx1_2_5_10 : ¬ IsPowerful (factSum {2, 5, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 10} := by
    rw [npx1_2_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_5_10_prime) hfac

theorem npx1_2_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_6_7_8_10_val : factSum {2, 6, 7, 8, 10} = 3674882 := by decide
theorem npx1_2_6_7_8_10 : ¬ IsPowerful (factSum {2, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 8, 10} := by
    rw [npx1_2_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_6_7_8_10_prime) hfac

theorem npx1_2_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_6_9_val : factSum {2, 6, 9} = 363602 := by decide
theorem npx1_2_6_9 : ¬ IsPowerful (factSum {2, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 9} := by
    rw [npx1_2_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_6_9_prime) hfac

theorem npx1_2_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_2_7_8_val : factSum {2, 7, 8} = 45362 := by decide
theorem npx1_2_7_8 : ¬ IsPowerful (factSum {2, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 8} := by
    rw [npx1_2_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_2_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_2_7_8_prime) hfac

theorem npx1_3_4_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_4_5_6_7_8_val : factSum {3, 4, 5, 6, 7, 8} = 46230 := by decide
theorem npx1_3_4_5_6_7_8 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 8} := by
    rw [npx1_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_4_5_6_7_8_prime) hfac

theorem npx1_3_4_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_4_7_9_10_val : factSum {3, 4, 7, 9, 10} = 3996750 := by decide
theorem npx1_3_4_7_9_10 : ¬ IsPowerful (factSum {3, 4, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 9, 10} := by
    rw [npx1_3_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_4_7_9_10_prime) hfac

theorem npx1_3_4_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_4_10_val : factSum {3, 4, 10} = 3628830 := by decide
theorem npx1_3_4_10 : ¬ IsPowerful (factSum {3, 4, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 10} := by
    rw [npx1_3_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_4_10_prime) hfac

theorem npx1_3_5_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_5_6_9_10_val : factSum {3, 5, 6, 9, 10} = 3992526 := by decide
theorem npx1_3_5_6_9_10 : ¬ IsPowerful (factSum {3, 5, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 9, 10} := by
    rw [npx1_3_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_5_6_9_10_prime) hfac

theorem npx1_3_5_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_5_7_8_10_val : factSum {3, 5, 7, 8, 10} = 3674286 := by decide
theorem npx1_3_5_7_8_10 : ¬ IsPowerful (factSum {3, 5, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 8, 10} := by
    rw [npx1_3_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_5_7_8_10_prime) hfac

theorem npx1_3_5_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_5_9_val : factSum {3, 5, 9} = 363006 := by decide
theorem npx1_3_5_9 : ¬ IsPowerful (factSum {3, 5, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 9} := by
    rw [npx1_3_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_5_9_prime) hfac

theorem npx1_3_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_6_7_8_9_val : factSum {3, 6, 7, 8, 9} = 408966 := by decide
theorem npx1_3_6_7_8_9 : ¬ IsPowerful (factSum {3, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 8, 9} := by
    rw [npx1_3_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_6_7_8_9_prime) hfac

theorem npx1_3_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx1_3_6_8_val : factSum {3, 6, 8} = 41046 := by decide
theorem npx1_3_6_8 : ¬ IsPowerful (factSum {3, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 8} := by
    rw [npx1_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx1_3_6_8_prime) hfac

theorem npx1_4_5_6_7_8_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx1_4_5_6_7_8_9_10_val : factSum {4, 5, 6, 7, 8, 9, 10} = 4037904 := by decide
theorem npx1_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {4, 5, 6, 7, 8, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {4, 5, 6, 7, 8, 9, 10} := by
    rw [npx1_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx1_4_5_6_7_8_9_10_prime) hfac

theorem npx1_4_5_6_8_10_prime : (12743 : ℕ).Prime := by norm_num
theorem npx1_4_5_6_8_10_val : factSum {4, 5, 6, 8, 10} = 3669984 := by decide
theorem npx1_4_5_6_8_10 : ¬ IsPowerful (factSum {4, 5, 6, 8, 10}) := by
  have hd : 12743 ^ 1 ∣ factSum {4, 5, 6, 8, 10} ∧ ¬ 12743 ^ 2 ∣ factSum {4, 5, 6, 8, 10} := by
    rw [npx1_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 12743) (npx1_4_5_6_8_10_prime) hfac

theorem npx1_4_5_7_8_9_prime : (709 : ℕ).Prime := by norm_num
theorem npx1_4_5_7_8_9_val : factSum {4, 5, 7, 8, 9} = 408384 := by decide
theorem npx1_4_5_7_8_9 : ¬ IsPowerful (factSum {4, 5, 7, 8, 9}) := by
  have hd : 709 ^ 1 ∣ factSum {4, 5, 7, 8, 9} ∧ ¬ 709 ^ 2 ∣ factSum {4, 5, 7, 8, 9} := by
    rw [npx1_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 709) (npx1_4_5_7_8_9_prime) hfac

theorem npx1_4_5_8_prime : (281 : ℕ).Prime := by norm_num
theorem npx1_4_5_8_val : factSum {4, 5, 8} = 40464 := by decide
theorem npx1_4_5_8 : ¬ IsPowerful (factSum {4, 5, 8}) := by
  have hd : 281 ^ 1 ∣ factSum {4, 5, 8} ∧ ¬ 281 ^ 2 ∣ factSum {4, 5, 8} := by
    rw [npx1_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 281) (npx1_4_5_8_prime) hfac

theorem npx1_4_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx1_4_6_7_val : factSum {4, 6, 7} = 5784 := by decide
theorem npx1_4_6_7 : ¬ IsPowerful (factSum {4, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7} := by
    rw [npx1_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx1_4_6_7_prime) hfac

theorem npx1_6_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx1_6_8_9_10_val : factSum {6, 8, 9, 10} = 4032720 := by decide
theorem npx1_6_8_9_10 : ¬ IsPowerful (factSum {6, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 8, 9, 10} := by
    rw [npx1_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx1_6_8_9_10_prime) hfac

theorem npx1_7_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx1_7_10_val : factSum {7, 10} = 3633840 := by decide
theorem npx1_7_10 : ¬ IsPowerful (factSum {7, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 10} ∧ ¬ 5 ^ 2 ∣ factSum {7, 10} := by
    rw [npx1_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx1_7_10_prime) hfac

theorem npx1_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx1_8_9_val : factSum {8, 9} = 403200 := by decide
theorem npx1_8_9 : ¬ IsPowerful (factSum {8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {8, 9} := by
    rw [npx1_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx1_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx1_8_9_prime) hfac

/-- Shard 1: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_1_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 1)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_1 := by
  decide

/-- Every member of `excluded10_1` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_1 :
    ∀ S ∈ excluded10_1, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_1, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx1_1_2_3_4_5_7_8_9_10
  · subst h; exact npx1_1_2_3_4_5_8_10
  · subst h; exact npx1_1_2_3_4_6_7_10
  · subst h; exact npx1_1_2_3_4_6_8_9
  · subst h; exact npx1_1_2_3_4_7
  · subst h; exact npx1_1_2_3_5_6
  · subst h; exact npx1_1_2_3_5_6_7_9
  · subst h; exact npx1_1_2_3_8_9_10
  · subst h; exact npx1_1_2_4_5_6_7_8
  · subst h; exact npx1_1_2_4_7_9_10
  · subst h; exact npx1_1_2_4_10
  · subst h; exact npx1_1_2_5_6_9_10
  · subst h; exact npx1_1_2_5_7_8_10
  · subst h; exact npx1_1_2_5_9
  · subst h; exact npx1_1_2_6_7_8_9
  · subst h; exact npx1_1_2_6_8
  · subst h; exact npx1_1_3_4_6_9_10
  · subst h; exact npx1_1_3_4_7_8_10
  · subst h; exact npx1_1_3_4_9
  · subst h; exact npx1_1_3_5_6_7_8_9_10
  · subst h; exact npx1_1_3_5_6_8_10
  · subst h; exact npx1_1_3_5_7_8_9
  · subst h; exact npx1_1_3_5_8
  · subst h; exact npx1_1_3_6_7
  · subst h; exact npx1_1_4_5_6_7_10
  · subst h; exact npx1_1_4_5_6_8_9
  · subst h; exact npx1_1_4_5_7
  · subst h; exact npx1_1_5_8_9_10
  · subst h; exact npx1_1_6_7_9_10
  · subst h; exact npx1_1_6_10
  · subst h; exact npx1_1_7_9
  · subst h; exact npx1_2_3_4_5_9_10
  · subst h; exact npx1_2_3_4_6_7_8_9_10
  · subst h; exact npx1_2_3_4_6_8_10
  · subst h; exact npx1_2_3_4_7_8_9
  · subst h; exact npx1_2_3_4_8
  · subst h; exact npx1_2_3_5_6_7_10
  · subst h; exact npx1_2_3_5_6_8_9
  · subst h; exact npx1_2_3_5_7
  · subst h; exact npx1_2_4_5_6
  · subst h; exact npx1_2_4_5_6_7_9
  · subst h; exact npx1_2_4_8_9_10
  · subst h; exact npx1_2_5_7_9_10
  · subst h; exact npx1_2_5_10
  · subst h; exact npx1_2_6_7_8_10
  · subst h; exact npx1_2_6_9
  · subst h; exact npx1_2_7_8
  · subst h; exact npx1_3_4_5_6_7_8
  · subst h; exact npx1_3_4_7_9_10
  · subst h; exact npx1_3_4_10
  · subst h; exact npx1_3_5_6_9_10
  · subst h; exact npx1_3_5_7_8_10
  · subst h; exact npx1_3_5_9
  · subst h; exact npx1_3_6_7_8_9
  · subst h; exact npx1_3_6_8
  · subst h; exact npx1_4_5_6_7_8_9_10
  · subst h; exact npx1_4_5_6_8_10
  · subst h; exact npx1_4_5_7_8_9
  · subst h; exact npx1_4_5_8
  · subst h; exact npx1_4_6_7
  · subst h; exact npx1_6_8_9_10
  · subst h; exact npx1_7_10
  · subst h; exact npx1_8_9

/-- Shard 1: powerfulness forces membership in the twenty-three. -/
theorem shard_1 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 1)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_1_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_1 S hex)

/-! ## Shard 2: `S.sum % 16 = 2` -/

/-- The excluded members of shard 2. -/
def excluded10_2 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 9, 10},
   {1, 2, 3, 4, 6, 7, 8, 9, 10},
   {1, 2, 3, 4, 6, 8, 10},
   {1, 2, 3, 4, 7, 8, 9},
   {1, 2, 3, 4, 8},
   {1, 2, 3, 5, 6, 7, 10},
   {1, 2, 3, 5, 6, 8, 9},
   {1, 2, 3, 5, 7},
   {1, 2, 4, 5, 6},
   {1, 2, 4, 5, 6, 7, 9},
   {1, 2, 4, 8, 9, 10},
   {1, 2, 5, 7, 9, 10},
   {1, 2, 5, 10},
   {1, 2, 6, 7, 8, 10},
   {1, 2, 6, 9},
   {1, 2, 7, 8},
   {1, 3, 4, 5, 6, 7, 8},
   {1, 3, 4, 7, 9, 10},
   {1, 3, 4, 10},
   {1, 3, 5, 6, 9, 10},
   {1, 3, 5, 7, 8, 10},
   {1, 3, 5, 9},
   {1, 3, 6, 7, 8, 9},
   {1, 3, 6, 8},
   {1, 4, 5, 6, 7, 8, 9, 10},
   {1, 4, 5, 6, 8, 10},
   {1, 4, 5, 7, 8, 9},
   {1, 4, 5, 8},
   {1, 4, 6, 7},
   {1, 6, 8, 9, 10},
   {1, 7, 10},
   {1, 8, 9},
   {2},
   {2, 3, 4, 6, 9, 10},
   {2, 3, 4, 7, 8, 10},
   {2, 3, 4, 9},
   {2, 3, 5, 6, 7, 8, 9, 10},
   {2, 3, 5, 6, 8, 10},
   {2, 3, 5, 7, 8, 9},
   {2, 3, 5, 8},
   {2, 3, 6, 7},
   {2, 4, 5, 6, 7, 10},
   {2, 4, 5, 6, 8, 9},
   {2, 4, 5, 7},
   {2, 5, 8, 9, 10},
   {2, 6, 7, 9, 10},
   {2, 6, 10},
   {2, 7, 9},
   {3, 4, 5, 6},
   {3, 4, 5, 6, 7, 9},
   {3, 4, 8, 9, 10},
   {3, 5, 7, 9, 10},
   {3, 5, 10},
   {3, 6, 7, 8, 10},
   {3, 6, 9},
   {3, 7, 8},
   {4, 5, 6, 9, 10},
   {4, 5, 7, 8, 10},
   {4, 5, 9},
   {4, 6, 7, 8, 9},
   {4, 6, 8},
   {5, 6, 7},
   {7, 8, 9, 10},
   {8, 10}}

theorem npx2_1_2_3_4_5_9_10_prime : (71 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_4_5_9_10_val : factSum {1, 2, 3, 4, 5, 9, 10} = 3991833 := by decide
theorem npx2_1_2_3_4_5_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 9, 10}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 9, 10} := by
    rw [npx2_1_2_3_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx2_1_2_3_4_5_9_10_prime) hfac

theorem npx2_1_2_3_4_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_4_6_7_8_9_10_val : factSum {1, 2, 3, 4, 6, 7, 8, 9, 10} = 4037793 := by decide
theorem npx2_1_2_3_4_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 8, 9, 10} := by
    rw [npx2_1_2_3_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_4_6_7_8_9_10_prime) hfac

theorem npx2_1_2_3_4_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_4_6_8_10_val : factSum {1, 2, 3, 4, 6, 8, 10} = 3669873 := by decide
theorem npx2_1_2_3_4_6_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 8, 10} := by
    rw [npx2_1_2_3_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_4_6_8_10_prime) hfac

theorem npx2_1_2_3_4_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_4_7_8_9_val : factSum {1, 2, 3, 4, 7, 8, 9} = 408273 := by decide
theorem npx2_1_2_3_4_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 8, 9} := by
    rw [npx2_1_2_3_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_4_7_8_9_prime) hfac

theorem npx2_1_2_3_4_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_4_8_val : factSum {1, 2, 3, 4, 8} = 40353 := by decide
theorem npx2_1_2_3_4_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 8} := by
    rw [npx2_1_2_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_4_8_prime) hfac

theorem npx2_1_2_3_5_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_5_6_7_10_val : factSum {1, 2, 3, 5, 6, 7, 10} = 3634689 := by decide
theorem npx2_1_2_3_5_6_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 10} := by
    rw [npx2_1_2_3_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_5_6_7_10_prime) hfac

theorem npx2_1_2_3_5_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_5_6_8_9_val : factSum {1, 2, 3, 5, 6, 8, 9} = 404049 := by decide
theorem npx2_1_2_3_5_6_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 8, 9} := by
    rw [npx2_1_2_3_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_5_6_8_9_prime) hfac

theorem npx2_1_2_3_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_3_5_7_val : factSum {1, 2, 3, 5, 7} = 5169 := by decide
theorem npx2_1_2_3_5_7 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7} := by
    rw [npx2_1_2_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_3_5_7_prime) hfac

theorem npx2_1_2_4_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_4_5_6_val : factSum {1, 2, 4, 5, 6} = 867 := by decide
theorem npx2_1_2_4_5_6 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6} := by
    rw [npx2_1_2_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_4_5_6_prime) hfac

theorem npx2_1_2_4_5_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_4_5_6_7_9_val : factSum {1, 2, 4, 5, 6, 7, 9} = 368787 := by decide
theorem npx2_1_2_4_5_6_7_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 9} := by
    rw [npx2_1_2_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_4_5_6_7_9_prime) hfac

theorem npx2_1_2_4_8_9_10_prime : (448003 : ℕ).Prime := by norm_num
theorem npx2_1_2_4_8_9_10_val : factSum {1, 2, 4, 8, 9, 10} = 4032027 := by decide
theorem npx2_1_2_4_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 8, 9, 10}) := by
  have hd : 448003 ^ 1 ∣ factSum {1, 2, 4, 8, 9, 10} ∧ ¬ 448003 ^ 2 ∣ factSum {1, 2, 4, 8, 9, 10} := by
    rw [npx2_1_2_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 448003) (npx2_1_2_4_8_9_10_prime) hfac

theorem npx2_1_2_5_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_5_7_9_10_val : factSum {1, 2, 5, 7, 9, 10} = 3996843 := by decide
theorem npx2_1_2_5_7_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 9, 10} := by
    rw [npx2_1_2_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_5_7_9_10_prime) hfac

theorem npx2_1_2_5_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_5_10_val : factSum {1, 2, 5, 10} = 3628923 := by decide
theorem npx2_1_2_5_10 : ¬ IsPowerful (factSum {1, 2, 5, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 10} := by
    rw [npx2_1_2_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_5_10_prime) hfac

theorem npx2_1_2_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_6_7_8_10_val : factSum {1, 2, 6, 7, 8, 10} = 3674883 := by decide
theorem npx2_1_2_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 8, 10} := by
    rw [npx2_1_2_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_6_7_8_10_prime) hfac

theorem npx2_1_2_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_6_9_val : factSum {1, 2, 6, 9} = 363603 := by decide
theorem npx2_1_2_6_9 : ¬ IsPowerful (factSum {1, 2, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 9} := by
    rw [npx2_1_2_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_6_9_prime) hfac

theorem npx2_1_2_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_1_2_7_8_val : factSum {1, 2, 7, 8} = 45363 := by decide
theorem npx2_1_2_7_8 : ¬ IsPowerful (factSum {1, 2, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 8} := by
    rw [npx2_1_2_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_2_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_1_2_7_8_prime) hfac

theorem npx2_1_3_4_5_6_7_8_prime : (83 : ℕ).Prime := by norm_num
theorem npx2_1_3_4_5_6_7_8_val : factSum {1, 3, 4, 5, 6, 7, 8} = 46231 := by decide
theorem npx2_1_3_4_5_6_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 8}) := by
  have hd : 83 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8} ∧ ¬ 83 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8} := by
    rw [npx2_1_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 83) (npx2_1_3_4_5_6_7_8_prime) hfac

theorem npx2_1_3_4_7_9_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx2_1_3_4_7_9_10_val : factSum {1, 3, 4, 7, 9, 10} = 3996751 := by decide
theorem npx2_1_3_4_7_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 7, 9, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 4, 7, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 7, 9, 10} := by
    rw [npx2_1_3_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx2_1_3_4_7_9_10_prime) hfac

theorem npx2_1_3_4_10_prime : (131 : ℕ).Prime := by norm_num
theorem npx2_1_3_4_10_val : factSum {1, 3, 4, 10} = 3628831 := by decide
theorem npx2_1_3_4_10 : ¬ IsPowerful (factSum {1, 3, 4, 10}) := by
  have hd : 131 ^ 1 ∣ factSum {1, 3, 4, 10} ∧ ¬ 131 ^ 2 ∣ factSum {1, 3, 4, 10} := by
    rw [npx2_1_3_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 131) (npx2_1_3_4_10_prime) hfac

theorem npx2_1_3_5_6_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx2_1_3_5_6_9_10_val : factSum {1, 3, 5, 6, 9, 10} = 3992527 := by decide
theorem npx2_1_3_5_6_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 9, 10} := by
    rw [npx2_1_3_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx2_1_3_5_6_9_10_prime) hfac

theorem npx2_1_3_5_7_8_10_prime : (3674287 : ℕ).Prime := by norm_num
theorem npx2_1_3_5_7_8_10_val : factSum {1, 3, 5, 7, 8, 10} = 3674287 := by decide
theorem npx2_1_3_5_7_8_10 : ¬ IsPowerful (factSum {1, 3, 5, 7, 8, 10}) := by
  have hd : 3674287 ^ 1 ∣ factSum {1, 3, 5, 7, 8, 10} ∧ ¬ 3674287 ^ 2 ∣ factSum {1, 3, 5, 7, 8, 10} := by
    rw [npx2_1_3_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3674287) (npx2_1_3_5_7_8_10_prime) hfac

theorem npx2_1_3_5_9_prime : (37 : ℕ).Prime := by norm_num
theorem npx2_1_3_5_9_val : factSum {1, 3, 5, 9} = 363007 := by decide
theorem npx2_1_3_5_9 : ¬ IsPowerful (factSum {1, 3, 5, 9}) := by
  have hd : 37 ^ 1 ∣ factSum {1, 3, 5, 9} ∧ ¬ 37 ^ 2 ∣ factSum {1, 3, 5, 9} := by
    rw [npx2_1_3_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx2_1_3_5_9_prime) hfac

theorem npx2_1_3_6_7_8_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx2_1_3_6_7_8_9_val : factSum {1, 3, 6, 7, 8, 9} = 408967 := by decide
theorem npx2_1_3_6_7_8_9 : ¬ IsPowerful (factSum {1, 3, 6, 7, 8, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 6, 7, 8, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 6, 7, 8, 9} := by
    rw [npx2_1_3_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx2_1_3_6_7_8_9_prime) hfac

theorem npx2_1_3_6_8_prime : (41047 : ℕ).Prime := by norm_num
theorem npx2_1_3_6_8_val : factSum {1, 3, 6, 8} = 41047 := by decide
theorem npx2_1_3_6_8 : ¬ IsPowerful (factSum {1, 3, 6, 8}) := by
  have hd : 41047 ^ 1 ∣ factSum {1, 3, 6, 8} ∧ ¬ 41047 ^ 2 ∣ factSum {1, 3, 6, 8} := by
    rw [npx2_1_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41047) (npx2_1_3_6_8_prime) hfac

theorem npx2_1_4_5_6_7_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_1_4_5_6_7_8_9_10_val : factSum {1, 4, 5, 6, 7, 8, 9, 10} = 4037905 := by decide
theorem npx2_1_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx2_1_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_1_4_5_6_7_8_9_10_prime) hfac

theorem npx2_1_4_5_6_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_1_4_5_6_8_10_val : factSum {1, 4, 5, 6, 8, 10} = 3669985 := by decide
theorem npx2_1_4_5_6_8_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 8, 10} := by
    rw [npx2_1_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_1_4_5_6_8_10_prime) hfac

theorem npx2_1_4_5_7_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_1_4_5_7_8_9_val : factSum {1, 4, 5, 7, 8, 9} = 408385 := by decide
theorem npx2_1_4_5_7_8_9 : ¬ IsPowerful (factSum {1, 4, 5, 7, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 8, 9} := by
    rw [npx2_1_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_1_4_5_7_8_9_prime) hfac

theorem npx2_1_4_5_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_1_4_5_8_val : factSum {1, 4, 5, 8} = 40465 := by decide
theorem npx2_1_4_5_8 : ¬ IsPowerful (factSum {1, 4, 5, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 8} := by
    rw [npx2_1_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_1_4_5_8_prime) hfac

theorem npx2_1_4_6_7_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_1_4_6_7_val : factSum {1, 4, 6, 7} = 5785 := by decide
theorem npx2_1_4_6_7 : ¬ IsPowerful (factSum {1, 4, 6, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7} := by
    rw [npx2_1_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_1_4_6_7_prime) hfac

theorem npx2_1_6_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx2_1_6_8_9_10_val : factSum {1, 6, 8, 9, 10} = 4032721 := by decide
theorem npx2_1_6_8_9_10 : ¬ IsPowerful (factSum {1, 6, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8, 9, 10} := by
    rw [npx2_1_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx2_1_6_8_9_10_prime) hfac

theorem npx2_1_7_10_prime : (1087 : ℕ).Prime := by norm_num
theorem npx2_1_7_10_val : factSum {1, 7, 10} = 3633841 := by decide
theorem npx2_1_7_10 : ¬ IsPowerful (factSum {1, 7, 10}) := by
  have hd : 1087 ^ 1 ∣ factSum {1, 7, 10} ∧ ¬ 1087 ^ 2 ∣ factSum {1, 7, 10} := by
    rw [npx2_1_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1087) (npx2_1_7_10_prime) hfac

theorem npx2_1_8_9_prime : (191 : ℕ).Prime := by norm_num
theorem npx2_1_8_9_val : factSum {1, 8, 9} = 403201 := by decide
theorem npx2_1_8_9 : ¬ IsPowerful (factSum {1, 8, 9}) := by
  have hd : 191 ^ 1 ∣ factSum {1, 8, 9} ∧ ¬ 191 ^ 2 ∣ factSum {1, 8, 9} := by
    rw [npx2_1_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_1_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 191) (npx2_1_8_9_prime) hfac

theorem npx2_2_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_val : factSum {2} = 2 := by decide
theorem npx2_2 : ¬ IsPowerful (factSum {2}) := by
  have hd : 2 ^ 1 ∣ factSum {2} ∧ ¬ 2 ^ 2 ∣ factSum {2} := by
    rw [npx2_2_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_prime) hfac

theorem npx2_2_3_4_6_9_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx2_2_3_4_6_9_10_val : factSum {2, 3, 4, 6, 9, 10} = 3992432 := by decide
theorem npx2_2_3_4_6_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 9, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {2, 3, 4, 6, 9, 10} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 6, 9, 10} := by
    rw [npx2_2_3_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx2_2_3_4_6_9_10_prime) hfac

theorem npx2_2_3_4_7_8_10_prime : (229637 : ℕ).Prime := by norm_num
theorem npx2_2_3_4_7_8_10_val : factSum {2, 3, 4, 7, 8, 10} = 3674192 := by decide
theorem npx2_2_3_4_7_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 7, 8, 10}) := by
  have hd : 229637 ^ 1 ∣ factSum {2, 3, 4, 7, 8, 10} ∧ ¬ 229637 ^ 2 ∣ factSum {2, 3, 4, 7, 8, 10} := by
    rw [npx2_2_3_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 229637) (npx2_2_3_4_7_8_10_prime) hfac

theorem npx2_2_3_4_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx2_2_3_4_9_val : factSum {2, 3, 4, 9} = 362912 := by decide
theorem npx2_2_3_4_9 : ¬ IsPowerful (factSum {2, 3, 4, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 9} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 9} := by
    rw [npx2_2_3_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx2_2_3_4_9_prime) hfac

theorem npx2_2_3_5_6_7_8_9_10_prime : (15773 : ℕ).Prime := by norm_num
theorem npx2_2_3_5_6_7_8_9_10_val : factSum {2, 3, 5, 6, 7, 8, 9, 10} = 4037888 := by decide
theorem npx2_2_3_5_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7, 8, 9, 10}) := by
  have hd : 15773 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 8, 9, 10} ∧ ¬ 15773 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 8, 9, 10} := by
    rw [npx2_2_3_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 15773) (npx2_2_3_5_6_7_8_9_10_prime) hfac

theorem npx2_2_3_5_6_8_10_prime : (229373 : ℕ).Prime := by norm_num
theorem npx2_2_3_5_6_8_10_val : factSum {2, 3, 5, 6, 8, 10} = 3669968 := by decide
theorem npx2_2_3_5_6_8_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 8, 10}) := by
  have hd : 229373 ^ 1 ∣ factSum {2, 3, 5, 6, 8, 10} ∧ ¬ 229373 ^ 2 ∣ factSum {2, 3, 5, 6, 8, 10} := by
    rw [npx2_2_3_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 229373) (npx2_2_3_5_6_8_10_prime) hfac

theorem npx2_2_3_5_7_8_9_prime : (25523 : ℕ).Prime := by norm_num
theorem npx2_2_3_5_7_8_9_val : factSum {2, 3, 5, 7, 8, 9} = 408368 := by decide
theorem npx2_2_3_5_7_8_9 : ¬ IsPowerful (factSum {2, 3, 5, 7, 8, 9}) := by
  have hd : 25523 ^ 1 ∣ factSum {2, 3, 5, 7, 8, 9} ∧ ¬ 25523 ^ 2 ∣ factSum {2, 3, 5, 7, 8, 9} := by
    rw [npx2_2_3_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 25523) (npx2_2_3_5_7_8_9_prime) hfac

theorem npx2_2_3_5_8_prime : (79 : ℕ).Prime := by norm_num
theorem npx2_2_3_5_8_val : factSum {2, 3, 5, 8} = 40448 := by decide
theorem npx2_2_3_5_8 : ¬ IsPowerful (factSum {2, 3, 5, 8}) := by
  have hd : 79 ^ 1 ∣ factSum {2, 3, 5, 8} ∧ ¬ 79 ^ 2 ∣ factSum {2, 3, 5, 8} := by
    rw [npx2_2_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx2_2_3_5_8_prime) hfac

theorem npx2_2_3_6_7_prime : (7 : ℕ).Prime := by norm_num
theorem npx2_2_3_6_7_val : factSum {2, 3, 6, 7} = 5768 := by decide
theorem npx2_2_3_6_7 : ¬ IsPowerful (factSum {2, 3, 6, 7}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7} := by
    rw [npx2_2_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx2_2_3_6_7_prime) hfac

theorem npx2_2_4_5_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_4_5_6_7_10_val : factSum {2, 4, 5, 6, 7, 10} = 3634706 := by decide
theorem npx2_2_4_5_6_7_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 10} := by
    rw [npx2_2_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_4_5_6_7_10_prime) hfac

theorem npx2_2_4_5_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_4_5_6_8_9_val : factSum {2, 4, 5, 6, 8, 9} = 404066 := by decide
theorem npx2_2_4_5_6_8_9 : ¬ IsPowerful (factSum {2, 4, 5, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 8, 9} := by
    rw [npx2_2_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_4_5_6_8_9_prime) hfac

theorem npx2_2_4_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_4_5_7_val : factSum {2, 4, 5, 7} = 5186 := by decide
theorem npx2_2_4_5_7 : ¬ IsPowerful (factSum {2, 4, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7} := by
    rw [npx2_2_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_4_5_7_prime) hfac

theorem npx2_2_5_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_5_8_9_10_val : factSum {2, 5, 8, 9, 10} = 4032122 := by decide
theorem npx2_2_5_8_9_10 : ¬ IsPowerful (factSum {2, 5, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 8, 9, 10} := by
    rw [npx2_2_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_5_8_9_10_prime) hfac

theorem npx2_2_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_6_7_9_10_val : factSum {2, 6, 7, 9, 10} = 3997442 := by decide
theorem npx2_2_6_7_9_10 : ¬ IsPowerful (factSum {2, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 9, 10} := by
    rw [npx2_2_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_6_7_9_10_prime) hfac

theorem npx2_2_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_6_10_val : factSum {2, 6, 10} = 3629522 := by decide
theorem npx2_2_6_10 : ¬ IsPowerful (factSum {2, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 10} := by
    rw [npx2_2_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_6_10_prime) hfac

theorem npx2_2_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_2_7_9_val : factSum {2, 7, 9} = 367922 := by decide
theorem npx2_2_7_9 : ¬ IsPowerful (factSum {2, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 9} := by
    rw [npx2_2_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_2_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_2_7_9_prime) hfac

theorem npx2_3_4_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_4_5_6_val : factSum {3, 4, 5, 6} = 870 := by decide
theorem npx2_3_4_5_6 : ¬ IsPowerful (factSum {3, 4, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6} := by
    rw [npx2_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_4_5_6_prime) hfac

theorem npx2_3_4_5_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_4_5_6_7_9_val : factSum {3, 4, 5, 6, 7, 9} = 368790 := by decide
theorem npx2_3_4_5_6_7_9 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 9} := by
    rw [npx2_3_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_4_5_6_7_9_prime) hfac

theorem npx2_3_4_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_4_8_9_10_val : factSum {3, 4, 8, 9, 10} = 4032030 := by decide
theorem npx2_3_4_8_9_10 : ¬ IsPowerful (factSum {3, 4, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 8, 9, 10} := by
    rw [npx2_3_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_4_8_9_10_prime) hfac

theorem npx2_3_5_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_5_7_9_10_val : factSum {3, 5, 7, 9, 10} = 3996846 := by decide
theorem npx2_3_5_7_9_10 : ¬ IsPowerful (factSum {3, 5, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 9, 10} := by
    rw [npx2_3_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_5_7_9_10_prime) hfac

theorem npx2_3_5_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_5_10_val : factSum {3, 5, 10} = 3628926 := by decide
theorem npx2_3_5_10 : ¬ IsPowerful (factSum {3, 5, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 10} := by
    rw [npx2_3_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_5_10_prime) hfac

theorem npx2_3_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_6_7_8_10_val : factSum {3, 6, 7, 8, 10} = 3674886 := by decide
theorem npx2_3_6_7_8_10 : ¬ IsPowerful (factSum {3, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 8, 10} := by
    rw [npx2_3_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_6_7_8_10_prime) hfac

theorem npx2_3_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_6_9_val : factSum {3, 6, 9} = 363606 := by decide
theorem npx2_3_6_9 : ¬ IsPowerful (factSum {3, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 9} := by
    rw [npx2_3_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_6_9_prime) hfac

theorem npx2_3_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx2_3_7_8_val : factSum {3, 7, 8} = 45366 := by decide
theorem npx2_3_7_8 : ¬ IsPowerful (factSum {3, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 8} := by
    rw [npx2_3_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_3_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx2_3_7_8_prime) hfac

theorem npx2_4_5_6_9_10_prime : (4621 : ℕ).Prime := by norm_num
theorem npx2_4_5_6_9_10_val : factSum {4, 5, 6, 9, 10} = 3992544 := by decide
theorem npx2_4_5_6_9_10 : ¬ IsPowerful (factSum {4, 5, 6, 9, 10}) := by
  have hd : 4621 ^ 1 ∣ factSum {4, 5, 6, 9, 10} ∧ ¬ 4621 ^ 2 ∣ factSum {4, 5, 6, 9, 10} := by
    rw [npx2_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4621) (npx2_4_5_6_9_10_prime) hfac

theorem npx2_4_5_7_8_10_prime : (6379 : ℕ).Prime := by norm_num
theorem npx2_4_5_7_8_10_val : factSum {4, 5, 7, 8, 10} = 3674304 := by decide
theorem npx2_4_5_7_8_10 : ¬ IsPowerful (factSum {4, 5, 7, 8, 10}) := by
  have hd : 6379 ^ 1 ∣ factSum {4, 5, 7, 8, 10} ∧ ¬ 6379 ^ 2 ∣ factSum {4, 5, 7, 8, 10} := by
    rw [npx2_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 6379) (npx2_4_5_7_8_10_prime) hfac

theorem npx2_4_5_9_prime : (2521 : ℕ).Prime := by norm_num
theorem npx2_4_5_9_val : factSum {4, 5, 9} = 363024 := by decide
theorem npx2_4_5_9 : ¬ IsPowerful (factSum {4, 5, 9}) := by
  have hd : 2521 ^ 1 ∣ factSum {4, 5, 9} ∧ ¬ 2521 ^ 2 ∣ factSum {4, 5, 9} := by
    rw [npx2_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2521) (npx2_4_5_9_prime) hfac

theorem npx2_4_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_4_6_7_8_9_val : factSum {4, 6, 7, 8, 9} = 408984 := by decide
theorem npx2_4_6_7_8_9 : ¬ IsPowerful (factSum {4, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 8, 9} := by
    rw [npx2_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_4_6_7_8_9_prime) hfac

theorem npx2_4_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_4_6_8_val : factSum {4, 6, 8} = 41064 := by decide
theorem npx2_4_6_8 : ¬ IsPowerful (factSum {4, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 8} := by
    rw [npx2_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_4_6_8_prime) hfac

theorem npx2_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx2_5_6_7_val : factSum {5, 6, 7} = 5880 := by decide
theorem npx2_5_6_7 : ¬ IsPowerful (factSum {5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7} := by
    rw [npx2_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx2_5_6_7_prime) hfac

theorem npx2_7_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_7_8_9_10_val : factSum {7, 8, 9, 10} = 4037040 := by decide
theorem npx2_7_8_9_10 : ¬ IsPowerful (factSum {7, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {7, 8, 9, 10} := by
    rw [npx2_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_7_8_9_10_prime) hfac

theorem npx2_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx2_8_10_val : factSum {8, 10} = 3669120 := by decide
theorem npx2_8_10 : ¬ IsPowerful (factSum {8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {8, 10} := by
    rw [npx2_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx2_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx2_8_10_prime) hfac

/-- Shard 2: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_2_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 2)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_2 := by
  decide

/-- Every member of `excluded10_2` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_2 :
    ∀ S ∈ excluded10_2, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_2, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx2_1_2_3_4_5_9_10
  · subst h; exact npx2_1_2_3_4_6_7_8_9_10
  · subst h; exact npx2_1_2_3_4_6_8_10
  · subst h; exact npx2_1_2_3_4_7_8_9
  · subst h; exact npx2_1_2_3_4_8
  · subst h; exact npx2_1_2_3_5_6_7_10
  · subst h; exact npx2_1_2_3_5_6_8_9
  · subst h; exact npx2_1_2_3_5_7
  · subst h; exact npx2_1_2_4_5_6
  · subst h; exact npx2_1_2_4_5_6_7_9
  · subst h; exact npx2_1_2_4_8_9_10
  · subst h; exact npx2_1_2_5_7_9_10
  · subst h; exact npx2_1_2_5_10
  · subst h; exact npx2_1_2_6_7_8_10
  · subst h; exact npx2_1_2_6_9
  · subst h; exact npx2_1_2_7_8
  · subst h; exact npx2_1_3_4_5_6_7_8
  · subst h; exact npx2_1_3_4_7_9_10
  · subst h; exact npx2_1_3_4_10
  · subst h; exact npx2_1_3_5_6_9_10
  · subst h; exact npx2_1_3_5_7_8_10
  · subst h; exact npx2_1_3_5_9
  · subst h; exact npx2_1_3_6_7_8_9
  · subst h; exact npx2_1_3_6_8
  · subst h; exact npx2_1_4_5_6_7_8_9_10
  · subst h; exact npx2_1_4_5_6_8_10
  · subst h; exact npx2_1_4_5_7_8_9
  · subst h; exact npx2_1_4_5_8
  · subst h; exact npx2_1_4_6_7
  · subst h; exact npx2_1_6_8_9_10
  · subst h; exact npx2_1_7_10
  · subst h; exact npx2_1_8_9
  · subst h; exact npx2_2
  · subst h; exact npx2_2_3_4_6_9_10
  · subst h; exact npx2_2_3_4_7_8_10
  · subst h; exact npx2_2_3_4_9
  · subst h; exact npx2_2_3_5_6_7_8_9_10
  · subst h; exact npx2_2_3_5_6_8_10
  · subst h; exact npx2_2_3_5_7_8_9
  · subst h; exact npx2_2_3_5_8
  · subst h; exact npx2_2_3_6_7
  · subst h; exact npx2_2_4_5_6_7_10
  · subst h; exact npx2_2_4_5_6_8_9
  · subst h; exact npx2_2_4_5_7
  · subst h; exact npx2_2_5_8_9_10
  · subst h; exact npx2_2_6_7_9_10
  · subst h; exact npx2_2_6_10
  · subst h; exact npx2_2_7_9
  · subst h; exact npx2_3_4_5_6
  · subst h; exact npx2_3_4_5_6_7_9
  · subst h; exact npx2_3_4_8_9_10
  · subst h; exact npx2_3_5_7_9_10
  · subst h; exact npx2_3_5_10
  · subst h; exact npx2_3_6_7_8_10
  · subst h; exact npx2_3_6_9
  · subst h; exact npx2_3_7_8
  · subst h; exact npx2_4_5_6_9_10
  · subst h; exact npx2_4_5_7_8_10
  · subst h; exact npx2_4_5_9
  · subst h; exact npx2_4_6_7_8_9
  · subst h; exact npx2_4_6_8
  · subst h; exact npx2_5_6_7
  · subst h; exact npx2_7_8_9_10
  · subst h; exact npx2_8_10

/-- Shard 2: powerfulness forces membership in the twenty-three. -/
theorem shard_2 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 2)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_2_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_2 S hex)

/-! ## Shard 3: `S.sum % 16 = 3` -/

/-- The excluded members of shard 3. -/
def excluded10_3 : Finset (Finset ℕ) :=
  {{1, 2},
   {1, 2, 3, 4, 6, 9, 10},
   {1, 2, 3, 4, 7, 8, 10},
   {1, 2, 3, 4, 9},
   {1, 2, 3, 5, 6, 7, 8, 9, 10},
   {1, 2, 3, 5, 6, 8, 10},
   {1, 2, 3, 5, 7, 8, 9},
   {1, 2, 3, 5, 8},
   {1, 2, 3, 6, 7},
   {1, 2, 4, 5, 6, 7, 10},
   {1, 2, 4, 5, 6, 8, 9},
   {1, 2, 4, 5, 7},
   {1, 2, 5, 8, 9, 10},
   {1, 2, 6, 7, 9, 10},
   {1, 2, 6, 10},
   {1, 2, 7, 9},
   {1, 3, 4, 5, 6},
   {1, 3, 4, 5, 6, 7, 9},
   {1, 3, 4, 8, 9, 10},
   {1, 3, 5, 7, 9, 10},
   {1, 3, 5, 10},
   {1, 3, 6, 7, 8, 10},
   {1, 3, 6, 9},
   {1, 3, 7, 8},
   {1, 4, 5, 6, 9, 10},
   {1, 4, 5, 7, 8, 10},
   {1, 4, 5, 9},
   {1, 4, 6, 7, 8, 9},
   {1, 4, 6, 8},
   {1, 5, 6, 7},
   {1, 7, 8, 9, 10},
   {1, 8, 10},
   {2, 3, 4, 5, 6, 7, 8},
   {2, 3, 4, 7, 9, 10},
   {2, 3, 4, 10},
   {2, 3, 5, 6, 9, 10},
   {2, 3, 5, 7, 8, 10},
   {2, 3, 5, 9},
   {2, 3, 6, 7, 8, 9},
   {2, 3, 6, 8},
   {2, 4, 5, 6, 7, 8, 9, 10},
   {2, 4, 5, 6, 8, 10},
   {2, 4, 5, 7, 8, 9},
   {2, 4, 5, 8},
   {2, 4, 6, 7},
   {2, 6, 8, 9, 10},
   {2, 7, 10},
   {2, 8, 9},
   {3},
   {3, 4, 5, 6, 7, 10},
   {3, 4, 5, 6, 8, 9},
   {3, 4, 5, 7},
   {3, 5, 8, 9, 10},
   {3, 6, 7, 9, 10},
   {3, 6, 10},
   {3, 7, 9},
   {4, 5, 7, 9, 10},
   {4, 5, 10},
   {4, 6, 7, 8, 10},
   {4, 6, 9},
   {4, 7, 8},
   {5, 6, 7, 8, 9},
   {5, 6, 8},
   {9, 10}}

theorem npx3_1_2_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_val : factSum {1, 2} = 3 := by decide
theorem npx3_1_2 : ¬ IsPowerful (factSum {1, 2}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2} := by
    rw [npx3_1_2_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_prime) hfac

theorem npx3_1_2_3_4_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_4_6_9_10_val : factSum {1, 2, 3, 4, 6, 9, 10} = 3992433 := by decide
theorem npx3_1_2_3_4_6_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 9, 10} := by
    rw [npx3_1_2_3_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_4_6_9_10_prime) hfac

theorem npx3_1_2_3_4_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_4_7_8_10_val : factSum {1, 2, 3, 4, 7, 8, 10} = 3674193 := by decide
theorem npx3_1_2_3_4_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 8, 10} := by
    rw [npx3_1_2_3_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_4_7_8_10_prime) hfac

theorem npx3_1_2_3_4_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_4_9_val : factSum {1, 2, 3, 4, 9} = 362913 := by decide
theorem npx3_1_2_3_4_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 9} := by
    rw [npx3_1_2_3_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_4_9_prime) hfac

theorem npx3_1_2_3_5_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_5_6_7_8_9_10_val : factSum {1, 2, 3, 5, 6, 7, 8, 9, 10} = 4037889 := by decide
theorem npx3_1_2_3_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 8, 9, 10} := by
    rw [npx3_1_2_3_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_5_6_7_8_9_10_prime) hfac

theorem npx3_1_2_3_5_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_5_6_8_10_val : factSum {1, 2, 3, 5, 6, 8, 10} = 3669969 := by decide
theorem npx3_1_2_3_5_6_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 8, 10} := by
    rw [npx3_1_2_3_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_5_6_8_10_prime) hfac

theorem npx3_1_2_3_5_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_5_7_8_9_val : factSum {1, 2, 3, 5, 7, 8, 9} = 408369 := by decide
theorem npx3_1_2_3_5_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 8, 9} := by
    rw [npx3_1_2_3_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_5_7_8_9_prime) hfac

theorem npx3_1_2_3_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_5_8_val : factSum {1, 2, 3, 5, 8} = 40449 := by decide
theorem npx3_1_2_3_5_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 8} := by
    rw [npx3_1_2_3_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_3_5_8_prime) hfac

theorem npx3_1_2_3_6_7_prime : (641 : ℕ).Prime := by norm_num
theorem npx3_1_2_3_6_7_val : factSum {1, 2, 3, 6, 7} = 5769 := by decide
theorem npx3_1_2_3_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7}) := by
  have hd : 641 ^ 1 ∣ factSum {1, 2, 3, 6, 7} ∧ ¬ 641 ^ 2 ∣ factSum {1, 2, 3, 6, 7} := by
    rw [npx3_1_2_3_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_3_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 641) (npx3_1_2_3_6_7_prime) hfac

theorem npx3_1_2_4_5_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_4_5_6_7_10_val : factSum {1, 2, 4, 5, 6, 7, 10} = 3634707 := by decide
theorem npx3_1_2_4_5_6_7_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 10} := by
    rw [npx3_1_2_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_4_5_6_7_10_prime) hfac

theorem npx3_1_2_4_5_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_4_5_6_8_9_val : factSum {1, 2, 4, 5, 6, 8, 9} = 404067 := by decide
theorem npx3_1_2_4_5_6_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 8, 9} := by
    rw [npx3_1_2_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_4_5_6_8_9_prime) hfac

theorem npx3_1_2_4_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_4_5_7_val : factSum {1, 2, 4, 5, 7} = 5187 := by decide
theorem npx3_1_2_4_5_7 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7} := by
    rw [npx3_1_2_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_4_5_7_prime) hfac

theorem npx3_1_2_5_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_5_8_9_10_val : factSum {1, 2, 5, 8, 9, 10} = 4032123 := by decide
theorem npx3_1_2_5_8_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 8, 9, 10} := by
    rw [npx3_1_2_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_5_8_9_10_prime) hfac

theorem npx3_1_2_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_6_7_9_10_val : factSum {1, 2, 6, 7, 9, 10} = 3997443 := by decide
theorem npx3_1_2_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 9, 10} := by
    rw [npx3_1_2_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_6_7_9_10_prime) hfac

theorem npx3_1_2_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_6_10_val : factSum {1, 2, 6, 10} = 3629523 := by decide
theorem npx3_1_2_6_10 : ¬ IsPowerful (factSum {1, 2, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 10} := by
    rw [npx3_1_2_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_6_10_prime) hfac

theorem npx3_1_2_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_1_2_7_9_val : factSum {1, 2, 7, 9} = 367923 := by decide
theorem npx3_1_2_7_9 : ¬ IsPowerful (factSum {1, 2, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 9} := by
    rw [npx3_1_2_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_2_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_1_2_7_9_prime) hfac

theorem npx3_1_3_4_5_6_prime : (13 : ℕ).Prime := by norm_num
theorem npx3_1_3_4_5_6_val : factSum {1, 3, 4, 5, 6} = 871 := by decide
theorem npx3_1_3_4_5_6 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6} := by
    rw [npx3_1_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx3_1_3_4_5_6_prime) hfac

theorem npx3_1_3_4_5_6_7_9_prime : (368791 : ℕ).Prime := by norm_num
theorem npx3_1_3_4_5_6_7_9_val : factSum {1, 3, 4, 5, 6, 7, 9} = 368791 := by decide
theorem npx3_1_3_4_5_6_7_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 9}) := by
  have hd : 368791 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 9} ∧ ¬ 368791 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 9} := by
    rw [npx3_1_3_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 368791) (npx3_1_3_4_5_6_7_9_prime) hfac

theorem npx3_1_3_4_8_9_10_prime : (4032031 : ℕ).Prime := by norm_num
theorem npx3_1_3_4_8_9_10_val : factSum {1, 3, 4, 8, 9, 10} = 4032031 := by decide
theorem npx3_1_3_4_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 8, 9, 10}) := by
  have hd : 4032031 ^ 1 ∣ factSum {1, 3, 4, 8, 9, 10} ∧ ¬ 4032031 ^ 2 ∣ factSum {1, 3, 4, 8, 9, 10} := by
    rw [npx3_1_3_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4032031) (npx3_1_3_4_8_9_10_prime) hfac

theorem npx3_1_3_5_7_9_10_prime : (79 : ℕ).Prime := by norm_num
theorem npx3_1_3_5_7_9_10_val : factSum {1, 3, 5, 7, 9, 10} = 3996847 := by decide
theorem npx3_1_3_5_7_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 7, 9, 10}) := by
  have hd : 79 ^ 1 ∣ factSum {1, 3, 5, 7, 9, 10} ∧ ¬ 79 ^ 2 ∣ factSum {1, 3, 5, 7, 9, 10} := by
    rw [npx3_1_3_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx3_1_3_5_7_9_10_prime) hfac

theorem npx3_1_3_5_10_prime : (3628927 : ℕ).Prime := by norm_num
theorem npx3_1_3_5_10_val : factSum {1, 3, 5, 10} = 3628927 := by decide
theorem npx3_1_3_5_10 : ¬ IsPowerful (factSum {1, 3, 5, 10}) := by
  have hd : 3628927 ^ 1 ∣ factSum {1, 3, 5, 10} ∧ ¬ 3628927 ^ 2 ∣ factSum {1, 3, 5, 10} := by
    rw [npx3_1_3_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3628927) (npx3_1_3_5_10_prime) hfac

theorem npx3_1_3_6_7_8_10_prime : (151 : ℕ).Prime := by norm_num
theorem npx3_1_3_6_7_8_10_val : factSum {1, 3, 6, 7, 8, 10} = 3674887 := by decide
theorem npx3_1_3_6_7_8_10 : ¬ IsPowerful (factSum {1, 3, 6, 7, 8, 10}) := by
  have hd : 151 ^ 1 ∣ factSum {1, 3, 6, 7, 8, 10} ∧ ¬ 151 ^ 2 ∣ factSum {1, 3, 6, 7, 8, 10} := by
    rw [npx3_1_3_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 151) (npx3_1_3_6_7_8_10_prime) hfac

theorem npx3_1_3_6_9_prime : (23 : ℕ).Prime := by norm_num
theorem npx3_1_3_6_9_val : factSum {1, 3, 6, 9} = 363607 := by decide
theorem npx3_1_3_6_9 : ¬ IsPowerful (factSum {1, 3, 6, 9}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 6, 9} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 6, 9} := by
    rw [npx3_1_3_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx3_1_3_6_9_prime) hfac

theorem npx3_1_3_7_8_prime : (7 : ℕ).Prime := by norm_num
theorem npx3_1_3_7_8_val : factSum {1, 3, 7, 8} = 45367 := by decide
theorem npx3_1_3_7_8 : ¬ IsPowerful (factSum {1, 3, 7, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8} := by
    rw [npx3_1_3_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_3_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx3_1_3_7_8_prime) hfac

theorem npx3_1_4_5_6_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx3_1_4_5_6_9_10_val : factSum {1, 4, 5, 6, 9, 10} = 3992545 := by decide
theorem npx3_1_4_5_6_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 9, 10} := by
    rw [npx3_1_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx3_1_4_5_6_9_10_prime) hfac

theorem npx3_1_4_5_7_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx3_1_4_5_7_8_10_val : factSum {1, 4, 5, 7, 8, 10} = 3674305 := by decide
theorem npx3_1_4_5_7_8_10 : ¬ IsPowerful (factSum {1, 4, 5, 7, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 8, 10} := by
    rw [npx3_1_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx3_1_4_5_7_8_10_prime) hfac

theorem npx3_1_4_5_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx3_1_4_5_9_val : factSum {1, 4, 5, 9} = 363025 := by decide
theorem npx3_1_4_5_9 : ¬ IsPowerful (factSum {1, 4, 5, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 4, 5, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 4, 5, 9} := by
    rw [npx3_1_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx3_1_4_5_9_prime) hfac

theorem npx3_1_4_6_7_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx3_1_4_6_7_8_9_val : factSum {1, 4, 6, 7, 8, 9} = 408985 := by decide
theorem npx3_1_4_6_7_8_9 : ¬ IsPowerful (factSum {1, 4, 6, 7, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 8, 9} := by
    rw [npx3_1_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx3_1_4_6_7_8_9_prime) hfac

theorem npx3_1_4_6_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx3_1_4_6_8_val : factSum {1, 4, 6, 8} = 41065 := by decide
theorem npx3_1_4_6_8 : ¬ IsPowerful (factSum {1, 4, 6, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 8} := by
    rw [npx3_1_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx3_1_4_6_8_prime) hfac

theorem npx3_1_5_6_7_prime : (5881 : ℕ).Prime := by norm_num
theorem npx3_1_5_6_7_val : factSum {1, 5, 6, 7} = 5881 := by decide
theorem npx3_1_5_6_7 : ¬ IsPowerful (factSum {1, 5, 6, 7}) := by
  have hd : 5881 ^ 1 ∣ factSum {1, 5, 6, 7} ∧ ¬ 5881 ^ 2 ∣ factSum {1, 5, 6, 7} := by
    rw [npx3_1_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5881) (npx3_1_5_6_7_prime) hfac

theorem npx3_1_7_8_9_10_prime : (61 : ℕ).Prime := by norm_num
theorem npx3_1_7_8_9_10_val : factSum {1, 7, 8, 9, 10} = 4037041 := by decide
theorem npx3_1_7_8_9_10 : ¬ IsPowerful (factSum {1, 7, 8, 9, 10}) := by
  have hd : 61 ^ 1 ∣ factSum {1, 7, 8, 9, 10} ∧ ¬ 61 ^ 2 ∣ factSum {1, 7, 8, 9, 10} := by
    rw [npx3_1_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 61) (npx3_1_7_8_9_10_prime) hfac

theorem npx3_1_8_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx3_1_8_10_val : factSum {1, 8, 10} = 3669121 := by decide
theorem npx3_1_8_10 : ¬ IsPowerful (factSum {1, 8, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 8, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 8, 10} := by
    rw [npx3_1_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_1_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx3_1_8_10_prime) hfac

theorem npx3_2_3_4_5_6_7_8_prime : (5779 : ℕ).Prime := by norm_num
theorem npx3_2_3_4_5_6_7_8_val : factSum {2, 3, 4, 5, 6, 7, 8} = 46232 := by decide
theorem npx3_2_3_4_5_6_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 8}) := by
  have hd : 5779 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8} ∧ ¬ 5779 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8} := by
    rw [npx3_2_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5779) (npx3_2_3_4_5_6_7_8_prime) hfac

theorem npx3_2_3_4_7_9_10_prime : (249797 : ℕ).Prime := by norm_num
theorem npx3_2_3_4_7_9_10_val : factSum {2, 3, 4, 7, 9, 10} = 3996752 := by decide
theorem npx3_2_3_4_7_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 7, 9, 10}) := by
  have hd : 249797 ^ 1 ∣ factSum {2, 3, 4, 7, 9, 10} ∧ ¬ 249797 ^ 2 ∣ factSum {2, 3, 4, 7, 9, 10} := by
    rw [npx3_2_3_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 249797) (npx3_2_3_4_7_9_10_prime) hfac

theorem npx3_2_3_4_10_prime : (151 : ℕ).Prime := by norm_num
theorem npx3_2_3_4_10_val : factSum {2, 3, 4, 10} = 3628832 := by decide
theorem npx3_2_3_4_10 : ¬ IsPowerful (factSum {2, 3, 4, 10}) := by
  have hd : 151 ^ 1 ∣ factSum {2, 3, 4, 10} ∧ ¬ 151 ^ 2 ∣ factSum {2, 3, 4, 10} := by
    rw [npx3_2_3_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 151) (npx3_2_3_4_10_prime) hfac

theorem npx3_2_3_5_6_9_10_prime : (249533 : ℕ).Prime := by norm_num
theorem npx3_2_3_5_6_9_10_val : factSum {2, 3, 5, 6, 9, 10} = 3992528 := by decide
theorem npx3_2_3_5_6_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 9, 10}) := by
  have hd : 249533 ^ 1 ∣ factSum {2, 3, 5, 6, 9, 10} ∧ ¬ 249533 ^ 2 ∣ factSum {2, 3, 5, 6, 9, 10} := by
    rw [npx3_2_3_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 249533) (npx3_2_3_5_6_9_10_prime) hfac

theorem npx3_2_3_5_7_8_10_prime : (131 : ℕ).Prime := by norm_num
theorem npx3_2_3_5_7_8_10_val : factSum {2, 3, 5, 7, 8, 10} = 3674288 := by decide
theorem npx3_2_3_5_7_8_10 : ¬ IsPowerful (factSum {2, 3, 5, 7, 8, 10}) := by
  have hd : 131 ^ 1 ∣ factSum {2, 3, 5, 7, 8, 10} ∧ ¬ 131 ^ 2 ∣ factSum {2, 3, 5, 7, 8, 10} := by
    rw [npx3_2_3_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 131) (npx3_2_3_5_7_8_10_prime) hfac

theorem npx3_2_3_5_9_prime : (709 : ℕ).Prime := by norm_num
theorem npx3_2_3_5_9_val : factSum {2, 3, 5, 9} = 363008 := by decide
theorem npx3_2_3_5_9 : ¬ IsPowerful (factSum {2, 3, 5, 9}) := by
  have hd : 709 ^ 1 ∣ factSum {2, 3, 5, 9} ∧ ¬ 709 ^ 2 ∣ factSum {2, 3, 5, 9} := by
    rw [npx3_2_3_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 709) (npx3_2_3_5_9_prime) hfac

theorem npx3_2_3_6_7_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx3_2_3_6_7_8_9_val : factSum {2, 3, 6, 7, 8, 9} = 408968 := by decide
theorem npx3_2_3_6_7_8_9 : ¬ IsPowerful (factSum {2, 3, 6, 7, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8, 9} := by
    rw [npx3_2_3_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx3_2_3_6_7_8_9_prime) hfac

theorem npx3_2_3_6_8_prime : (7 : ℕ).Prime := by norm_num
theorem npx3_2_3_6_8_val : factSum {2, 3, 6, 8} = 41048 := by decide
theorem npx3_2_3_6_8 : ¬ IsPowerful (factSum {2, 3, 6, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8} := by
    rw [npx3_2_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx3_2_3_6_8_prime) hfac

theorem npx3_2_4_5_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_4_5_6_7_8_9_10_val : factSum {2, 4, 5, 6, 7, 8, 9, 10} = 4037906 := by decide
theorem npx3_2_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx3_2_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_4_5_6_7_8_9_10_prime) hfac

theorem npx3_2_4_5_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_4_5_6_8_10_val : factSum {2, 4, 5, 6, 8, 10} = 3669986 := by decide
theorem npx3_2_4_5_6_8_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 8, 10} := by
    rw [npx3_2_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_4_5_6_8_10_prime) hfac

theorem npx3_2_4_5_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_4_5_7_8_9_val : factSum {2, 4, 5, 7, 8, 9} = 408386 := by decide
theorem npx3_2_4_5_7_8_9 : ¬ IsPowerful (factSum {2, 4, 5, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 8, 9} := by
    rw [npx3_2_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_4_5_7_8_9_prime) hfac

theorem npx3_2_4_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_4_5_8_val : factSum {2, 4, 5, 8} = 40466 := by decide
theorem npx3_2_4_5_8 : ¬ IsPowerful (factSum {2, 4, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 8} := by
    rw [npx3_2_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_4_5_8_prime) hfac

theorem npx3_2_4_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_4_6_7_val : factSum {2, 4, 6, 7} = 5786 := by decide
theorem npx3_2_4_6_7 : ¬ IsPowerful (factSum {2, 4, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7} := by
    rw [npx3_2_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_4_6_7_prime) hfac

theorem npx3_2_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_6_8_9_10_val : factSum {2, 6, 8, 9, 10} = 4032722 := by decide
theorem npx3_2_6_8_9_10 : ¬ IsPowerful (factSum {2, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 8, 9, 10} := by
    rw [npx3_2_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_6_8_9_10_prime) hfac

theorem npx3_2_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_7_10_val : factSum {2, 7, 10} = 3633842 := by decide
theorem npx3_2_7_10 : ¬ IsPowerful (factSum {2, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 10} := by
    rw [npx3_2_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_7_10_prime) hfac

theorem npx3_2_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_2_8_9_val : factSum {2, 8, 9} = 403202 := by decide
theorem npx3_2_8_9 : ¬ IsPowerful (factSum {2, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 8, 9} := by
    rw [npx3_2_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_2_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_2_8_9_prime) hfac

theorem npx3_3_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_val : factSum {3} = 6 := by decide
theorem npx3_3 : ¬ IsPowerful (factSum {3}) := by
  have hd : 2 ^ 1 ∣ factSum {3} ∧ ¬ 2 ^ 2 ∣ factSum {3} := by
    rw [npx3_3_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_prime) hfac

theorem npx3_3_4_5_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_4_5_6_7_10_val : factSum {3, 4, 5, 6, 7, 10} = 3634710 := by decide
theorem npx3_3_4_5_6_7_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 10} := by
    rw [npx3_3_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_4_5_6_7_10_prime) hfac

theorem npx3_3_4_5_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_4_5_6_8_9_val : factSum {3, 4, 5, 6, 8, 9} = 404070 := by decide
theorem npx3_3_4_5_6_8_9 : ¬ IsPowerful (factSum {3, 4, 5, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 8, 9} := by
    rw [npx3_3_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_4_5_6_8_9_prime) hfac

theorem npx3_3_4_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_4_5_7_val : factSum {3, 4, 5, 7} = 5190 := by decide
theorem npx3_3_4_5_7 : ¬ IsPowerful (factSum {3, 4, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7} := by
    rw [npx3_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_4_5_7_prime) hfac

theorem npx3_3_5_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_5_8_9_10_val : factSum {3, 5, 8, 9, 10} = 4032126 := by decide
theorem npx3_3_5_8_9_10 : ¬ IsPowerful (factSum {3, 5, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 8, 9, 10} := by
    rw [npx3_3_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_5_8_9_10_prime) hfac

theorem npx3_3_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_6_7_9_10_val : factSum {3, 6, 7, 9, 10} = 3997446 := by decide
theorem npx3_3_6_7_9_10 : ¬ IsPowerful (factSum {3, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 9, 10} := by
    rw [npx3_3_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_6_7_9_10_prime) hfac

theorem npx3_3_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_6_10_val : factSum {3, 6, 10} = 3629526 := by decide
theorem npx3_3_6_10 : ¬ IsPowerful (factSum {3, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 10} := by
    rw [npx3_3_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_6_10_prime) hfac

theorem npx3_3_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx3_3_7_9_val : factSum {3, 7, 9} = 367926 := by decide
theorem npx3_3_7_9 : ¬ IsPowerful (factSum {3, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 9} := by
    rw [npx3_3_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_3_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx3_3_7_9_prime) hfac

theorem npx3_4_5_7_9_10_prime : (257 : ℕ).Prime := by norm_num
theorem npx3_4_5_7_9_10_val : factSum {4, 5, 7, 9, 10} = 3996864 := by decide
theorem npx3_4_5_7_9_10 : ¬ IsPowerful (factSum {4, 5, 7, 9, 10}) := by
  have hd : 257 ^ 1 ∣ factSum {4, 5, 7, 9, 10} ∧ ¬ 257 ^ 2 ∣ factSum {4, 5, 7, 9, 10} := by
    rw [npx3_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 257) (npx3_4_5_7_9_10_prime) hfac

theorem npx3_4_5_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx3_4_5_10_val : factSum {4, 5, 10} = 3628944 := by decide
theorem npx3_4_5_10 : ¬ IsPowerful (factSum {4, 5, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {4, 5, 10} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 10} := by
    rw [npx3_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx3_4_5_10_prime) hfac

theorem npx3_4_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_4_6_7_8_10_val : factSum {4, 6, 7, 8, 10} = 3674904 := by decide
theorem npx3_4_6_7_8_10 : ¬ IsPowerful (factSum {4, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 8, 10} := by
    rw [npx3_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_4_6_7_8_10_prime) hfac

theorem npx3_4_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_4_6_9_val : factSum {4, 6, 9} = 363624 := by decide
theorem npx3_4_6_9 : ¬ IsPowerful (factSum {4, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 9} := by
    rw [npx3_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_4_6_9_prime) hfac

theorem npx3_4_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_4_7_8_val : factSum {4, 7, 8} = 45384 := by decide
theorem npx3_4_7_8 : ¬ IsPowerful (factSum {4, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 8} := by
    rw [npx3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_4_7_8_prime) hfac

theorem npx3_5_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_5_6_7_8_9_val : factSum {5, 6, 7, 8, 9} = 409080 := by decide
theorem npx3_5_6_7_8_9 : ¬ IsPowerful (factSum {5, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 8, 9} := by
    rw [npx3_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_5_6_7_8_9_prime) hfac

theorem npx3_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx3_5_6_8_val : factSum {5, 6, 8} = 41160 := by decide
theorem npx3_5_6_8 : ¬ IsPowerful (factSum {5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 8} := by
    rw [npx3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx3_5_6_8_prime) hfac

theorem npx3_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx3_9_10_val : factSum {9, 10} = 3991680 := by decide
theorem npx3_9_10 : ¬ IsPowerful (factSum {9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {9, 10} := by
    rw [npx3_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx3_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx3_9_10_prime) hfac

/-- Shard 3: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_3_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 3)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_3 := by
  decide

/-- Every member of `excluded10_3` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_3 :
    ∀ S ∈ excluded10_3, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_3, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx3_1_2
  · subst h; exact npx3_1_2_3_4_6_9_10
  · subst h; exact npx3_1_2_3_4_7_8_10
  · subst h; exact npx3_1_2_3_4_9
  · subst h; exact npx3_1_2_3_5_6_7_8_9_10
  · subst h; exact npx3_1_2_3_5_6_8_10
  · subst h; exact npx3_1_2_3_5_7_8_9
  · subst h; exact npx3_1_2_3_5_8
  · subst h; exact npx3_1_2_3_6_7
  · subst h; exact npx3_1_2_4_5_6_7_10
  · subst h; exact npx3_1_2_4_5_6_8_9
  · subst h; exact npx3_1_2_4_5_7
  · subst h; exact npx3_1_2_5_8_9_10
  · subst h; exact npx3_1_2_6_7_9_10
  · subst h; exact npx3_1_2_6_10
  · subst h; exact npx3_1_2_7_9
  · subst h; exact npx3_1_3_4_5_6
  · subst h; exact npx3_1_3_4_5_6_7_9
  · subst h; exact npx3_1_3_4_8_9_10
  · subst h; exact npx3_1_3_5_7_9_10
  · subst h; exact npx3_1_3_5_10
  · subst h; exact npx3_1_3_6_7_8_10
  · subst h; exact npx3_1_3_6_9
  · subst h; exact npx3_1_3_7_8
  · subst h; exact npx3_1_4_5_6_9_10
  · subst h; exact npx3_1_4_5_7_8_10
  · subst h; exact npx3_1_4_5_9
  · subst h; exact npx3_1_4_6_7_8_9
  · subst h; exact npx3_1_4_6_8
  · subst h; exact npx3_1_5_6_7
  · subst h; exact npx3_1_7_8_9_10
  · subst h; exact npx3_1_8_10
  · subst h; exact npx3_2_3_4_5_6_7_8
  · subst h; exact npx3_2_3_4_7_9_10
  · subst h; exact npx3_2_3_4_10
  · subst h; exact npx3_2_3_5_6_9_10
  · subst h; exact npx3_2_3_5_7_8_10
  · subst h; exact npx3_2_3_5_9
  · subst h; exact npx3_2_3_6_7_8_9
  · subst h; exact npx3_2_3_6_8
  · subst h; exact npx3_2_4_5_6_7_8_9_10
  · subst h; exact npx3_2_4_5_6_8_10
  · subst h; exact npx3_2_4_5_7_8_9
  · subst h; exact npx3_2_4_5_8
  · subst h; exact npx3_2_4_6_7
  · subst h; exact npx3_2_6_8_9_10
  · subst h; exact npx3_2_7_10
  · subst h; exact npx3_2_8_9
  · subst h; exact npx3_3
  · subst h; exact npx3_3_4_5_6_7_10
  · subst h; exact npx3_3_4_5_6_8_9
  · subst h; exact npx3_3_4_5_7
  · subst h; exact npx3_3_5_8_9_10
  · subst h; exact npx3_3_6_7_9_10
  · subst h; exact npx3_3_6_10
  · subst h; exact npx3_3_7_9
  · subst h; exact npx3_4_5_7_9_10
  · subst h; exact npx3_4_5_10
  · subst h; exact npx3_4_6_7_8_10
  · subst h; exact npx3_4_6_9
  · subst h; exact npx3_4_7_8
  · subst h; exact npx3_5_6_7_8_9
  · subst h; exact npx3_5_6_8
  · subst h; exact npx3_9_10

/-- Shard 3: powerfulness forces membership in the twenty-three. -/
theorem shard_3 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 3)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_3_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_3 S hex)

/-! ## Shard 4: `S.sum % 16 = 4` -/

/-- The excluded members of shard 4. -/
def excluded10_4 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 7, 8},
   {1, 2, 3, 4, 7, 9, 10},
   {1, 2, 3, 4, 10},
   {1, 2, 3, 5, 6, 9, 10},
   {1, 2, 3, 5, 7, 8, 10},
   {1, 2, 3, 5, 9},
   {1, 2, 3, 6, 7, 8, 9},
   {1, 2, 3, 6, 8},
   {1, 2, 4, 5, 6, 7, 8, 9, 10},
   {1, 2, 4, 5, 6, 8, 10},
   {1, 2, 4, 5, 7, 8, 9},
   {1, 2, 4, 5, 8},
   {1, 2, 4, 6, 7},
   {1, 2, 6, 8, 9, 10},
   {1, 2, 7, 10},
   {1, 2, 8, 9},
   {1, 3},
   {1, 3, 4, 5, 6, 7, 10},
   {1, 3, 4, 5, 6, 8, 9},
   {1, 3, 4, 5, 7},
   {1, 3, 5, 8, 9, 10},
   {1, 3, 6, 7, 9, 10},
   {1, 3, 6, 10},
   {1, 3, 7, 9},
   {1, 4, 5, 7, 9, 10},
   {1, 4, 5, 10},
   {1, 4, 6, 7, 8, 10},
   {1, 4, 6, 9},
   {1, 4, 7, 8},
   {1, 5, 6, 7, 8, 9},
   {1, 5, 6, 8},
   {1, 9, 10},
   {2, 3, 4, 5, 6},
   {2, 3, 4, 5, 6, 7, 9},
   {2, 3, 4, 8, 9, 10},
   {2, 3, 5, 7, 9, 10},
   {2, 3, 5, 10},
   {2, 3, 6, 7, 8, 10},
   {2, 3, 6, 9},
   {2, 3, 7, 8},
   {2, 4, 5, 6, 9, 10},
   {2, 4, 5, 7, 8, 10},
   {2, 4, 5, 9},
   {2, 4, 6, 7, 8, 9},
   {2, 4, 6, 8},
   {2, 5, 6, 7},
   {2, 7, 8, 9, 10},
   {2, 8, 10},
   {3, 4, 5, 6, 7, 8, 9, 10},
   {3, 4, 5, 6, 8, 10},
   {3, 4, 5, 7, 8, 9},
   {3, 4, 5, 8},
   {3, 4, 6, 7},
   {3, 6, 8, 9, 10},
   {3, 7, 10},
   {3, 8, 9},
   {4},
   {4, 5, 8, 9, 10},
   {4, 6, 7, 9, 10},
   {4, 6, 10},
   {4, 7, 9},
   {5, 6, 7, 8, 10},
   {5, 6, 9},
   {5, 7, 8}}

theorem npx4_1_2_3_4_5_6_7_8_prime : (11 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_4_5_6_7_8_val : factSum {1, 2, 3, 4, 5, 6, 7, 8} = 46233 := by decide
theorem npx4_1_2_3_4_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} := by
    rw [npx4_1_2_3_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx4_1_2_3_4_5_6_7_8_prime) hfac

theorem npx4_1_2_3_4_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_4_7_9_10_val : factSum {1, 2, 3, 4, 7, 9, 10} = 3996753 := by decide
theorem npx4_1_2_3_4_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 9, 10} := by
    rw [npx4_1_2_3_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_3_4_7_9_10_prime) hfac

theorem npx4_1_2_3_4_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_4_10_val : factSum {1, 2, 3, 4, 10} = 3628833 := by decide
theorem npx4_1_2_3_4_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 10} := by
    rw [npx4_1_2_3_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_3_4_10_prime) hfac

theorem npx4_1_2_3_5_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_5_6_9_10_val : factSum {1, 2, 3, 5, 6, 9, 10} = 3992529 := by decide
theorem npx4_1_2_3_5_6_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 9, 10} := by
    rw [npx4_1_2_3_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_3_5_6_9_10_prime) hfac

theorem npx4_1_2_3_5_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_5_7_8_10_val : factSum {1, 2, 3, 5, 7, 8, 10} = 3674289 := by decide
theorem npx4_1_2_3_5_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 8, 10} := by
    rw [npx4_1_2_3_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_3_5_7_8_10_prime) hfac

theorem npx4_1_2_3_5_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_5_9_val : factSum {1, 2, 3, 5, 9} = 363009 := by decide
theorem npx4_1_2_3_5_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 9} := by
    rw [npx4_1_2_3_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_3_5_9_prime) hfac

theorem npx4_1_2_3_6_7_8_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_6_7_8_9_val : factSum {1, 2, 3, 6, 7, 8, 9} = 408969 := by decide
theorem npx4_1_2_3_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 8, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8, 9} := by
    rw [npx4_1_2_3_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx4_1_2_3_6_7_8_9_prime) hfac

theorem npx4_1_2_3_6_8_prime : (4561 : ℕ).Prime := by norm_num
theorem npx4_1_2_3_6_8_val : factSum {1, 2, 3, 6, 8} = 41049 := by decide
theorem npx4_1_2_3_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 6, 8}) := by
  have hd : 4561 ^ 1 ∣ factSum {1, 2, 3, 6, 8} ∧ ¬ 4561 ^ 2 ∣ factSum {1, 2, 3, 6, 8} := by
    rw [npx4_1_2_3_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_3_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4561) (npx4_1_2_3_6_8_prime) hfac

theorem npx4_1_2_4_5_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_4_5_6_7_8_9_10_val : factSum {1, 2, 4, 5, 6, 7, 8, 9, 10} = 4037907 := by decide
theorem npx4_1_2_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx4_1_2_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_4_5_6_7_8_9_10_prime) hfac

theorem npx4_1_2_4_5_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_4_5_6_8_10_val : factSum {1, 2, 4, 5, 6, 8, 10} = 3669987 := by decide
theorem npx4_1_2_4_5_6_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 8, 10} := by
    rw [npx4_1_2_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_4_5_6_8_10_prime) hfac

theorem npx4_1_2_4_5_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_4_5_7_8_9_val : factSum {1, 2, 4, 5, 7, 8, 9} = 408387 := by decide
theorem npx4_1_2_4_5_7_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 8, 9} := by
    rw [npx4_1_2_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_4_5_7_8_9_prime) hfac

theorem npx4_1_2_4_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_4_5_8_val : factSum {1, 2, 4, 5, 8} = 40467 := by decide
theorem npx4_1_2_4_5_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 8} := by
    rw [npx4_1_2_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_4_5_8_prime) hfac

theorem npx4_1_2_4_6_7_prime : (643 : ℕ).Prime := by norm_num
theorem npx4_1_2_4_6_7_val : factSum {1, 2, 4, 6, 7} = 5787 := by decide
theorem npx4_1_2_4_6_7 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7}) := by
  have hd : 643 ^ 1 ∣ factSum {1, 2, 4, 6, 7} ∧ ¬ 643 ^ 2 ∣ factSum {1, 2, 4, 6, 7} := by
    rw [npx4_1_2_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 643) (npx4_1_2_4_6_7_prime) hfac

theorem npx4_1_2_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_6_8_9_10_val : factSum {1, 2, 6, 8, 9, 10} = 4032723 := by decide
theorem npx4_1_2_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 8, 9, 10} := by
    rw [npx4_1_2_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_6_8_9_10_prime) hfac

theorem npx4_1_2_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_7_10_val : factSum {1, 2, 7, 10} = 3633843 := by decide
theorem npx4_1_2_7_10 : ¬ IsPowerful (factSum {1, 2, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 10} := by
    rw [npx4_1_2_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_7_10_prime) hfac

theorem npx4_1_2_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_1_2_8_9_val : factSum {1, 2, 8, 9} = 403203 := by decide
theorem npx4_1_2_8_9 : ¬ IsPowerful (factSum {1, 2, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 8, 9} := by
    rw [npx4_1_2_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_2_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_1_2_8_9_prime) hfac

theorem npx4_1_3_prime : (7 : ℕ).Prime := by norm_num
theorem npx4_1_3_val : factSum {1, 3} = 7 := by decide
theorem npx4_1_3 : ¬ IsPowerful (factSum {1, 3}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3} := by
    rw [npx4_1_3_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx4_1_3_prime) hfac

theorem npx4_1_3_4_5_6_7_10_prime : (79 : ℕ).Prime := by norm_num
theorem npx4_1_3_4_5_6_7_10_val : factSum {1, 3, 4, 5, 6, 7, 10} = 3634711 := by decide
theorem npx4_1_3_4_5_6_7_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 10}) := by
  have hd : 79 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 10} ∧ ¬ 79 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 10} := by
    rw [npx4_1_3_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx4_1_3_4_5_6_7_10_prime) hfac

theorem npx4_1_3_4_5_6_8_9_prime : (43 : ℕ).Prime := by norm_num
theorem npx4_1_3_4_5_6_8_9_val : factSum {1, 3, 4, 5, 6, 8, 9} = 404071 := by decide
theorem npx4_1_3_4_5_6_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 8, 9}) := by
  have hd : 43 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8, 9} ∧ ¬ 43 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8, 9} := by
    rw [npx4_1_3_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 43) (npx4_1_3_4_5_6_8_9_prime) hfac

theorem npx4_1_3_4_5_7_prime : (29 : ℕ).Prime := by norm_num
theorem npx4_1_3_4_5_7_val : factSum {1, 3, 4, 5, 7} = 5191 := by decide
theorem npx4_1_3_4_5_7 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 3, 4, 5, 7} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 4, 5, 7} := by
    rw [npx4_1_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx4_1_3_4_5_7_prime) hfac

theorem npx4_1_3_5_8_9_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx4_1_3_5_8_9_10_val : factSum {1, 3, 5, 8, 9, 10} = 4032127 := by decide
theorem npx4_1_3_5_8_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 8, 9, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 5, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 5, 8, 9, 10} := by
    rw [npx4_1_3_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx4_1_3_5_8_9_10_prime) hfac

theorem npx4_1_3_6_7_9_10_prime : (29 : ℕ).Prime := by norm_num
theorem npx4_1_3_6_7_9_10_val : factSum {1, 3, 6, 7, 9, 10} = 3997447 := by decide
theorem npx4_1_3_6_7_9_10 : ¬ IsPowerful (factSum {1, 3, 6, 7, 9, 10}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 3, 6, 7, 9, 10} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 6, 7, 9, 10} := by
    rw [npx4_1_3_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx4_1_3_6_7_9_10_prime) hfac

theorem npx4_1_3_6_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx4_1_3_6_10_val : factSum {1, 3, 6, 10} = 3629527 := by decide
theorem npx4_1_3_6_10 : ¬ IsPowerful (factSum {1, 3, 6, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 6, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 6, 10} := by
    rw [npx4_1_3_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx4_1_3_6_10_prime) hfac

theorem npx4_1_3_7_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx4_1_3_7_9_val : factSum {1, 3, 7, 9} = 367927 := by decide
theorem npx4_1_3_7_9 : ¬ IsPowerful (factSum {1, 3, 7, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 9} := by
    rw [npx4_1_3_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_3_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx4_1_3_7_9_prime) hfac

theorem npx4_1_4_5_7_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx4_1_4_5_7_9_10_val : factSum {1, 4, 5, 7, 9, 10} = 3996865 := by decide
theorem npx4_1_4_5_7_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 7, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 9, 10} := by
    rw [npx4_1_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx4_1_4_5_7_9_10_prime) hfac

theorem npx4_1_4_5_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx4_1_4_5_10_val : factSum {1, 4, 5, 10} = 3628945 := by decide
theorem npx4_1_4_5_10 : ¬ IsPowerful (factSum {1, 4, 5, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 10} := by
    rw [npx4_1_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx4_1_4_5_10_prime) hfac

theorem npx4_1_4_6_7_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx4_1_4_6_7_8_10_val : factSum {1, 4, 6, 7, 8, 10} = 3674905 := by decide
theorem npx4_1_4_6_7_8_10 : ¬ IsPowerful (factSum {1, 4, 6, 7, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 8, 10} := by
    rw [npx4_1_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx4_1_4_6_7_8_10_prime) hfac

theorem npx4_1_4_6_9_prime : (2909 : ℕ).Prime := by norm_num
theorem npx4_1_4_6_9_val : factSum {1, 4, 6, 9} = 363625 := by decide
theorem npx4_1_4_6_9 : ¬ IsPowerful (factSum {1, 4, 6, 9}) := by
  have hd : 2909 ^ 1 ∣ factSum {1, 4, 6, 9} ∧ ¬ 2909 ^ 2 ∣ factSum {1, 4, 6, 9} := by
    rw [npx4_1_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2909) (npx4_1_4_6_9_prime) hfac

theorem npx4_1_4_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx4_1_4_7_8_val : factSum {1, 4, 7, 8} = 45385 := by decide
theorem npx4_1_4_7_8 : ¬ IsPowerful (factSum {1, 4, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 8} := by
    rw [npx4_1_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx4_1_4_7_8_prime) hfac

theorem npx4_1_5_6_7_8_9_prime : (409081 : ℕ).Prime := by norm_num
theorem npx4_1_5_6_7_8_9_val : factSum {1, 5, 6, 7, 8, 9} = 409081 := by decide
theorem npx4_1_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 5, 6, 7, 8, 9}) := by
  have hd : 409081 ^ 1 ∣ factSum {1, 5, 6, 7, 8, 9} ∧ ¬ 409081 ^ 2 ∣ factSum {1, 5, 6, 7, 8, 9} := by
    rw [npx4_1_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 409081) (npx4_1_5_6_7_8_9_prime) hfac

theorem npx4_1_5_6_8_prime : (41161 : ℕ).Prime := by norm_num
theorem npx4_1_5_6_8_val : factSum {1, 5, 6, 8} = 41161 := by decide
theorem npx4_1_5_6_8 : ¬ IsPowerful (factSum {1, 5, 6, 8}) := by
  have hd : 41161 ^ 1 ∣ factSum {1, 5, 6, 8} ∧ ¬ 41161 ^ 2 ∣ factSum {1, 5, 6, 8} := by
    rw [npx4_1_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41161) (npx4_1_5_6_8_prime) hfac

theorem npx4_1_9_10_prime : (3991681 : ℕ).Prime := by norm_num
theorem npx4_1_9_10_val : factSum {1, 9, 10} = 3991681 := by decide
theorem npx4_1_9_10 : ¬ IsPowerful (factSum {1, 9, 10}) := by
  have hd : 3991681 ^ 1 ∣ factSum {1, 9, 10} ∧ ¬ 3991681 ^ 2 ∣ factSum {1, 9, 10} := by
    rw [npx4_1_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_1_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3991681) (npx4_1_9_10_prime) hfac

theorem npx4_2_3_4_5_6_prime : (109 : ℕ).Prime := by norm_num
theorem npx4_2_3_4_5_6_val : factSum {2, 3, 4, 5, 6} = 872 := by decide
theorem npx4_2_3_4_5_6 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6}) := by
  have hd : 109 ^ 1 ∣ factSum {2, 3, 4, 5, 6} ∧ ¬ 109 ^ 2 ∣ factSum {2, 3, 4, 5, 6} := by
    rw [npx4_2_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 109) (npx4_2_3_4_5_6_prime) hfac

theorem npx4_2_3_4_5_6_7_9_prime : (46099 : ℕ).Prime := by norm_num
theorem npx4_2_3_4_5_6_7_9_val : factSum {2, 3, 4, 5, 6, 7, 9} = 368792 := by decide
theorem npx4_2_3_4_5_6_7_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 9}) := by
  have hd : 46099 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 9} ∧ ¬ 46099 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 9} := by
    rw [npx4_2_3_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 46099) (npx4_2_3_4_5_6_7_9_prime) hfac

theorem npx4_2_3_4_8_9_10_prime : (126001 : ℕ).Prime := by norm_num
theorem npx4_2_3_4_8_9_10_val : factSum {2, 3, 4, 8, 9, 10} = 4032032 := by decide
theorem npx4_2_3_4_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 8, 9, 10}) := by
  have hd : 126001 ^ 1 ∣ factSum {2, 3, 4, 8, 9, 10} ∧ ¬ 126001 ^ 2 ∣ factSum {2, 3, 4, 8, 9, 10} := by
    rw [npx4_2_3_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 126001) (npx4_2_3_4_8_9_10_prime) hfac

theorem npx4_2_3_5_7_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx4_2_3_5_7_9_10_val : factSum {2, 3, 5, 7, 9, 10} = 3996848 := by decide
theorem npx4_2_3_5_7_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 7, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {2, 3, 5, 7, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 7, 9, 10} := by
    rw [npx4_2_3_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx4_2_3_5_7_9_10_prime) hfac

theorem npx4_2_3_5_10_prime : (28351 : ℕ).Prime := by norm_num
theorem npx4_2_3_5_10_val : factSum {2, 3, 5, 10} = 3628928 := by decide
theorem npx4_2_3_5_10 : ¬ IsPowerful (factSum {2, 3, 5, 10}) := by
  have hd : 28351 ^ 1 ∣ factSum {2, 3, 5, 10} ∧ ¬ 28351 ^ 2 ∣ factSum {2, 3, 5, 10} := by
    rw [npx4_2_3_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 28351) (npx4_2_3_5_10_prime) hfac

theorem npx4_2_3_6_7_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx4_2_3_6_7_8_10_val : factSum {2, 3, 6, 7, 8, 10} = 3674888 := by decide
theorem npx4_2_3_6_7_8_10 : ¬ IsPowerful (factSum {2, 3, 6, 7, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8, 10} := by
    rw [npx4_2_3_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx4_2_3_6_7_8_10_prime) hfac

theorem npx4_2_3_6_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx4_2_3_6_9_val : factSum {2, 3, 6, 9} = 363608 := by decide
theorem npx4_2_3_6_9 : ¬ IsPowerful (factSum {2, 3, 6, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 9} := by
    rw [npx4_2_3_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx4_2_3_6_9_prime) hfac

theorem npx4_2_3_7_8_prime : (53 : ℕ).Prime := by norm_num
theorem npx4_2_3_7_8_val : factSum {2, 3, 7, 8} = 45368 := by decide
theorem npx4_2_3_7_8 : ¬ IsPowerful (factSum {2, 3, 7, 8}) := by
  have hd : 53 ^ 1 ∣ factSum {2, 3, 7, 8} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 7, 8} := by
    rw [npx4_2_3_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_3_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 53) (npx4_2_3_7_8_prime) hfac

theorem npx4_2_4_5_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_4_5_6_9_10_val : factSum {2, 4, 5, 6, 9, 10} = 3992546 := by decide
theorem npx4_2_4_5_6_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 9, 10} := by
    rw [npx4_2_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_4_5_6_9_10_prime) hfac

theorem npx4_2_4_5_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_4_5_7_8_10_val : factSum {2, 4, 5, 7, 8, 10} = 3674306 := by decide
theorem npx4_2_4_5_7_8_10 : ¬ IsPowerful (factSum {2, 4, 5, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 8, 10} := by
    rw [npx4_2_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_4_5_7_8_10_prime) hfac

theorem npx4_2_4_5_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_4_5_9_val : factSum {2, 4, 5, 9} = 363026 := by decide
theorem npx4_2_4_5_9 : ¬ IsPowerful (factSum {2, 4, 5, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 9} := by
    rw [npx4_2_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_4_5_9_prime) hfac

theorem npx4_2_4_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_4_6_7_8_9_val : factSum {2, 4, 6, 7, 8, 9} = 408986 := by decide
theorem npx4_2_4_6_7_8_9 : ¬ IsPowerful (factSum {2, 4, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 8, 9} := by
    rw [npx4_2_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_4_6_7_8_9_prime) hfac

theorem npx4_2_4_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_4_6_8_val : factSum {2, 4, 6, 8} = 41066 := by decide
theorem npx4_2_4_6_8 : ¬ IsPowerful (factSum {2, 4, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 8} := by
    rw [npx4_2_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_4_6_8_prime) hfac

theorem npx4_2_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_5_6_7_val : factSum {2, 5, 6, 7} = 5882 := by decide
theorem npx4_2_5_6_7 : ¬ IsPowerful (factSum {2, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7} := by
    rw [npx4_2_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_5_6_7_prime) hfac

theorem npx4_2_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_7_8_9_10_val : factSum {2, 7, 8, 9, 10} = 4037042 := by decide
theorem npx4_2_7_8_9_10 : ¬ IsPowerful (factSum {2, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 8, 9, 10} := by
    rw [npx4_2_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_7_8_9_10_prime) hfac

theorem npx4_2_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_2_8_10_val : factSum {2, 8, 10} = 3669122 := by decide
theorem npx4_2_8_10 : ¬ IsPowerful (factSum {2, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 8, 10} := by
    rw [npx4_2_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_2_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_2_8_10_prime) hfac

theorem npx4_3_4_5_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_4_5_6_7_8_9_10_val : factSum {3, 4, 5, 6, 7, 8, 9, 10} = 4037910 := by decide
theorem npx4_3_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx4_3_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_4_5_6_7_8_9_10_prime) hfac

theorem npx4_3_4_5_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_4_5_6_8_10_val : factSum {3, 4, 5, 6, 8, 10} = 3669990 := by decide
theorem npx4_3_4_5_6_8_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 8, 10} := by
    rw [npx4_3_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_4_5_6_8_10_prime) hfac

theorem npx4_3_4_5_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_4_5_7_8_9_val : factSum {3, 4, 5, 7, 8, 9} = 408390 := by decide
theorem npx4_3_4_5_7_8_9 : ¬ IsPowerful (factSum {3, 4, 5, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 8, 9} := by
    rw [npx4_3_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_4_5_7_8_9_prime) hfac

theorem npx4_3_4_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_4_5_8_val : factSum {3, 4, 5, 8} = 40470 := by decide
theorem npx4_3_4_5_8 : ¬ IsPowerful (factSum {3, 4, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 8} := by
    rw [npx4_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_4_5_8_prime) hfac

theorem npx4_3_4_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_4_6_7_val : factSum {3, 4, 6, 7} = 5790 := by decide
theorem npx4_3_4_6_7 : ¬ IsPowerful (factSum {3, 4, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7} := by
    rw [npx4_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_4_6_7_prime) hfac

theorem npx4_3_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_6_8_9_10_val : factSum {3, 6, 8, 9, 10} = 4032726 := by decide
theorem npx4_3_6_8_9_10 : ¬ IsPowerful (factSum {3, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 8, 9, 10} := by
    rw [npx4_3_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_6_8_9_10_prime) hfac

theorem npx4_3_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_7_10_val : factSum {3, 7, 10} = 3633846 := by decide
theorem npx4_3_7_10 : ¬ IsPowerful (factSum {3, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 10} := by
    rw [npx4_3_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_7_10_prime) hfac

theorem npx4_3_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx4_3_8_9_val : factSum {3, 8, 9} = 403206 := by decide
theorem npx4_3_8_9 : ¬ IsPowerful (factSum {3, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 8, 9} := by
    rw [npx4_3_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_3_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx4_3_8_9_prime) hfac

theorem npx4_4_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_4_val : factSum {4} = 24 := by decide
theorem npx4_4 : ¬ IsPowerful (factSum {4}) := by
  have hd : 3 ^ 1 ∣ factSum {4} ∧ ¬ 3 ^ 2 ∣ factSum {4} := by
    rw [npx4_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_4_prime) hfac

theorem npx4_4_5_8_9_10_prime : (28001 : ℕ).Prime := by norm_num
theorem npx4_4_5_8_9_10_val : factSum {4, 5, 8, 9, 10} = 4032144 := by decide
theorem npx4_4_5_8_9_10 : ¬ IsPowerful (factSum {4, 5, 8, 9, 10}) := by
  have hd : 28001 ^ 1 ∣ factSum {4, 5, 8, 9, 10} ∧ ¬ 28001 ^ 2 ∣ factSum {4, 5, 8, 9, 10} := by
    rw [npx4_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 28001) (npx4_4_5_8_9_10_prime) hfac

theorem npx4_4_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_4_6_7_9_10_val : factSum {4, 6, 7, 9, 10} = 3997464 := by decide
theorem npx4_4_6_7_9_10 : ¬ IsPowerful (factSum {4, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 9, 10} := by
    rw [npx4_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_4_6_7_9_10_prime) hfac

theorem npx4_4_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_4_6_10_val : factSum {4, 6, 10} = 3629544 := by decide
theorem npx4_4_6_10 : ¬ IsPowerful (factSum {4, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 10} := by
    rw [npx4_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_4_6_10_prime) hfac

theorem npx4_4_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_4_7_9_val : factSum {4, 7, 9} = 367944 := by decide
theorem npx4_4_7_9 : ¬ IsPowerful (factSum {4, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 9} := by
    rw [npx4_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_4_7_9_prime) hfac

theorem npx4_5_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_5_6_7_8_10_val : factSum {5, 6, 7, 8, 10} = 3675000 := by decide
theorem npx4_5_6_7_8_10 : ¬ IsPowerful (factSum {5, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 8, 10} := by
    rw [npx4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_5_6_7_8_10_prime) hfac

theorem npx4_5_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_5_6_9_val : factSum {5, 6, 9} = 363720 := by decide
theorem npx4_5_6_9 : ¬ IsPowerful (factSum {5, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 9} := by
    rw [npx4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_5_6_9_prime) hfac

theorem npx4_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx4_5_7_8_val : factSum {5, 7, 8} = 45480 := by decide
theorem npx4_5_7_8 : ¬ IsPowerful (factSum {5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 8} := by
    rw [npx4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx4_5_7_8_prime) hfac

/-- Shard 4: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_4_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 4)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_4 := by
  decide

/-- Every member of `excluded10_4` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_4 :
    ∀ S ∈ excluded10_4, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_4, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx4_1_2_3_4_5_6_7_8
  · subst h; exact npx4_1_2_3_4_7_9_10
  · subst h; exact npx4_1_2_3_4_10
  · subst h; exact npx4_1_2_3_5_6_9_10
  · subst h; exact npx4_1_2_3_5_7_8_10
  · subst h; exact npx4_1_2_3_5_9
  · subst h; exact npx4_1_2_3_6_7_8_9
  · subst h; exact npx4_1_2_3_6_8
  · subst h; exact npx4_1_2_4_5_6_7_8_9_10
  · subst h; exact npx4_1_2_4_5_6_8_10
  · subst h; exact npx4_1_2_4_5_7_8_9
  · subst h; exact npx4_1_2_4_5_8
  · subst h; exact npx4_1_2_4_6_7
  · subst h; exact npx4_1_2_6_8_9_10
  · subst h; exact npx4_1_2_7_10
  · subst h; exact npx4_1_2_8_9
  · subst h; exact npx4_1_3
  · subst h; exact npx4_1_3_4_5_6_7_10
  · subst h; exact npx4_1_3_4_5_6_8_9
  · subst h; exact npx4_1_3_4_5_7
  · subst h; exact npx4_1_3_5_8_9_10
  · subst h; exact npx4_1_3_6_7_9_10
  · subst h; exact npx4_1_3_6_10
  · subst h; exact npx4_1_3_7_9
  · subst h; exact npx4_1_4_5_7_9_10
  · subst h; exact npx4_1_4_5_10
  · subst h; exact npx4_1_4_6_7_8_10
  · subst h; exact npx4_1_4_6_9
  · subst h; exact npx4_1_4_7_8
  · subst h; exact npx4_1_5_6_7_8_9
  · subst h; exact npx4_1_5_6_8
  · subst h; exact npx4_1_9_10
  · subst h; exact npx4_2_3_4_5_6
  · subst h; exact npx4_2_3_4_5_6_7_9
  · subst h; exact npx4_2_3_4_8_9_10
  · subst h; exact npx4_2_3_5_7_9_10
  · subst h; exact npx4_2_3_5_10
  · subst h; exact npx4_2_3_6_7_8_10
  · subst h; exact npx4_2_3_6_9
  · subst h; exact npx4_2_3_7_8
  · subst h; exact npx4_2_4_5_6_9_10
  · subst h; exact npx4_2_4_5_7_8_10
  · subst h; exact npx4_2_4_5_9
  · subst h; exact npx4_2_4_6_7_8_9
  · subst h; exact npx4_2_4_6_8
  · subst h; exact npx4_2_5_6_7
  · subst h; exact npx4_2_7_8_9_10
  · subst h; exact npx4_2_8_10
  · subst h; exact npx4_3_4_5_6_7_8_9_10
  · subst h; exact npx4_3_4_5_6_8_10
  · subst h; exact npx4_3_4_5_7_8_9
  · subst h; exact npx4_3_4_5_8
  · subst h; exact npx4_3_4_6_7
  · subst h; exact npx4_3_6_8_9_10
  · subst h; exact npx4_3_7_10
  · subst h; exact npx4_3_8_9
  · subst h; exact npx4_4
  · subst h; exact npx4_4_5_8_9_10
  · subst h; exact npx4_4_6_7_9_10
  · subst h; exact npx4_4_6_10
  · subst h; exact npx4_4_7_9
  · subst h; exact npx4_5_6_7_8_10
  · subst h; exact npx4_5_6_9
  · subst h; exact npx4_5_7_8

/-- Shard 4: powerfulness forces membership in the twenty-three. -/
theorem shard_4 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 4)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_4_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_4 S hex)

/-! ## Shard 5: `S.sum % 16 = 5` -/

/-- The excluded members of shard 5. -/
def excluded10_5 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6},
   {1, 2, 3, 4, 5, 6, 7, 9},
   {1, 2, 3, 4, 8, 9, 10},
   {1, 2, 3, 5, 7, 9, 10},
   {1, 2, 3, 5, 10},
   {1, 2, 4, 5, 6, 9, 10},
   {1, 2, 4, 5, 7, 8, 10},
   {1, 2, 4, 5, 9},
   {1, 2, 4, 6, 7, 8, 9},
   {1, 2, 5, 6, 7},
   {1, 2, 7, 8, 9, 10},
   {1, 2, 8, 10},
   {1, 3, 4, 5, 6, 7, 8, 9, 10},
   {1, 3, 4, 5, 6, 8, 10},
   {1, 3, 4, 5, 7, 8, 9},
   {1, 3, 4, 5, 8},
   {1, 3, 4, 6, 7},
   {1, 3, 6, 8, 9, 10},
   {1, 3, 7, 10},
   {1, 3, 8, 9},
   {1, 4, 5, 8, 9, 10},
   {1, 4, 6, 7, 9, 10},
   {1, 4, 6, 10},
   {1, 4, 7, 9},
   {1, 5, 6, 7, 8, 10},
   {1, 5, 6, 9},
   {1, 5, 7, 8},
   {2, 3, 4, 5, 6, 7, 10},
   {2, 3, 4, 5, 6, 8, 9},
   {2, 3, 4, 5, 7},
   {2, 3, 5, 8, 9, 10},
   {2, 3, 6, 7, 9, 10},
   {2, 3, 6, 10},
   {2, 3, 7, 9},
   {2, 4, 5, 7, 9, 10},
   {2, 4, 5, 10},
   {2, 4, 6, 7, 8, 10},
   {2, 4, 6, 9},
   {2, 4, 7, 8},
   {2, 5, 6, 7, 8, 9},
   {2, 5, 6, 8},
   {2, 9, 10},
   {3, 4, 5, 6, 9, 10},
   {3, 4, 5, 7, 8, 10},
   {3, 4, 5, 9},
   {3, 4, 6, 7, 8, 9},
   {3, 4, 6, 8},
   {3, 5, 6, 7},
   {3, 7, 8, 9, 10},
   {3, 8, 10},
   {4, 6, 8, 9, 10},
   {4, 7, 10},
   {4, 8, 9},
   {5},
   {5, 6, 7, 9, 10},
   {5, 6, 10},
   {5, 7, 9},
   {6, 7, 8}}

theorem npx5_1_2_3_4_5_6_prime : (97 : ℕ).Prime := by norm_num
theorem npx5_1_2_3_4_5_6_val : factSum {1, 2, 3, 4, 5, 6} = 873 := by decide
theorem npx5_1_2_3_4_5_6 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6}) := by
  have hd : 97 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6} ∧ ¬ 97 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6} := by
    rw [npx5_1_2_3_4_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_3_4_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 97) (npx5_1_2_3_4_5_6_prime) hfac

theorem npx5_1_2_3_4_5_6_7_9_prime : (29 : ℕ).Prime := by norm_num
theorem npx5_1_2_3_4_5_6_7_9_val : factSum {1, 2, 3, 4, 5, 6, 7, 9} = 368793 := by decide
theorem npx5_1_2_3_4_5_6_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 9}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9} ∧ ¬ 29 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9} := by
    rw [npx5_1_2_3_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_3_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx5_1_2_3_4_5_6_7_9_prime) hfac

theorem npx5_1_2_3_4_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_3_4_8_9_10_val : factSum {1, 2, 3, 4, 8, 9, 10} = 4032033 := by decide
theorem npx5_1_2_3_4_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 8, 9, 10} := by
    rw [npx5_1_2_3_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_3_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_3_4_8_9_10_prime) hfac

theorem npx5_1_2_3_5_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_3_5_7_9_10_val : factSum {1, 2, 3, 5, 7, 9, 10} = 3996849 := by decide
theorem npx5_1_2_3_5_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 9, 10} := by
    rw [npx5_1_2_3_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_3_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_3_5_7_9_10_prime) hfac

theorem npx5_1_2_3_5_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_3_5_10_val : factSum {1, 2, 3, 5, 10} = 3628929 := by decide
theorem npx5_1_2_3_5_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 10} := by
    rw [npx5_1_2_3_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_3_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_3_5_10_prime) hfac

theorem npx5_1_2_4_5_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_4_5_6_9_10_val : factSum {1, 2, 4, 5, 6, 9, 10} = 3992547 := by decide
theorem npx5_1_2_4_5_6_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 9, 10} := by
    rw [npx5_1_2_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_4_5_6_9_10_prime) hfac

theorem npx5_1_2_4_5_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_4_5_7_8_10_val : factSum {1, 2, 4, 5, 7, 8, 10} = 3674307 := by decide
theorem npx5_1_2_4_5_7_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 8, 10} := by
    rw [npx5_1_2_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_4_5_7_8_10_prime) hfac

theorem npx5_1_2_4_5_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_4_5_9_val : factSum {1, 2, 4, 5, 9} = 363027 := by decide
theorem npx5_1_2_4_5_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 9} := by
    rw [npx5_1_2_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_4_5_9_prime) hfac

theorem npx5_1_2_4_6_7_8_9_prime : (29 : ℕ).Prime := by norm_num
theorem npx5_1_2_4_6_7_8_9_val : factSum {1, 2, 4, 6, 7, 8, 9} = 408987 := by decide
theorem npx5_1_2_4_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 8, 9}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8, 9} ∧ ¬ 29 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8, 9} := by
    rw [npx5_1_2_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx5_1_2_4_6_7_8_9_prime) hfac

theorem npx5_1_2_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_5_6_7_val : factSum {1, 2, 5, 6, 7} = 5883 := by decide
theorem npx5_1_2_5_6_7 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7} := by
    rw [npx5_1_2_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_5_6_7_prime) hfac

theorem npx5_1_2_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_7_8_9_10_val : factSum {1, 2, 7, 8, 9, 10} = 4037043 := by decide
theorem npx5_1_2_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 8, 9, 10} := by
    rw [npx5_1_2_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_7_8_9_10_prime) hfac

theorem npx5_1_2_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_1_2_8_10_val : factSum {1, 2, 8, 10} = 3669123 := by decide
theorem npx5_1_2_8_10 : ¬ IsPowerful (factSum {1, 2, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 8, 10} := by
    rw [npx5_1_2_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_2_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_1_2_8_10_prime) hfac

theorem npx5_1_3_4_5_6_7_8_9_10_prime : (47 : ℕ).Prime := by norm_num
theorem npx5_1_3_4_5_6_7_8_9_10_val : factSum {1, 3, 4, 5, 6, 7, 8, 9, 10} = 4037911 := by decide
theorem npx5_1_3_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 47 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 47 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx5_1_3_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx5_1_3_4_5_6_7_8_9_10_prime) hfac

theorem npx5_1_3_4_5_6_8_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx5_1_3_4_5_6_8_10_val : factSum {1, 3, 4, 5, 6, 8, 10} = 3669991 := by decide
theorem npx5_1_3_4_5_6_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 8, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8, 10} := by
    rw [npx5_1_3_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx5_1_3_4_5_6_8_10_prime) hfac

theorem npx5_1_3_4_5_7_8_9_prime : (17 : ℕ).Prime := by norm_num
theorem npx5_1_3_4_5_7_8_9_val : factSum {1, 3, 4, 5, 7, 8, 9} = 408391 := by decide
theorem npx5_1_3_4_5_7_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 8, 9}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8, 9} := by
    rw [npx5_1_3_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx5_1_3_4_5_7_8_9_prime) hfac

theorem npx5_1_3_4_5_8_prime : (40471 : ℕ).Prime := by norm_num
theorem npx5_1_3_4_5_8_val : factSum {1, 3, 4, 5, 8} = 40471 := by decide
theorem npx5_1_3_4_5_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 8}) := by
  have hd : 40471 ^ 1 ∣ factSum {1, 3, 4, 5, 8} ∧ ¬ 40471 ^ 2 ∣ factSum {1, 3, 4, 5, 8} := by
    rw [npx5_1_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40471) (npx5_1_3_4_5_8_prime) hfac

theorem npx5_1_3_4_6_7_prime : (5791 : ℕ).Prime := by norm_num
theorem npx5_1_3_4_6_7_val : factSum {1, 3, 4, 6, 7} = 5791 := by decide
theorem npx5_1_3_4_6_7 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7}) := by
  have hd : 5791 ^ 1 ∣ factSum {1, 3, 4, 6, 7} ∧ ¬ 5791 ^ 2 ∣ factSum {1, 3, 4, 6, 7} := by
    rw [npx5_1_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5791) (npx5_1_3_4_6_7_prime) hfac

theorem npx5_1_3_6_8_9_10_prime : (4032727 : ℕ).Prime := by norm_num
theorem npx5_1_3_6_8_9_10_val : factSum {1, 3, 6, 8, 9, 10} = 4032727 := by decide
theorem npx5_1_3_6_8_9_10 : ¬ IsPowerful (factSum {1, 3, 6, 8, 9, 10}) := by
  have hd : 4032727 ^ 1 ∣ factSum {1, 3, 6, 8, 9, 10} ∧ ¬ 4032727 ^ 2 ∣ factSum {1, 3, 6, 8, 9, 10} := by
    rw [npx5_1_3_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4032727) (npx5_1_3_6_8_9_10_prime) hfac

theorem npx5_1_3_7_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx5_1_3_7_10_val : factSum {1, 3, 7, 10} = 3633847 := by decide
theorem npx5_1_3_7_10 : ¬ IsPowerful (factSum {1, 3, 7, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 10} := by
    rw [npx5_1_3_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx5_1_3_7_10_prime) hfac

theorem npx5_1_3_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx5_1_3_8_9_val : factSum {1, 3, 8, 9} = 403207 := by decide
theorem npx5_1_3_8_9 : ¬ IsPowerful (factSum {1, 3, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 8, 9} := by
    rw [npx5_1_3_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_3_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx5_1_3_8_9_prime) hfac

theorem npx5_1_4_5_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx5_1_4_5_8_9_10_val : factSum {1, 4, 5, 8, 9, 10} = 4032145 := by decide
theorem npx5_1_4_5_8_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 8, 9, 10} := by
    rw [npx5_1_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx5_1_4_5_8_9_10_prime) hfac

theorem npx5_1_4_6_7_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx5_1_4_6_7_9_10_val : factSum {1, 4, 6, 7, 9, 10} = 3997465 := by decide
theorem npx5_1_4_6_7_9_10 : ¬ IsPowerful (factSum {1, 4, 6, 7, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 9, 10} := by
    rw [npx5_1_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx5_1_4_6_7_9_10_prime) hfac

theorem npx5_1_4_6_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx5_1_4_6_10_val : factSum {1, 4, 6, 10} = 3629545 := by decide
theorem npx5_1_4_6_10 : ¬ IsPowerful (factSum {1, 4, 6, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 10} := by
    rw [npx5_1_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx5_1_4_6_10_prime) hfac

theorem npx5_1_4_7_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx5_1_4_7_9_val : factSum {1, 4, 7, 9} = 367945 := by decide
theorem npx5_1_4_7_9 : ¬ IsPowerful (factSum {1, 4, 7, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 9} := by
    rw [npx5_1_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx5_1_4_7_9_prime) hfac

theorem npx5_1_5_6_7_8_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx5_1_5_6_7_8_10_val : factSum {1, 5, 6, 7, 8, 10} = 3675001 := by decide
theorem npx5_1_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 5, 6, 7, 8, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 5, 6, 7, 8, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 5, 6, 7, 8, 10} := by
    rw [npx5_1_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx5_1_5_6_7_8_10_prime) hfac

theorem npx5_1_5_6_9_prime : (557 : ℕ).Prime := by norm_num
theorem npx5_1_5_6_9_val : factSum {1, 5, 6, 9} = 363721 := by decide
theorem npx5_1_5_6_9 : ¬ IsPowerful (factSum {1, 5, 6, 9}) := by
  have hd : 557 ^ 1 ∣ factSum {1, 5, 6, 9} ∧ ¬ 557 ^ 2 ∣ factSum {1, 5, 6, 9} := by
    rw [npx5_1_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 557) (npx5_1_5_6_9_prime) hfac

theorem npx5_1_5_7_8_prime : (45481 : ℕ).Prime := by norm_num
theorem npx5_1_5_7_8_val : factSum {1, 5, 7, 8} = 45481 := by decide
theorem npx5_1_5_7_8 : ¬ IsPowerful (factSum {1, 5, 7, 8}) := by
  have hd : 45481 ^ 1 ∣ factSum {1, 5, 7, 8} ∧ ¬ 45481 ^ 2 ∣ factSum {1, 5, 7, 8} := by
    rw [npx5_1_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_1_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45481) (npx5_1_5_7_8_prime) hfac

theorem npx5_2_3_4_5_6_7_10_prime : (239 : ℕ).Prime := by norm_num
theorem npx5_2_3_4_5_6_7_10_val : factSum {2, 3, 4, 5, 6, 7, 10} = 3634712 := by decide
theorem npx5_2_3_4_5_6_7_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 10}) := by
  have hd : 239 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 10} ∧ ¬ 239 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 10} := by
    rw [npx5_2_3_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 239) (npx5_2_3_4_5_6_7_10_prime) hfac

theorem npx5_2_3_4_5_6_8_9_prime : (53 : ℕ).Prime := by norm_num
theorem npx5_2_3_4_5_6_8_9_val : factSum {2, 3, 4, 5, 6, 8, 9} = 404072 := by decide
theorem npx5_2_3_4_5_6_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 8, 9}) := by
  have hd : 53 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8, 9} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8, 9} := by
    rw [npx5_2_3_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 53) (npx5_2_3_4_5_6_8_9_prime) hfac

theorem npx5_2_3_4_5_7_prime : (11 : ℕ).Prime := by norm_num
theorem npx5_2_3_4_5_7_val : factSum {2, 3, 4, 5, 7} = 5192 := by decide
theorem npx5_2_3_4_5_7 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 5, 7} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 5, 7} := by
    rw [npx5_2_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx5_2_3_4_5_7_prime) hfac

theorem npx5_2_3_5_8_9_10_prime : (109 : ℕ).Prime := by norm_num
theorem npx5_2_3_5_8_9_10_val : factSum {2, 3, 5, 8, 9, 10} = 4032128 := by decide
theorem npx5_2_3_5_8_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 8, 9, 10}) := by
  have hd : 109 ^ 1 ∣ factSum {2, 3, 5, 8, 9, 10} ∧ ¬ 109 ^ 2 ∣ factSum {2, 3, 5, 8, 9, 10} := by
    rw [npx5_2_3_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 109) (npx5_2_3_5_8_9_10_prime) hfac

theorem npx5_2_3_6_7_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx5_2_3_6_7_9_10_val : factSum {2, 3, 6, 7, 9, 10} = 3997448 := by decide
theorem npx5_2_3_6_7_9_10 : ¬ IsPowerful (factSum {2, 3, 6, 7, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 9, 10} := by
    rw [npx5_2_3_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx5_2_3_6_7_9_10_prime) hfac

theorem npx5_2_3_6_10_prime : (47 : ℕ).Prime := by norm_num
theorem npx5_2_3_6_10_val : factSum {2, 3, 6, 10} = 3629528 := by decide
theorem npx5_2_3_6_10 : ¬ IsPowerful (factSum {2, 3, 6, 10}) := by
  have hd : 47 ^ 1 ∣ factSum {2, 3, 6, 10} ∧ ¬ 47 ^ 2 ∣ factSum {2, 3, 6, 10} := by
    rw [npx5_2_3_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx5_2_3_6_10_prime) hfac

theorem npx5_2_3_7_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx5_2_3_7_9_val : factSum {2, 3, 7, 9} = 367928 := by decide
theorem npx5_2_3_7_9 : ¬ IsPowerful (factSum {2, 3, 7, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 7, 9} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 7, 9} := by
    rw [npx5_2_3_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_3_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx5_2_3_7_9_prime) hfac

theorem npx5_2_4_5_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_4_5_7_9_10_val : factSum {2, 4, 5, 7, 9, 10} = 3996866 := by decide
theorem npx5_2_4_5_7_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 9, 10} := by
    rw [npx5_2_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_4_5_7_9_10_prime) hfac

theorem npx5_2_4_5_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_4_5_10_val : factSum {2, 4, 5, 10} = 3628946 := by decide
theorem npx5_2_4_5_10 : ¬ IsPowerful (factSum {2, 4, 5, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 10} := by
    rw [npx5_2_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_4_5_10_prime) hfac

theorem npx5_2_4_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_4_6_7_8_10_val : factSum {2, 4, 6, 7, 8, 10} = 3674906 := by decide
theorem npx5_2_4_6_7_8_10 : ¬ IsPowerful (factSum {2, 4, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 8, 10} := by
    rw [npx5_2_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_4_6_7_8_10_prime) hfac

theorem npx5_2_4_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_4_6_9_val : factSum {2, 4, 6, 9} = 363626 := by decide
theorem npx5_2_4_6_9 : ¬ IsPowerful (factSum {2, 4, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 9} := by
    rw [npx5_2_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_4_6_9_prime) hfac

theorem npx5_2_4_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_4_7_8_val : factSum {2, 4, 7, 8} = 45386 := by decide
theorem npx5_2_4_7_8 : ¬ IsPowerful (factSum {2, 4, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 8} := by
    rw [npx5_2_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_4_7_8_prime) hfac

theorem npx5_2_5_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_5_6_7_8_9_val : factSum {2, 5, 6, 7, 8, 9} = 409082 := by decide
theorem npx5_2_5_6_7_8_9 : ¬ IsPowerful (factSum {2, 5, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 8, 9} := by
    rw [npx5_2_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_5_6_7_8_9_prime) hfac

theorem npx5_2_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_5_6_8_val : factSum {2, 5, 6, 8} = 41162 := by decide
theorem npx5_2_5_6_8 : ¬ IsPowerful (factSum {2, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 8} := by
    rw [npx5_2_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_5_6_8_prime) hfac

theorem npx5_2_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_2_9_10_val : factSum {2, 9, 10} = 3991682 := by decide
theorem npx5_2_9_10 : ¬ IsPowerful (factSum {2, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 9, 10} := by
    rw [npx5_2_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_2_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_2_9_10_prime) hfac

theorem npx5_3_4_5_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_4_5_6_9_10_val : factSum {3, 4, 5, 6, 9, 10} = 3992550 := by decide
theorem npx5_3_4_5_6_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 9, 10} := by
    rw [npx5_3_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_4_5_6_9_10_prime) hfac

theorem npx5_3_4_5_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_4_5_7_8_10_val : factSum {3, 4, 5, 7, 8, 10} = 3674310 := by decide
theorem npx5_3_4_5_7_8_10 : ¬ IsPowerful (factSum {3, 4, 5, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 8, 10} := by
    rw [npx5_3_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_4_5_7_8_10_prime) hfac

theorem npx5_3_4_5_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_4_5_9_val : factSum {3, 4, 5, 9} = 363030 := by decide
theorem npx5_3_4_5_9 : ¬ IsPowerful (factSum {3, 4, 5, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 9} := by
    rw [npx5_3_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_4_5_9_prime) hfac

theorem npx5_3_4_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_4_6_7_8_9_val : factSum {3, 4, 6, 7, 8, 9} = 408990 := by decide
theorem npx5_3_4_6_7_8_9 : ¬ IsPowerful (factSum {3, 4, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 8, 9} := by
    rw [npx5_3_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_4_6_7_8_9_prime) hfac

theorem npx5_3_4_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_4_6_8_val : factSum {3, 4, 6, 8} = 41070 := by decide
theorem npx5_3_4_6_8 : ¬ IsPowerful (factSum {3, 4, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 8} := by
    rw [npx5_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_4_6_8_prime) hfac

theorem npx5_3_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_5_6_7_val : factSum {3, 5, 6, 7} = 5886 := by decide
theorem npx5_3_5_6_7 : ¬ IsPowerful (factSum {3, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7} := by
    rw [npx5_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_5_6_7_prime) hfac

theorem npx5_3_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_7_8_9_10_val : factSum {3, 7, 8, 9, 10} = 4037046 := by decide
theorem npx5_3_7_8_9_10 : ¬ IsPowerful (factSum {3, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 8, 9, 10} := by
    rw [npx5_3_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_7_8_9_10_prime) hfac

theorem npx5_3_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx5_3_8_10_val : factSum {3, 8, 10} = 3669126 := by decide
theorem npx5_3_8_10 : ¬ IsPowerful (factSum {3, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 8, 10} := by
    rw [npx5_3_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_3_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx5_3_8_10_prime) hfac

theorem npx5_4_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_4_6_8_9_10_val : factSum {4, 6, 8, 9, 10} = 4032744 := by decide
theorem npx5_4_6_8_9_10 : ¬ IsPowerful (factSum {4, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 8, 9, 10} := by
    rw [npx5_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_4_6_8_9_10_prime) hfac

theorem npx5_4_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_4_7_10_val : factSum {4, 7, 10} = 3633864 := by decide
theorem npx5_4_7_10 : ¬ IsPowerful (factSum {4, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 10} := by
    rw [npx5_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_4_7_10_prime) hfac

theorem npx5_4_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_4_8_9_val : factSum {4, 8, 9} = 403224 := by decide
theorem npx5_4_8_9 : ¬ IsPowerful (factSum {4, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 8, 9} := by
    rw [npx5_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_4_8_9_prime) hfac

theorem npx5_5_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_5_val : factSum {5} = 120 := by decide
theorem npx5_5 : ¬ IsPowerful (factSum {5}) := by
  have hd : 3 ^ 1 ∣ factSum {5} ∧ ¬ 3 ^ 2 ∣ factSum {5} := by
    rw [npx5_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_5_prime) hfac

theorem npx5_5_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_5_6_7_9_10_val : factSum {5, 6, 7, 9, 10} = 3997560 := by decide
theorem npx5_5_6_7_9_10 : ¬ IsPowerful (factSum {5, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 9, 10} := by
    rw [npx5_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_5_6_7_9_10_prime) hfac

theorem npx5_5_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_5_6_10_val : factSum {5, 6, 10} = 3629640 := by decide
theorem npx5_5_6_10 : ¬ IsPowerful (factSum {5, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 10} := by
    rw [npx5_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_5_6_10_prime) hfac

theorem npx5_5_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx5_5_7_9_val : factSum {5, 7, 9} = 368040 := by decide
theorem npx5_5_7_9 : ¬ IsPowerful (factSum {5, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 9} := by
    rw [npx5_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx5_5_7_9_prime) hfac

theorem npx5_6_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx5_6_7_8_val : factSum {6, 7, 8} = 46080 := by decide
theorem npx5_6_7_8 : ¬ IsPowerful (factSum {6, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 8} := by
    rw [npx5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx5_6_7_8_prime) hfac

/-- Shard 5: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_5_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 5)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_5 := by
  decide

/-- Every member of `excluded10_5` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_5 :
    ∀ S ∈ excluded10_5, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_5, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx5_1_2_3_4_5_6
  · subst h; exact npx5_1_2_3_4_5_6_7_9
  · subst h; exact npx5_1_2_3_4_8_9_10
  · subst h; exact npx5_1_2_3_5_7_9_10
  · subst h; exact npx5_1_2_3_5_10
  · subst h; exact npx5_1_2_4_5_6_9_10
  · subst h; exact npx5_1_2_4_5_7_8_10
  · subst h; exact npx5_1_2_4_5_9
  · subst h; exact npx5_1_2_4_6_7_8_9
  · subst h; exact npx5_1_2_5_6_7
  · subst h; exact npx5_1_2_7_8_9_10
  · subst h; exact npx5_1_2_8_10
  · subst h; exact npx5_1_3_4_5_6_7_8_9_10
  · subst h; exact npx5_1_3_4_5_6_8_10
  · subst h; exact npx5_1_3_4_5_7_8_9
  · subst h; exact npx5_1_3_4_5_8
  · subst h; exact npx5_1_3_4_6_7
  · subst h; exact npx5_1_3_6_8_9_10
  · subst h; exact npx5_1_3_7_10
  · subst h; exact npx5_1_3_8_9
  · subst h; exact npx5_1_4_5_8_9_10
  · subst h; exact npx5_1_4_6_7_9_10
  · subst h; exact npx5_1_4_6_10
  · subst h; exact npx5_1_4_7_9
  · subst h; exact npx5_1_5_6_7_8_10
  · subst h; exact npx5_1_5_6_9
  · subst h; exact npx5_1_5_7_8
  · subst h; exact npx5_2_3_4_5_6_7_10
  · subst h; exact npx5_2_3_4_5_6_8_9
  · subst h; exact npx5_2_3_4_5_7
  · subst h; exact npx5_2_3_5_8_9_10
  · subst h; exact npx5_2_3_6_7_9_10
  · subst h; exact npx5_2_3_6_10
  · subst h; exact npx5_2_3_7_9
  · subst h; exact npx5_2_4_5_7_9_10
  · subst h; exact npx5_2_4_5_10
  · subst h; exact npx5_2_4_6_7_8_10
  · subst h; exact npx5_2_4_6_9
  · subst h; exact npx5_2_4_7_8
  · subst h; exact npx5_2_5_6_7_8_9
  · subst h; exact npx5_2_5_6_8
  · subst h; exact npx5_2_9_10
  · subst h; exact npx5_3_4_5_6_9_10
  · subst h; exact npx5_3_4_5_7_8_10
  · subst h; exact npx5_3_4_5_9
  · subst h; exact npx5_3_4_6_7_8_9
  · subst h; exact npx5_3_4_6_8
  · subst h; exact npx5_3_5_6_7
  · subst h; exact npx5_3_7_8_9_10
  · subst h; exact npx5_3_8_10
  · subst h; exact npx5_4_6_8_9_10
  · subst h; exact npx5_4_7_10
  · subst h; exact npx5_4_8_9
  · subst h; exact npx5_5
  · subst h; exact npx5_5_6_7_9_10
  · subst h; exact npx5_5_6_10
  · subst h; exact npx5_5_7_9
  · subst h; exact npx5_6_7_8

/-- Shard 5: powerfulness forces membership in the twenty-three. -/
theorem shard_5 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 5)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_5_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_5 S hex)

/-! ## Shard 6: `S.sum % 16 = 6` -/

/-- The excluded members of shard 6. -/
def excluded10_6 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 7, 10},
   {1, 2, 3, 4, 5, 6, 8, 9},
   {1, 2, 3, 4, 5, 7},
   {1, 2, 3, 5, 8, 9, 10},
   {1, 2, 3, 6, 7, 9, 10},
   {1, 2, 3, 6, 10},
   {1, 2, 3, 7, 9},
   {1, 2, 4, 5, 7, 9, 10},
   {1, 2, 4, 5, 10},
   {1, 2, 4, 6, 7, 8, 10},
   {1, 2, 4, 6, 9},
   {1, 2, 5, 6, 7, 8, 9},
   {1, 2, 5, 6, 8},
   {1, 2, 9, 10},
   {1, 3, 4, 5, 6, 9, 10},
   {1, 3, 4, 5, 7, 8, 10},
   {1, 3, 4, 5, 9},
   {1, 3, 4, 6, 7, 8, 9},
   {1, 3, 4, 6, 8},
   {1, 3, 5, 6, 7},
   {1, 3, 7, 8, 9, 10},
   {1, 3, 8, 10},
   {1, 4, 6, 8, 9, 10},
   {1, 4, 7, 10},
   {1, 5, 6, 7, 9, 10},
   {1, 5, 6, 10},
   {1, 5, 7, 9},
   {1, 6, 7, 8},
   {2, 3, 4, 5, 6, 7, 8, 9, 10},
   {2, 3, 4, 5, 6, 8, 10},
   {2, 3, 4, 5, 7, 8, 9},
   {2, 3, 4, 5, 8},
   {2, 3, 4, 6, 7},
   {2, 3, 6, 8, 9, 10},
   {2, 3, 7, 10},
   {2, 3, 8, 9},
   {2, 4},
   {2, 4, 5, 8, 9, 10},
   {2, 4, 6, 7, 9, 10},
   {2, 4, 6, 10},
   {2, 4, 7, 9},
   {2, 5, 6, 7, 8, 10},
   {2, 5, 6, 9},
   {2, 5, 7, 8},
   {3, 4, 5, 7, 9, 10},
   {3, 4, 5, 10},
   {3, 4, 6, 7, 8, 10},
   {3, 4, 6, 9},
   {3, 4, 7, 8},
   {3, 5, 6, 7, 8, 9},
   {3, 5, 6, 8},
   {3, 9, 10},
   {4, 5, 6, 7},
   {4, 7, 8, 9, 10},
   {4, 8, 10},
   {5, 6, 8, 9, 10},
   {5, 7, 10},
   {5, 8, 9},
   {6},
   {6, 7, 9}}

theorem npx6_1_2_3_4_5_6_7_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_4_5_6_7_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 10} = 3634713 := by decide
theorem npx6_1_2_3_4_5_6_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 10} := by
    rw [npx6_1_2_3_4_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_4_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx6_1_2_3_4_5_6_7_10_prime) hfac

theorem npx6_1_2_3_4_5_6_8_9_prime : (17 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_4_5_6_8_9_val : factSum {1, 2, 3, 4, 5, 6, 8, 9} = 404073 := by decide
theorem npx6_1_2_3_4_5_6_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 8, 9}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9} := by
    rw [npx6_1_2_3_4_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_4_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx6_1_2_3_4_5_6_8_9_prime) hfac

theorem npx6_1_2_3_4_5_7_prime : (577 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_4_5_7_val : factSum {1, 2, 3, 4, 5, 7} = 5193 := by decide
theorem npx6_1_2_3_4_5_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7}) := by
  have hd : 577 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7} ∧ ¬ 577 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7} := by
    rw [npx6_1_2_3_4_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_4_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 577) (npx6_1_2_3_4_5_7_prime) hfac

theorem npx6_1_2_3_5_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_5_8_9_10_val : factSum {1, 2, 3, 5, 8, 9, 10} = 4032129 := by decide
theorem npx6_1_2_3_5_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 8, 9, 10} := by
    rw [npx6_1_2_3_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_1_2_3_5_8_9_10_prime) hfac

theorem npx6_1_2_3_6_7_9_10_prime : (541 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_6_7_9_10_val : factSum {1, 2, 3, 6, 7, 9, 10} = 3997449 := by decide
theorem npx6_1_2_3_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 9, 10}) := by
  have hd : 541 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 9, 10} ∧ ¬ 541 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 9, 10} := by
    rw [npx6_1_2_3_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 541) (npx6_1_2_3_6_7_9_10_prime) hfac

theorem npx6_1_2_3_6_10_prime : (44809 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_6_10_val : factSum {1, 2, 3, 6, 10} = 3629529 := by decide
theorem npx6_1_2_3_6_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 10}) := by
  have hd : 44809 ^ 1 ∣ factSum {1, 2, 3, 6, 10} ∧ ¬ 44809 ^ 2 ∣ factSum {1, 2, 3, 6, 10} := by
    rw [npx6_1_2_3_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 44809) (npx6_1_2_3_6_10_prime) hfac

theorem npx6_1_2_3_7_9_prime : (13627 : ℕ).Prime := by norm_num
theorem npx6_1_2_3_7_9_val : factSum {1, 2, 3, 7, 9} = 367929 := by decide
theorem npx6_1_2_3_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 7, 9}) := by
  have hd : 13627 ^ 1 ∣ factSum {1, 2, 3, 7, 9} ∧ ¬ 13627 ^ 2 ∣ factSum {1, 2, 3, 7, 9} := by
    rw [npx6_1_2_3_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_3_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13627) (npx6_1_2_3_7_9_prime) hfac

theorem npx6_1_2_4_5_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_1_2_4_5_7_9_10_val : factSum {1, 2, 4, 5, 7, 9, 10} = 3996867 := by decide
theorem npx6_1_2_4_5_7_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 9, 10} := by
    rw [npx6_1_2_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_1_2_4_5_7_9_10_prime) hfac

theorem npx6_1_2_4_5_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_1_2_4_5_10_val : factSum {1, 2, 4, 5, 10} = 3628947 := by decide
theorem npx6_1_2_4_5_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 10} := by
    rw [npx6_1_2_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_1_2_4_5_10_prime) hfac

theorem npx6_1_2_4_6_7_8_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx6_1_2_4_6_7_8_10_val : factSum {1, 2, 4, 6, 7, 8, 10} = 3674907 := by decide
theorem npx6_1_2_4_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 8, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8, 10} := by
    rw [npx6_1_2_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx6_1_2_4_6_7_8_10_prime) hfac

theorem npx6_1_2_4_6_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx6_1_2_4_6_9_val : factSum {1, 2, 4, 6, 9} = 363627 := by decide
theorem npx6_1_2_4_6_9 : ¬ IsPowerful (factSum {1, 2, 4, 6, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 4, 6, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 6, 9} := by
    rw [npx6_1_2_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx6_1_2_4_6_9_prime) hfac

theorem npx6_1_2_5_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_1_2_5_6_7_8_9_val : factSum {1, 2, 5, 6, 7, 8, 9} = 409083 := by decide
theorem npx6_1_2_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 8, 9} := by
    rw [npx6_1_2_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_1_2_5_6_7_8_9_prime) hfac

theorem npx6_1_2_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_1_2_5_6_8_val : factSum {1, 2, 5, 6, 8} = 41163 := by decide
theorem npx6_1_2_5_6_8 : ¬ IsPowerful (factSum {1, 2, 5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 8} := by
    rw [npx6_1_2_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_1_2_5_6_8_prime) hfac

theorem npx6_1_2_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_1_2_9_10_val : factSum {1, 2, 9, 10} = 3991683 := by decide
theorem npx6_1_2_9_10 : ¬ IsPowerful (factSum {1, 2, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 9, 10} := by
    rw [npx6_1_2_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_2_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_1_2_9_10_prime) hfac

theorem npx6_1_3_4_5_6_9_10_prime : (1087 : ℕ).Prime := by norm_num
theorem npx6_1_3_4_5_6_9_10_val : factSum {1, 3, 4, 5, 6, 9, 10} = 3992551 := by decide
theorem npx6_1_3_4_5_6_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 9, 10}) := by
  have hd : 1087 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 9, 10} ∧ ¬ 1087 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 9, 10} := by
    rw [npx6_1_3_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1087) (npx6_1_3_4_5_6_9_10_prime) hfac

theorem npx6_1_3_4_5_7_8_10_prime : (337 : ℕ).Prime := by norm_num
theorem npx6_1_3_4_5_7_8_10_val : factSum {1, 3, 4, 5, 7, 8, 10} = 3674311 := by decide
theorem npx6_1_3_4_5_7_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 8, 10}) := by
  have hd : 337 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8, 10} ∧ ¬ 337 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8, 10} := by
    rw [npx6_1_3_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 337) (npx6_1_3_4_5_7_8_10_prime) hfac

theorem npx6_1_3_4_5_9_prime : (89 : ℕ).Prime := by norm_num
theorem npx6_1_3_4_5_9_val : factSum {1, 3, 4, 5, 9} = 363031 := by decide
theorem npx6_1_3_4_5_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 9}) := by
  have hd : 89 ^ 1 ∣ factSum {1, 3, 4, 5, 9} ∧ ¬ 89 ^ 2 ∣ factSum {1, 3, 4, 5, 9} := by
    rw [npx6_1_3_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 89) (npx6_1_3_4_5_9_prime) hfac

theorem npx6_1_3_4_6_7_8_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx6_1_3_4_6_7_8_9_val : factSum {1, 3, 4, 6, 7, 8, 9} = 408991 := by decide
theorem npx6_1_3_4_6_7_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 8, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8, 9} := by
    rw [npx6_1_3_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx6_1_3_4_6_7_8_9_prime) hfac

theorem npx6_1_3_4_6_8_prime : (67 : ℕ).Prime := by norm_num
theorem npx6_1_3_4_6_8_val : factSum {1, 3, 4, 6, 8} = 41071 := by decide
theorem npx6_1_3_4_6_8 : ¬ IsPowerful (factSum {1, 3, 4, 6, 8}) := by
  have hd : 67 ^ 1 ∣ factSum {1, 3, 4, 6, 8} ∧ ¬ 67 ^ 2 ∣ factSum {1, 3, 4, 6, 8} := by
    rw [npx6_1_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 67) (npx6_1_3_4_6_8_prime) hfac

theorem npx6_1_3_5_6_7_prime : (7 : ℕ).Prime := by norm_num
theorem npx6_1_3_5_6_7_val : factSum {1, 3, 5, 6, 7} = 5887 := by decide
theorem npx6_1_3_5_6_7 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7} := by
    rw [npx6_1_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx6_1_3_5_6_7_prime) hfac

theorem npx6_1_3_7_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx6_1_3_7_8_9_10_val : factSum {1, 3, 7, 8, 9, 10} = 4037047 := by decide
theorem npx6_1_3_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 7, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8, 9, 10} := by
    rw [npx6_1_3_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx6_1_3_7_8_9_10_prime) hfac

theorem npx6_1_3_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx6_1_3_8_10_val : factSum {1, 3, 8, 10} = 3669127 := by decide
theorem npx6_1_3_8_10 : ¬ IsPowerful (factSum {1, 3, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 8, 10} := by
    rw [npx6_1_3_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_3_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx6_1_3_8_10_prime) hfac

theorem npx6_1_4_6_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx6_1_4_6_8_9_10_val : factSum {1, 4, 6, 8, 9, 10} = 4032745 := by decide
theorem npx6_1_4_6_8_9_10 : ¬ IsPowerful (factSum {1, 4, 6, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 8, 9, 10} := by
    rw [npx6_1_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx6_1_4_6_8_9_10_prime) hfac

theorem npx6_1_4_7_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx6_1_4_7_10_val : factSum {1, 4, 7, 10} = 3633865 := by decide
theorem npx6_1_4_7_10 : ¬ IsPowerful (factSum {1, 4, 7, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 10} := by
    rw [npx6_1_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx6_1_4_7_10_prime) hfac

theorem npx6_1_5_6_7_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx6_1_5_6_7_9_10_val : factSum {1, 5, 6, 7, 9, 10} = 3997561 := by decide
theorem npx6_1_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 5, 6, 7, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 5, 6, 7, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 5, 6, 7, 9, 10} := by
    rw [npx6_1_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx6_1_5_6_7_9_10_prime) hfac

theorem npx6_1_5_6_10_prime : (821 : ℕ).Prime := by norm_num
theorem npx6_1_5_6_10_val : factSum {1, 5, 6, 10} = 3629641 := by decide
theorem npx6_1_5_6_10 : ¬ IsPowerful (factSum {1, 5, 6, 10}) := by
  have hd : 821 ^ 1 ∣ factSum {1, 5, 6, 10} ∧ ¬ 821 ^ 2 ∣ factSum {1, 5, 6, 10} := by
    rw [npx6_1_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 821) (npx6_1_5_6_10_prime) hfac

theorem npx6_1_5_7_9_prime : (113 : ℕ).Prime := by norm_num
theorem npx6_1_5_7_9_val : factSum {1, 5, 7, 9} = 368041 := by decide
theorem npx6_1_5_7_9 : ¬ IsPowerful (factSum {1, 5, 7, 9}) := by
  have hd : 113 ^ 1 ∣ factSum {1, 5, 7, 9} ∧ ¬ 113 ^ 2 ∣ factSum {1, 5, 7, 9} := by
    rw [npx6_1_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 113) (npx6_1_5_7_9_prime) hfac

theorem npx6_1_6_7_8_prime : (7 : ℕ).Prime := by norm_num
theorem npx6_1_6_7_8_val : factSum {1, 6, 7, 8} = 46081 := by decide
theorem npx6_1_6_7_8 : ¬ IsPowerful (factSum {1, 6, 7, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8} := by
    rw [npx6_1_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_1_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx6_1_6_7_8_prime) hfac

theorem npx6_2_3_4_5_6_7_8_9_10_prime : (71 : ℕ).Prime := by norm_num
theorem npx6_2_3_4_5_6_7_8_9_10_val : factSum {2, 3, 4, 5, 6, 7, 8, 9, 10} = 4037912 := by decide
theorem npx6_2_3_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 71 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx6_2_3_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx6_2_3_4_5_6_7_8_9_10_prime) hfac

theorem npx6_2_3_4_5_6_8_10_prime : (41 : ℕ).Prime := by norm_num
theorem npx6_2_3_4_5_6_8_10_val : factSum {2, 3, 4, 5, 6, 8, 10} = 3669992 := by decide
theorem npx6_2_3_4_5_6_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 8, 10}) := by
  have hd : 41 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8, 10} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8, 10} := by
    rw [npx6_2_3_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx6_2_3_4_5_6_8_10_prime) hfac

theorem npx6_2_3_4_5_7_8_9_prime : (71 : ℕ).Prime := by norm_num
theorem npx6_2_3_4_5_7_8_9_val : factSum {2, 3, 4, 5, 7, 8, 9} = 408392 := by decide
theorem npx6_2_3_4_5_7_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 8, 9}) := by
  have hd : 71 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8, 9} ∧ ¬ 71 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8, 9} := by
    rw [npx6_2_3_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx6_2_3_4_5_7_8_9_prime) hfac

theorem npx6_2_3_4_5_8_prime : (5059 : ℕ).Prime := by norm_num
theorem npx6_2_3_4_5_8_val : factSum {2, 3, 4, 5, 8} = 40472 := by decide
theorem npx6_2_3_4_5_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 8}) := by
  have hd : 5059 ^ 1 ∣ factSum {2, 3, 4, 5, 8} ∧ ¬ 5059 ^ 2 ∣ factSum {2, 3, 4, 5, 8} := by
    rw [npx6_2_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5059) (npx6_2_3_4_5_8_prime) hfac

theorem npx6_2_3_4_6_7_prime : (181 : ℕ).Prime := by norm_num
theorem npx6_2_3_4_6_7_val : factSum {2, 3, 4, 6, 7} = 5792 := by decide
theorem npx6_2_3_4_6_7 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7}) := by
  have hd : 181 ^ 1 ∣ factSum {2, 3, 4, 6, 7} ∧ ¬ 181 ^ 2 ∣ factSum {2, 3, 4, 6, 7} := by
    rw [npx6_2_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 181) (npx6_2_3_4_6_7_prime) hfac

theorem npx6_2_3_6_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx6_2_3_6_8_9_10_val : factSum {2, 3, 6, 8, 9, 10} = 4032728 := by decide
theorem npx6_2_3_6_8_9_10 : ¬ IsPowerful (factSum {2, 3, 6, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8, 9, 10} := by
    rw [npx6_2_3_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx6_2_3_6_8_9_10_prime) hfac

theorem npx6_2_3_7_10_prime : (454231 : ℕ).Prime := by norm_num
theorem npx6_2_3_7_10_val : factSum {2, 3, 7, 10} = 3633848 := by decide
theorem npx6_2_3_7_10 : ¬ IsPowerful (factSum {2, 3, 7, 10}) := by
  have hd : 454231 ^ 1 ∣ factSum {2, 3, 7, 10} ∧ ¬ 454231 ^ 2 ∣ factSum {2, 3, 7, 10} := by
    rw [npx6_2_3_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 454231) (npx6_2_3_7_10_prime) hfac

theorem npx6_2_3_8_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx6_2_3_8_9_val : factSum {2, 3, 8, 9} = 403208 := by decide
theorem npx6_2_3_8_9 : ¬ IsPowerful (factSum {2, 3, 8, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 8, 9} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 8, 9} := by
    rw [npx6_2_3_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_3_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx6_2_3_8_9_prime) hfac

theorem npx6_2_4_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_4_val : factSum {2, 4} = 26 := by decide
theorem npx6_2_4 : ¬ IsPowerful (factSum {2, 4}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4} := by
    rw [npx6_2_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_4_prime) hfac

theorem npx6_2_4_5_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_4_5_8_9_10_val : factSum {2, 4, 5, 8, 9, 10} = 4032146 := by decide
theorem npx6_2_4_5_8_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 8, 9, 10} := by
    rw [npx6_2_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_4_5_8_9_10_prime) hfac

theorem npx6_2_4_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_4_6_7_9_10_val : factSum {2, 4, 6, 7, 9, 10} = 3997466 := by decide
theorem npx6_2_4_6_7_9_10 : ¬ IsPowerful (factSum {2, 4, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 9, 10} := by
    rw [npx6_2_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_4_6_7_9_10_prime) hfac

theorem npx6_2_4_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_4_6_10_val : factSum {2, 4, 6, 10} = 3629546 := by decide
theorem npx6_2_4_6_10 : ¬ IsPowerful (factSum {2, 4, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 10} := by
    rw [npx6_2_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_4_6_10_prime) hfac

theorem npx6_2_4_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_4_7_9_val : factSum {2, 4, 7, 9} = 367946 := by decide
theorem npx6_2_4_7_9 : ¬ IsPowerful (factSum {2, 4, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 9} := by
    rw [npx6_2_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_4_7_9_prime) hfac

theorem npx6_2_5_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_5_6_7_8_10_val : factSum {2, 5, 6, 7, 8, 10} = 3675002 := by decide
theorem npx6_2_5_6_7_8_10 : ¬ IsPowerful (factSum {2, 5, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 8, 10} := by
    rw [npx6_2_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_5_6_7_8_10_prime) hfac

theorem npx6_2_5_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_5_6_9_val : factSum {2, 5, 6, 9} = 363722 := by decide
theorem npx6_2_5_6_9 : ¬ IsPowerful (factSum {2, 5, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 9} := by
    rw [npx6_2_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_5_6_9_prime) hfac

theorem npx6_2_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_2_5_7_8_val : factSum {2, 5, 7, 8} = 45482 := by decide
theorem npx6_2_5_7_8 : ¬ IsPowerful (factSum {2, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 8} := by
    rw [npx6_2_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_2_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_2_5_7_8_prime) hfac

theorem npx6_3_4_5_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_4_5_7_9_10_val : factSum {3, 4, 5, 7, 9, 10} = 3996870 := by decide
theorem npx6_3_4_5_7_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 9, 10} := by
    rw [npx6_3_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_4_5_7_9_10_prime) hfac

theorem npx6_3_4_5_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_4_5_10_val : factSum {3, 4, 5, 10} = 3628950 := by decide
theorem npx6_3_4_5_10 : ¬ IsPowerful (factSum {3, 4, 5, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 10} := by
    rw [npx6_3_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_4_5_10_prime) hfac

theorem npx6_3_4_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_4_6_7_8_10_val : factSum {3, 4, 6, 7, 8, 10} = 3674910 := by decide
theorem npx6_3_4_6_7_8_10 : ¬ IsPowerful (factSum {3, 4, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 8, 10} := by
    rw [npx6_3_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_4_6_7_8_10_prime) hfac

theorem npx6_3_4_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_4_6_9_val : factSum {3, 4, 6, 9} = 363630 := by decide
theorem npx6_3_4_6_9 : ¬ IsPowerful (factSum {3, 4, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 9} := by
    rw [npx6_3_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_4_6_9_prime) hfac

theorem npx6_3_4_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_4_7_8_val : factSum {3, 4, 7, 8} = 45390 := by decide
theorem npx6_3_4_7_8 : ¬ IsPowerful (factSum {3, 4, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 8} := by
    rw [npx6_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_4_7_8_prime) hfac

theorem npx6_3_5_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_5_6_7_8_9_val : factSum {3, 5, 6, 7, 8, 9} = 409086 := by decide
theorem npx6_3_5_6_7_8_9 : ¬ IsPowerful (factSum {3, 5, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 8, 9} := by
    rw [npx6_3_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_5_6_7_8_9_prime) hfac

theorem npx6_3_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_5_6_8_val : factSum {3, 5, 6, 8} = 41166 := by decide
theorem npx6_3_5_6_8 : ¬ IsPowerful (factSum {3, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 8} := by
    rw [npx6_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_5_6_8_prime) hfac

theorem npx6_3_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx6_3_9_10_val : factSum {3, 9, 10} = 3991686 := by decide
theorem npx6_3_9_10 : ¬ IsPowerful (factSum {3, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 9, 10} := by
    rw [npx6_3_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_3_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx6_3_9_10_prime) hfac

theorem npx6_4_5_6_7_prime : (41 : ℕ).Prime := by norm_num
theorem npx6_4_5_6_7_val : factSum {4, 5, 6, 7} = 5904 := by decide
theorem npx6_4_5_6_7 : ¬ IsPowerful (factSum {4, 5, 6, 7}) := by
  have hd : 41 ^ 1 ∣ factSum {4, 5, 6, 7} ∧ ¬ 41 ^ 2 ∣ factSum {4, 5, 6, 7} := by
    rw [npx6_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx6_4_5_6_7_prime) hfac

theorem npx6_4_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_4_7_8_9_10_val : factSum {4, 7, 8, 9, 10} = 4037064 := by decide
theorem npx6_4_7_8_9_10 : ¬ IsPowerful (factSum {4, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 8, 9, 10} := by
    rw [npx6_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_4_7_8_9_10_prime) hfac

theorem npx6_4_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_4_8_10_val : factSum {4, 8, 10} = 3669144 := by decide
theorem npx6_4_8_10 : ¬ IsPowerful (factSum {4, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 8, 10} := by
    rw [npx6_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_4_8_10_prime) hfac

theorem npx6_5_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_5_6_8_9_10_val : factSum {5, 6, 8, 9, 10} = 4032840 := by decide
theorem npx6_5_6_8_9_10 : ¬ IsPowerful (factSum {5, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 8, 9, 10} := by
    rw [npx6_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_5_6_8_9_10_prime) hfac

theorem npx6_5_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_5_7_10_val : factSum {5, 7, 10} = 3633960 := by decide
theorem npx6_5_7_10 : ¬ IsPowerful (factSum {5, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 10} := by
    rw [npx6_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_5_7_10_prime) hfac

theorem npx6_5_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx6_5_8_9_val : factSum {5, 8, 9} = 403320 := by decide
theorem npx6_5_8_9 : ¬ IsPowerful (factSum {5, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 8, 9} := by
    rw [npx6_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx6_5_8_9_prime) hfac

theorem npx6_6_prime : (5 : ℕ).Prime := by norm_num
theorem npx6_6_val : factSum {6} = 720 := by decide
theorem npx6_6 : ¬ IsPowerful (factSum {6}) := by
  have hd : 5 ^ 1 ∣ factSum {6} ∧ ¬ 5 ^ 2 ∣ factSum {6} := by
    rw [npx6_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx6_6_prime) hfac

theorem npx6_6_7_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx6_6_7_9_val : factSum {6, 7, 9} = 368640 := by decide
theorem npx6_6_7_9 : ¬ IsPowerful (factSum {6, 7, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 9} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 9} := by
    rw [npx6_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx6_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx6_6_7_9_prime) hfac

/-- Shard 6: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_6_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 6)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_6 := by
  decide

/-- Every member of `excluded10_6` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_6 :
    ∀ S ∈ excluded10_6, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_6, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx6_1_2_3_4_5_6_7_10
  · subst h; exact npx6_1_2_3_4_5_6_8_9
  · subst h; exact npx6_1_2_3_4_5_7
  · subst h; exact npx6_1_2_3_5_8_9_10
  · subst h; exact npx6_1_2_3_6_7_9_10
  · subst h; exact npx6_1_2_3_6_10
  · subst h; exact npx6_1_2_3_7_9
  · subst h; exact npx6_1_2_4_5_7_9_10
  · subst h; exact npx6_1_2_4_5_10
  · subst h; exact npx6_1_2_4_6_7_8_10
  · subst h; exact npx6_1_2_4_6_9
  · subst h; exact npx6_1_2_5_6_7_8_9
  · subst h; exact npx6_1_2_5_6_8
  · subst h; exact npx6_1_2_9_10
  · subst h; exact npx6_1_3_4_5_6_9_10
  · subst h; exact npx6_1_3_4_5_7_8_10
  · subst h; exact npx6_1_3_4_5_9
  · subst h; exact npx6_1_3_4_6_7_8_9
  · subst h; exact npx6_1_3_4_6_8
  · subst h; exact npx6_1_3_5_6_7
  · subst h; exact npx6_1_3_7_8_9_10
  · subst h; exact npx6_1_3_8_10
  · subst h; exact npx6_1_4_6_8_9_10
  · subst h; exact npx6_1_4_7_10
  · subst h; exact npx6_1_5_6_7_9_10
  · subst h; exact npx6_1_5_6_10
  · subst h; exact npx6_1_5_7_9
  · subst h; exact npx6_1_6_7_8
  · subst h; exact npx6_2_3_4_5_6_7_8_9_10
  · subst h; exact npx6_2_3_4_5_6_8_10
  · subst h; exact npx6_2_3_4_5_7_8_9
  · subst h; exact npx6_2_3_4_5_8
  · subst h; exact npx6_2_3_4_6_7
  · subst h; exact npx6_2_3_6_8_9_10
  · subst h; exact npx6_2_3_7_10
  · subst h; exact npx6_2_3_8_9
  · subst h; exact npx6_2_4
  · subst h; exact npx6_2_4_5_8_9_10
  · subst h; exact npx6_2_4_6_7_9_10
  · subst h; exact npx6_2_4_6_10
  · subst h; exact npx6_2_4_7_9
  · subst h; exact npx6_2_5_6_7_8_10
  · subst h; exact npx6_2_5_6_9
  · subst h; exact npx6_2_5_7_8
  · subst h; exact npx6_3_4_5_7_9_10
  · subst h; exact npx6_3_4_5_10
  · subst h; exact npx6_3_4_6_7_8_10
  · subst h; exact npx6_3_4_6_9
  · subst h; exact npx6_3_4_7_8
  · subst h; exact npx6_3_5_6_7_8_9
  · subst h; exact npx6_3_5_6_8
  · subst h; exact npx6_3_9_10
  · subst h; exact npx6_4_5_6_7
  · subst h; exact npx6_4_7_8_9_10
  · subst h; exact npx6_4_8_10
  · subst h; exact npx6_5_6_8_9_10
  · subst h; exact npx6_5_7_10
  · subst h; exact npx6_5_8_9
  · subst h; exact npx6_6
  · subst h; exact npx6_6_7_9

/-- Shard 6: powerfulness forces membership in the twenty-three. -/
theorem shard_6 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 6)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_6_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_6 S hex)

/-! ## Shard 7: `S.sum % 16 = 7` -/

/-- The excluded members of shard 7. -/
def excluded10_7 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 7, 8, 9, 10},
   {1, 2, 3, 4, 5, 6, 8, 10},
   {1, 2, 3, 4, 5, 7, 8, 9},
   {1, 2, 3, 4, 5, 8},
   {1, 2, 3, 4, 6, 7},
   {1, 2, 3, 6, 8, 9, 10},
   {1, 2, 3, 7, 10},
   {1, 2, 3, 8, 9},
   {1, 2, 4, 5, 8, 9, 10},
   {1, 2, 4, 6, 7, 9, 10},
   {1, 2, 4, 6, 10},
   {1, 2, 4, 7, 9},
   {1, 2, 5, 6, 7, 8, 10},
   {1, 2, 5, 6, 9},
   {1, 2, 5, 7, 8},
   {1, 3, 4, 5, 7, 9, 10},
   {1, 3, 4, 5, 10},
   {1, 3, 4, 6, 7, 8, 10},
   {1, 3, 4, 6, 9},
   {1, 3, 4, 7, 8},
   {1, 3, 5, 6, 7, 8, 9},
   {1, 3, 5, 6, 8},
   {1, 3, 9, 10},
   {1, 4, 5, 6, 7},
   {1, 4, 7, 8, 9, 10},
   {1, 4, 8, 10},
   {1, 5, 6, 8, 9, 10},
   {1, 5, 7, 10},
   {1, 5, 8, 9},
   {1, 6},
   {1, 6, 7, 9},
   {2, 3, 4, 5, 6, 9, 10},
   {2, 3, 4, 5, 7, 8, 10},
   {2, 3, 4, 5, 9},
   {2, 3, 4, 6, 7, 8, 9},
   {2, 3, 4, 6, 8},
   {2, 3, 5, 6, 7},
   {2, 3, 7, 8, 9, 10},
   {2, 3, 8, 10},
   {2, 4, 6, 8, 9, 10},
   {2, 4, 7, 10},
   {2, 4, 8, 9},
   {2, 5},
   {2, 5, 6, 7, 9, 10},
   {2, 5, 6, 10},
   {2, 5, 7, 9},
   {2, 6, 7, 8},
   {3, 4},
   {3, 4, 5, 8, 9, 10},
   {3, 4, 6, 7, 9, 10},
   {3, 4, 6, 10},
   {3, 4, 7, 9},
   {3, 5, 6, 7, 8, 10},
   {3, 5, 6, 9},
   {3, 5, 7, 8},
   {4, 5, 6, 7, 8, 9},
   {4, 5, 6, 8},
   {4, 9, 10},
   {5, 7, 8, 9, 10},
   {5, 8, 10},
   {6, 7, 10},
   {6, 8, 9},
   {7}}

theorem npx7_1_2_3_4_5_6_7_8_9_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_4_5_6_7_8_9_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} = 4037913 := by decide
theorem npx7_1_2_3_4_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    rw [npx7_1_2_3_4_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_4_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx7_1_2_3_4_5_6_7_8_9_10_prime) hfac

theorem npx7_1_2_3_4_5_6_8_10_prime : (37 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_4_5_6_8_10_val : factSum {1, 2, 3, 4, 5, 6, 8, 10} = 3669993 := by decide
theorem npx7_1_2_3_4_5_6_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 8, 10}) := by
  have hd : 37 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 10} ∧ ¬ 37 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 10} := by
    rw [npx7_1_2_3_4_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_4_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx7_1_2_3_4_5_6_8_10_prime) hfac

theorem npx7_1_2_3_4_5_7_8_9_prime : (45377 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_4_5_7_8_9_val : factSum {1, 2, 3, 4, 5, 7, 8, 9} = 408393 := by decide
theorem npx7_1_2_3_4_5_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 8, 9}) := by
  have hd : 45377 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9} ∧ ¬ 45377 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9} := by
    rw [npx7_1_2_3_4_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_4_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45377) (npx7_1_2_3_4_5_7_8_9_prime) hfac

theorem npx7_1_2_3_4_5_8_prime : (1499 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_4_5_8_val : factSum {1, 2, 3, 4, 5, 8} = 40473 := by decide
theorem npx7_1_2_3_4_5_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 8}) := by
  have hd : 1499 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8} ∧ ¬ 1499 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8} := by
    rw [npx7_1_2_3_4_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_4_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1499) (npx7_1_2_3_4_5_8_prime) hfac

theorem npx7_1_2_3_4_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_4_6_7_val : factSum {1, 2, 3, 4, 6, 7} = 5793 := by decide
theorem npx7_1_2_3_4_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7} := by
    rw [npx7_1_2_3_4_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_4_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_1_2_3_4_6_7_prime) hfac

theorem npx7_1_2_3_6_8_9_10_prime : (71 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_6_8_9_10_val : factSum {1, 2, 3, 6, 8, 9, 10} = 4032729 := by decide
theorem npx7_1_2_3_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 8, 9, 10}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 2, 3, 6, 8, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 2, 3, 6, 8, 9, 10} := by
    rw [npx7_1_2_3_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx7_1_2_3_6_8_9_10_prime) hfac

theorem npx7_1_2_3_7_10_prime : (134587 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_7_10_val : factSum {1, 2, 3, 7, 10} = 3633849 := by decide
theorem npx7_1_2_3_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 7, 10}) := by
  have hd : 134587 ^ 1 ∣ factSum {1, 2, 3, 7, 10} ∧ ¬ 134587 ^ 2 ∣ factSum {1, 2, 3, 7, 10} := by
    rw [npx7_1_2_3_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 134587) (npx7_1_2_3_7_10_prime) hfac

theorem npx7_1_2_3_8_9_prime : (71 : ℕ).Prime := by norm_num
theorem npx7_1_2_3_8_9_val : factSum {1, 2, 3, 8, 9} = 403209 := by decide
theorem npx7_1_2_3_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 8, 9}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 2, 3, 8, 9} ∧ ¬ 71 ^ 2 ∣ factSum {1, 2, 3, 8, 9} := by
    rw [npx7_1_2_3_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_3_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx7_1_2_3_8_9_prime) hfac

theorem npx7_1_2_4_5_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_1_2_4_5_8_9_10_val : factSum {1, 2, 4, 5, 8, 9, 10} = 4032147 := by decide
theorem npx7_1_2_4_5_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 8, 9, 10} := by
    rw [npx7_1_2_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_1_2_4_5_8_9_10_prime) hfac

theorem npx7_1_2_4_6_7_9_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx7_1_2_4_6_7_9_10_val : factSum {1, 2, 4, 6, 7, 9, 10} = 3997467 := by decide
theorem npx7_1_2_4_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 9, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 9, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 9, 10} := by
    rw [npx7_1_2_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx7_1_2_4_6_7_9_10_prime) hfac

theorem npx7_1_2_4_6_10_prime : (107 : ℕ).Prime := by norm_num
theorem npx7_1_2_4_6_10_val : factSum {1, 2, 4, 6, 10} = 3629547 := by decide
theorem npx7_1_2_4_6_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 10}) := by
  have hd : 107 ^ 1 ∣ factSum {1, 2, 4, 6, 10} ∧ ¬ 107 ^ 2 ∣ factSum {1, 2, 4, 6, 10} := by
    rw [npx7_1_2_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 107) (npx7_1_2_4_6_10_prime) hfac

theorem npx7_1_2_4_7_9_prime : (40883 : ℕ).Prime := by norm_num
theorem npx7_1_2_4_7_9_val : factSum {1, 2, 4, 7, 9} = 367947 := by decide
theorem npx7_1_2_4_7_9 : ¬ IsPowerful (factSum {1, 2, 4, 7, 9}) := by
  have hd : 40883 ^ 1 ∣ factSum {1, 2, 4, 7, 9} ∧ ¬ 40883 ^ 2 ∣ factSum {1, 2, 4, 7, 9} := by
    rw [npx7_1_2_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40883) (npx7_1_2_4_7_9_prime) hfac

theorem npx7_1_2_5_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_1_2_5_6_7_8_10_val : factSum {1, 2, 5, 6, 7, 8, 10} = 3675003 := by decide
theorem npx7_1_2_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 8, 10} := by
    rw [npx7_1_2_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_1_2_5_6_7_8_10_prime) hfac

theorem npx7_1_2_5_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_1_2_5_6_9_val : factSum {1, 2, 5, 6, 9} = 363723 := by decide
theorem npx7_1_2_5_6_9 : ¬ IsPowerful (factSum {1, 2, 5, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 9} := by
    rw [npx7_1_2_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_1_2_5_6_9_prime) hfac

theorem npx7_1_2_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_1_2_5_7_8_val : factSum {1, 2, 5, 7, 8} = 45483 := by decide
theorem npx7_1_2_5_7_8 : ¬ IsPowerful (factSum {1, 2, 5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 8} := by
    rw [npx7_1_2_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_2_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_1_2_5_7_8_prime) hfac

theorem npx7_1_3_4_5_7_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx7_1_3_4_5_7_9_10_val : factSum {1, 3, 4, 5, 7, 9, 10} = 3996871 := by decide
theorem npx7_1_3_4_5_7_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 9, 10} := by
    rw [npx7_1_3_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx7_1_3_4_5_7_9_10_prime) hfac

theorem npx7_1_3_4_5_10_prime : (41 : ℕ).Prime := by norm_num
theorem npx7_1_3_4_5_10_val : factSum {1, 3, 4, 5, 10} = 3628951 := by decide
theorem npx7_1_3_4_5_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 10}) := by
  have hd : 41 ^ 1 ∣ factSum {1, 3, 4, 5, 10} ∧ ¬ 41 ^ 2 ∣ factSum {1, 3, 4, 5, 10} := by
    rw [npx7_1_3_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx7_1_3_4_5_10_prime) hfac

theorem npx7_1_3_4_6_7_8_10_prime : (3674911 : ℕ).Prime := by norm_num
theorem npx7_1_3_4_6_7_8_10_val : factSum {1, 3, 4, 6, 7, 8, 10} = 3674911 := by decide
theorem npx7_1_3_4_6_7_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 8, 10}) := by
  have hd : 3674911 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8, 10} ∧ ¬ 3674911 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8, 10} := by
    rw [npx7_1_3_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3674911) (npx7_1_3_4_6_7_8_10_prime) hfac

theorem npx7_1_3_4_6_9_prime : (29 : ℕ).Prime := by norm_num
theorem npx7_1_3_4_6_9_val : factSum {1, 3, 4, 6, 9} = 363631 := by decide
theorem npx7_1_3_4_6_9 : ¬ IsPowerful (factSum {1, 3, 4, 6, 9}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 3, 4, 6, 9} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 4, 6, 9} := by
    rw [npx7_1_3_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx7_1_3_4_6_9_prime) hfac

theorem npx7_1_3_4_7_8_prime : (19 : ℕ).Prime := by norm_num
theorem npx7_1_3_4_7_8_val : factSum {1, 3, 4, 7, 8} = 45391 := by decide
theorem npx7_1_3_4_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 7, 8}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 3, 4, 7, 8} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 4, 7, 8} := by
    rw [npx7_1_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx7_1_3_4_7_8_prime) hfac

theorem npx7_1_3_5_6_7_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx7_1_3_5_6_7_8_9_val : factSum {1, 3, 5, 6, 7, 8, 9} = 409087 := by decide
theorem npx7_1_3_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8, 9} := by
    rw [npx7_1_3_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx7_1_3_5_6_7_8_9_prime) hfac

theorem npx7_1_3_5_6_8_prime : (7 : ℕ).Prime := by norm_num
theorem npx7_1_3_5_6_8_val : factSum {1, 3, 5, 6, 8} = 41167 := by decide
theorem npx7_1_3_5_6_8 : ¬ IsPowerful (factSum {1, 3, 5, 6, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8} := by
    rw [npx7_1_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx7_1_3_5_6_8_prime) hfac

theorem npx7_1_3_9_10_prime : (81463 : ℕ).Prime := by norm_num
theorem npx7_1_3_9_10_val : factSum {1, 3, 9, 10} = 3991687 := by decide
theorem npx7_1_3_9_10 : ¬ IsPowerful (factSum {1, 3, 9, 10}) := by
  have hd : 81463 ^ 1 ∣ factSum {1, 3, 9, 10} ∧ ¬ 81463 ^ 2 ∣ factSum {1, 3, 9, 10} := by
    rw [npx7_1_3_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_3_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 81463) (npx7_1_3_9_10_prime) hfac

theorem npx7_1_4_5_6_7_prime : (5 : ℕ).Prime := by norm_num
theorem npx7_1_4_5_6_7_val : factSum {1, 4, 5, 6, 7} = 5905 := by decide
theorem npx7_1_4_5_6_7 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7} := by
    rw [npx7_1_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx7_1_4_5_6_7_prime) hfac

theorem npx7_1_4_7_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx7_1_4_7_8_9_10_val : factSum {1, 4, 7, 8, 9, 10} = 4037065 := by decide
theorem npx7_1_4_7_8_9_10 : ¬ IsPowerful (factSum {1, 4, 7, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 8, 9, 10} := by
    rw [npx7_1_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx7_1_4_7_8_9_10_prime) hfac

theorem npx7_1_4_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx7_1_4_8_10_val : factSum {1, 4, 8, 10} = 3669145 := by decide
theorem npx7_1_4_8_10 : ¬ IsPowerful (factSum {1, 4, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 8, 10} := by
    rw [npx7_1_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx7_1_4_8_10_prime) hfac

theorem npx7_1_5_6_8_9_10_prime : (43 : ℕ).Prime := by norm_num
theorem npx7_1_5_6_8_9_10_val : factSum {1, 5, 6, 8, 9, 10} = 4032841 := by decide
theorem npx7_1_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 5, 6, 8, 9, 10}) := by
  have hd : 43 ^ 1 ∣ factSum {1, 5, 6, 8, 9, 10} ∧ ¬ 43 ^ 2 ∣ factSum {1, 5, 6, 8, 9, 10} := by
    rw [npx7_1_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 43) (npx7_1_5_6_8_9_10_prime) hfac

theorem npx7_1_5_7_10_prime : (149 : ℕ).Prime := by norm_num
theorem npx7_1_5_7_10_val : factSum {1, 5, 7, 10} = 3633961 := by decide
theorem npx7_1_5_7_10 : ¬ IsPowerful (factSum {1, 5, 7, 10}) := by
  have hd : 149 ^ 1 ∣ factSum {1, 5, 7, 10} ∧ ¬ 149 ^ 2 ∣ factSum {1, 5, 7, 10} := by
    rw [npx7_1_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 149) (npx7_1_5_7_10_prime) hfac

theorem npx7_1_5_8_9_prime : (151 : ℕ).Prime := by norm_num
theorem npx7_1_5_8_9_val : factSum {1, 5, 8, 9} = 403321 := by decide
theorem npx7_1_5_8_9 : ¬ IsPowerful (factSum {1, 5, 8, 9}) := by
  have hd : 151 ^ 1 ∣ factSum {1, 5, 8, 9} ∧ ¬ 151 ^ 2 ∣ factSum {1, 5, 8, 9} := by
    rw [npx7_1_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 151) (npx7_1_5_8_9_prime) hfac

theorem npx7_1_6_prime : (7 : ℕ).Prime := by norm_num
theorem npx7_1_6_val : factSum {1, 6} = 721 := by decide
theorem npx7_1_6 : ¬ IsPowerful (factSum {1, 6}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6} := by
    rw [npx7_1_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx7_1_6_prime) hfac

theorem npx7_1_6_7_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx7_1_6_7_9_val : factSum {1, 6, 7, 9} = 368641 := by decide
theorem npx7_1_6_7_9 : ¬ IsPowerful (factSum {1, 6, 7, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 9} := by
    rw [npx7_1_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_1_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx7_1_6_7_9_prime) hfac

theorem npx7_2_3_4_5_6_9_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx7_2_3_4_5_6_9_10_val : factSum {2, 3, 4, 5, 6, 9, 10} = 3992552 := by decide
theorem npx7_2_3_4_5_6_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 9, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 9, 10} := by
    rw [npx7_2_3_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx7_2_3_4_5_6_9_10_prime) hfac

theorem npx7_2_3_4_5_7_8_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx7_2_3_4_5_7_8_10_val : factSum {2, 3, 4, 5, 7, 8, 10} = 3674312 := by decide
theorem npx7_2_3_4_5_7_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 8, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8, 10} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8, 10} := by
    rw [npx7_2_3_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx7_2_3_4_5_7_8_10_prime) hfac

theorem npx7_2_3_4_5_9_prime : (23 : ℕ).Prime := by norm_num
theorem npx7_2_3_4_5_9_val : factSum {2, 3, 4, 5, 9} = 363032 := by decide
theorem npx7_2_3_4_5_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 9}) := by
  have hd : 23 ^ 1 ∣ factSum {2, 3, 4, 5, 9} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 4, 5, 9} := by
    rw [npx7_2_3_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx7_2_3_4_5_9_prime) hfac

theorem npx7_2_3_4_6_7_8_9_prime : (12781 : ℕ).Prime := by norm_num
theorem npx7_2_3_4_6_7_8_9_val : factSum {2, 3, 4, 6, 7, 8, 9} = 408992 := by decide
theorem npx7_2_3_4_6_7_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 8, 9}) := by
  have hd : 12781 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8, 9} ∧ ¬ 12781 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8, 9} := by
    rw [npx7_2_3_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 12781) (npx7_2_3_4_6_7_8_9_prime) hfac

theorem npx7_2_3_4_6_8_prime : (17 : ℕ).Prime := by norm_num
theorem npx7_2_3_4_6_8_val : factSum {2, 3, 4, 6, 8} = 41072 := by decide
theorem npx7_2_3_4_6_8 : ¬ IsPowerful (factSum {2, 3, 4, 6, 8}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 4, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 6, 8} := by
    rw [npx7_2_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx7_2_3_4_6_8_prime) hfac

theorem npx7_2_3_5_6_7_prime : (23 : ℕ).Prime := by norm_num
theorem npx7_2_3_5_6_7_val : factSum {2, 3, 5, 6, 7} = 5888 := by decide
theorem npx7_2_3_5_6_7 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7}) := by
  have hd : 23 ^ 1 ∣ factSum {2, 3, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 6, 7} := by
    rw [npx7_2_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx7_2_3_5_6_7_prime) hfac

theorem npx7_2_3_7_8_9_10_prime : (504631 : ℕ).Prime := by norm_num
theorem npx7_2_3_7_8_9_10_val : factSum {2, 3, 7, 8, 9, 10} = 4037048 := by decide
theorem npx7_2_3_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 7, 8, 9, 10}) := by
  have hd : 504631 ^ 1 ∣ factSum {2, 3, 7, 8, 9, 10} ∧ ¬ 504631 ^ 2 ∣ factSum {2, 3, 7, 8, 9, 10} := by
    rw [npx7_2_3_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 504631) (npx7_2_3_7_8_9_10_prime) hfac

theorem npx7_2_3_8_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx7_2_3_8_10_val : factSum {2, 3, 8, 10} = 3669128 := by decide
theorem npx7_2_3_8_10 : ¬ IsPowerful (factSum {2, 3, 8, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {2, 3, 8, 10} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 8, 10} := by
    rw [npx7_2_3_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_3_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx7_2_3_8_10_prime) hfac

theorem npx7_2_4_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_4_6_8_9_10_val : factSum {2, 4, 6, 8, 9, 10} = 4032746 := by decide
theorem npx7_2_4_6_8_9_10 : ¬ IsPowerful (factSum {2, 4, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 8, 9, 10} := by
    rw [npx7_2_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_4_6_8_9_10_prime) hfac

theorem npx7_2_4_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_4_7_10_val : factSum {2, 4, 7, 10} = 3633866 := by decide
theorem npx7_2_4_7_10 : ¬ IsPowerful (factSum {2, 4, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 10} := by
    rw [npx7_2_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_4_7_10_prime) hfac

theorem npx7_2_4_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_4_8_9_val : factSum {2, 4, 8, 9} = 403226 := by decide
theorem npx7_2_4_8_9 : ¬ IsPowerful (factSum {2, 4, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 8, 9} := by
    rw [npx7_2_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_4_8_9_prime) hfac

theorem npx7_2_5_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_5_val : factSum {2, 5} = 122 := by decide
theorem npx7_2_5 : ¬ IsPowerful (factSum {2, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5} := by
    rw [npx7_2_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_5_prime) hfac

theorem npx7_2_5_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_5_6_7_9_10_val : factSum {2, 5, 6, 7, 9, 10} = 3997562 := by decide
theorem npx7_2_5_6_7_9_10 : ¬ IsPowerful (factSum {2, 5, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 9, 10} := by
    rw [npx7_2_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_5_6_7_9_10_prime) hfac

theorem npx7_2_5_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_5_6_10_val : factSum {2, 5, 6, 10} = 3629642 := by decide
theorem npx7_2_5_6_10 : ¬ IsPowerful (factSum {2, 5, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 10} := by
    rw [npx7_2_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_5_6_10_prime) hfac

theorem npx7_2_5_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_5_7_9_val : factSum {2, 5, 7, 9} = 368042 := by decide
theorem npx7_2_5_7_9 : ¬ IsPowerful (factSum {2, 5, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 9} := by
    rw [npx7_2_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_5_7_9_prime) hfac

theorem npx7_2_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_2_6_7_8_val : factSum {2, 6, 7, 8} = 46082 := by decide
theorem npx7_2_6_7_8 : ¬ IsPowerful (factSum {2, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 8} := by
    rw [npx7_2_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_2_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_2_6_7_8_prime) hfac

theorem npx7_3_4_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_4_val : factSum {3, 4} = 30 := by decide
theorem npx7_3_4 : ¬ IsPowerful (factSum {3, 4}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4} := by
    rw [npx7_3_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_4_prime) hfac

theorem npx7_3_4_5_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_4_5_8_9_10_val : factSum {3, 4, 5, 8, 9, 10} = 4032150 := by decide
theorem npx7_3_4_5_8_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 8, 9, 10} := by
    rw [npx7_3_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_4_5_8_9_10_prime) hfac

theorem npx7_3_4_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_4_6_7_9_10_val : factSum {3, 4, 6, 7, 9, 10} = 3997470 := by decide
theorem npx7_3_4_6_7_9_10 : ¬ IsPowerful (factSum {3, 4, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 9, 10} := by
    rw [npx7_3_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_4_6_7_9_10_prime) hfac

theorem npx7_3_4_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_4_6_10_val : factSum {3, 4, 6, 10} = 3629550 := by decide
theorem npx7_3_4_6_10 : ¬ IsPowerful (factSum {3, 4, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 10} := by
    rw [npx7_3_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_4_6_10_prime) hfac

theorem npx7_3_4_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_4_7_9_val : factSum {3, 4, 7, 9} = 367950 := by decide
theorem npx7_3_4_7_9 : ¬ IsPowerful (factSum {3, 4, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 9} := by
    rw [npx7_3_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_4_7_9_prime) hfac

theorem npx7_3_5_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_5_6_7_8_10_val : factSum {3, 5, 6, 7, 8, 10} = 3675006 := by decide
theorem npx7_3_5_6_7_8_10 : ¬ IsPowerful (factSum {3, 5, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 8, 10} := by
    rw [npx7_3_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_5_6_7_8_10_prime) hfac

theorem npx7_3_5_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_5_6_9_val : factSum {3, 5, 6, 9} = 363726 := by decide
theorem npx7_3_5_6_9 : ¬ IsPowerful (factSum {3, 5, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 9} := by
    rw [npx7_3_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_5_6_9_prime) hfac

theorem npx7_3_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx7_3_5_7_8_val : factSum {3, 5, 7, 8} = 45486 := by decide
theorem npx7_3_5_7_8 : ¬ IsPowerful (factSum {3, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 8} := by
    rw [npx7_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx7_3_5_7_8_prime) hfac

theorem npx7_4_5_6_7_8_9_prime : (947 : ℕ).Prime := by norm_num
theorem npx7_4_5_6_7_8_9_val : factSum {4, 5, 6, 7, 8, 9} = 409104 := by decide
theorem npx7_4_5_6_7_8_9 : ¬ IsPowerful (factSum {4, 5, 6, 7, 8, 9}) := by
  have hd : 947 ^ 1 ∣ factSum {4, 5, 6, 7, 8, 9} ∧ ¬ 947 ^ 2 ∣ factSum {4, 5, 6, 7, 8, 9} := by
    rw [npx7_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 947) (npx7_4_5_6_7_8_9_prime) hfac

theorem npx7_4_5_6_8_prime : (11 : ℕ).Prime := by norm_num
theorem npx7_4_5_6_8_val : factSum {4, 5, 6, 8} = 41184 := by decide
theorem npx7_4_5_6_8 : ¬ IsPowerful (factSum {4, 5, 6, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {4, 5, 6, 8} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 6, 8} := by
    rw [npx7_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx7_4_5_6_8_prime) hfac

theorem npx7_4_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_4_9_10_val : factSum {4, 9, 10} = 3991704 := by decide
theorem npx7_4_9_10 : ¬ IsPowerful (factSum {4, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 9, 10} := by
    rw [npx7_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_4_9_10_prime) hfac

theorem npx7_5_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_5_7_8_9_10_val : factSum {5, 7, 8, 9, 10} = 4037160 := by decide
theorem npx7_5_7_8_9_10 : ¬ IsPowerful (factSum {5, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 8, 9, 10} := by
    rw [npx7_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_5_7_8_9_10_prime) hfac

theorem npx7_5_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx7_5_8_10_val : factSum {5, 8, 10} = 3669240 := by decide
theorem npx7_5_8_10 : ¬ IsPowerful (factSum {5, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 8, 10} := by
    rw [npx7_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx7_5_8_10_prime) hfac

theorem npx7_6_7_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx7_6_7_10_val : factSum {6, 7, 10} = 3634560 := by decide
theorem npx7_6_7_10 : ¬ IsPowerful (factSum {6, 7, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 10} := by
    rw [npx7_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx7_6_7_10_prime) hfac

theorem npx7_6_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx7_6_8_9_val : factSum {6, 8, 9} = 403920 := by decide
theorem npx7_6_8_9 : ¬ IsPowerful (factSum {6, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {6, 8, 9} := by
    rw [npx7_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx7_6_8_9_prime) hfac

theorem npx7_7_prime : (5 : ℕ).Prime := by norm_num
theorem npx7_7_val : factSum {7} = 5040 := by decide
theorem npx7_7 : ¬ IsPowerful (factSum {7}) := by
  have hd : 5 ^ 1 ∣ factSum {7} ∧ ¬ 5 ^ 2 ∣ factSum {7} := by
    rw [npx7_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx7_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx7_7_prime) hfac

/-- Shard 7: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_7_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 7)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_7 := by
  decide

/-- Every member of `excluded10_7` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_7 :
    ∀ S ∈ excluded10_7, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_7, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx7_1_2_3_4_5_6_7_8_9_10
  · subst h; exact npx7_1_2_3_4_5_6_8_10
  · subst h; exact npx7_1_2_3_4_5_7_8_9
  · subst h; exact npx7_1_2_3_4_5_8
  · subst h; exact npx7_1_2_3_4_6_7
  · subst h; exact npx7_1_2_3_6_8_9_10
  · subst h; exact npx7_1_2_3_7_10
  · subst h; exact npx7_1_2_3_8_9
  · subst h; exact npx7_1_2_4_5_8_9_10
  · subst h; exact npx7_1_2_4_6_7_9_10
  · subst h; exact npx7_1_2_4_6_10
  · subst h; exact npx7_1_2_4_7_9
  · subst h; exact npx7_1_2_5_6_7_8_10
  · subst h; exact npx7_1_2_5_6_9
  · subst h; exact npx7_1_2_5_7_8
  · subst h; exact npx7_1_3_4_5_7_9_10
  · subst h; exact npx7_1_3_4_5_10
  · subst h; exact npx7_1_3_4_6_7_8_10
  · subst h; exact npx7_1_3_4_6_9
  · subst h; exact npx7_1_3_4_7_8
  · subst h; exact npx7_1_3_5_6_7_8_9
  · subst h; exact npx7_1_3_5_6_8
  · subst h; exact npx7_1_3_9_10
  · subst h; exact npx7_1_4_5_6_7
  · subst h; exact npx7_1_4_7_8_9_10
  · subst h; exact npx7_1_4_8_10
  · subst h; exact npx7_1_5_6_8_9_10
  · subst h; exact npx7_1_5_7_10
  · subst h; exact npx7_1_5_8_9
  · subst h; exact npx7_1_6
  · subst h; exact npx7_1_6_7_9
  · subst h; exact npx7_2_3_4_5_6_9_10
  · subst h; exact npx7_2_3_4_5_7_8_10
  · subst h; exact npx7_2_3_4_5_9
  · subst h; exact npx7_2_3_4_6_7_8_9
  · subst h; exact npx7_2_3_4_6_8
  · subst h; exact npx7_2_3_5_6_7
  · subst h; exact npx7_2_3_7_8_9_10
  · subst h; exact npx7_2_3_8_10
  · subst h; exact npx7_2_4_6_8_9_10
  · subst h; exact npx7_2_4_7_10
  · subst h; exact npx7_2_4_8_9
  · subst h; exact npx7_2_5
  · subst h; exact npx7_2_5_6_7_9_10
  · subst h; exact npx7_2_5_6_10
  · subst h; exact npx7_2_5_7_9
  · subst h; exact npx7_2_6_7_8
  · subst h; exact npx7_3_4
  · subst h; exact npx7_3_4_5_8_9_10
  · subst h; exact npx7_3_4_6_7_9_10
  · subst h; exact npx7_3_4_6_10
  · subst h; exact npx7_3_4_7_9
  · subst h; exact npx7_3_5_6_7_8_10
  · subst h; exact npx7_3_5_6_9
  · subst h; exact npx7_3_5_7_8
  · subst h; exact npx7_4_5_6_7_8_9
  · subst h; exact npx7_4_5_6_8
  · subst h; exact npx7_4_9_10
  · subst h; exact npx7_5_7_8_9_10
  · subst h; exact npx7_5_8_10
  · subst h; exact npx7_6_7_10
  · subst h; exact npx7_6_8_9
  · subst h; exact npx7_7

/-- Shard 7: powerfulness forces membership in the twenty-three. -/
theorem shard_7 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 7)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_7_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_7 S hex)

/-! ## Shard 8: `S.sum % 16 = 8` -/

/-- The excluded members of shard 8. -/
def excluded10_8 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 9, 10},
   {1, 2, 3, 4, 5, 7, 8, 10},
   {1, 2, 3, 4, 5, 9},
   {1, 2, 3, 4, 6, 7, 8, 9},
   {1, 2, 3, 4, 6, 8},
   {1, 2, 3, 5, 6, 7},
   {1, 2, 3, 7, 8, 9, 10},
   {1, 2, 3, 8, 10},
   {1, 2, 4, 6, 8, 9, 10},
   {1, 2, 4, 7, 10},
   {1, 2, 4, 8, 9},
   {1, 2, 5},
   {1, 2, 5, 6, 7, 9, 10},
   {1, 2, 5, 6, 10},
   {1, 2, 5, 7, 9},
   {1, 2, 6, 7, 8},
   {1, 3, 4},
   {1, 3, 4, 5, 8, 9, 10},
   {1, 3, 4, 6, 7, 9, 10},
   {1, 3, 4, 6, 10},
   {1, 3, 4, 7, 9},
   {1, 3, 5, 6, 7, 8, 10},
   {1, 3, 5, 6, 9},
   {1, 3, 5, 7, 8},
   {1, 4, 5, 6, 7, 8, 9},
   {1, 4, 5, 6, 8},
   {1, 4, 9, 10},
   {1, 5, 7, 8, 9, 10},
   {1, 5, 8, 10},
   {1, 6, 7, 10},
   {1, 6, 8, 9},
   {2, 3, 4, 5, 7, 9, 10},
   {2, 3, 4, 5, 10},
   {2, 3, 4, 6, 7, 8, 10},
   {2, 3, 4, 6, 9},
   {2, 3, 4, 7, 8},
   {2, 3, 5, 6, 7, 8, 9},
   {2, 3, 5, 6, 8},
   {2, 3, 9, 10},
   {2, 4, 5, 6, 7},
   {2, 4, 7, 8, 9, 10},
   {2, 4, 8, 10},
   {2, 5, 6, 8, 9, 10},
   {2, 5, 7, 10},
   {2, 5, 8, 9},
   {2, 6},
   {2, 6, 7, 9},
   {3, 4, 6, 8, 9, 10},
   {3, 4, 7, 10},
   {3, 4, 8, 9},
   {3, 5},
   {3, 5, 6, 7, 9, 10},
   {3, 5, 6, 10},
   {3, 5, 7, 9},
   {3, 6, 7, 8},
   {4, 5, 6, 7, 8, 10},
   {4, 5, 6, 9},
   {4, 5, 7, 8},
   {5, 9, 10},
   {6, 7, 8, 9, 10},
   {6, 8, 10},
   {7, 8, 9},
   {8}}

theorem npx8_1_2_3_4_5_6_9_10_prime : (547 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_4_5_6_9_10_val : factSum {1, 2, 3, 4, 5, 6, 9, 10} = 3992553 := by decide
theorem npx8_1_2_3_4_5_6_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 9, 10}) := by
  have hd : 547 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 9, 10} ∧ ¬ 547 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 9, 10} := by
    rw [npx8_1_2_3_4_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_4_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 547) (npx8_1_2_3_4_5_6_9_10_prime) hfac

theorem npx8_1_2_3_4_5_7_8_10_prime : (631 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_4_5_7_8_10_val : factSum {1, 2, 3, 4, 5, 7, 8, 10} = 3674313 := by decide
theorem npx8_1_2_3_4_5_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 8, 10}) := by
  have hd : 631 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 10} ∧ ¬ 631 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 10} := by
    rw [npx8_1_2_3_4_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_4_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 631) (npx8_1_2_3_4_5_7_8_10_prime) hfac

theorem npx8_1_2_3_4_5_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_4_5_9_val : factSum {1, 2, 3, 4, 5, 9} = 363033 := by decide
theorem npx8_1_2_3_4_5_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 9} := by
    rw [npx8_1_2_3_4_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_4_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx8_1_2_3_4_5_9_prime) hfac

theorem npx8_1_2_3_4_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_4_6_7_8_9_val : factSum {1, 2, 3, 4, 6, 7, 8, 9} = 408993 := by decide
theorem npx8_1_2_3_4_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 8, 9} := by
    rw [npx8_1_2_3_4_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_4_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_3_4_6_7_8_9_prime) hfac

theorem npx8_1_2_3_4_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_4_6_8_val : factSum {1, 2, 3, 4, 6, 8} = 41073 := by decide
theorem npx8_1_2_3_4_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 8} := by
    rw [npx8_1_2_3_4_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_4_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_3_4_6_8_prime) hfac

theorem npx8_1_2_3_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_5_6_7_val : factSum {1, 2, 3, 5, 6, 7} = 5889 := by decide
theorem npx8_1_2_3_5_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7} := by
    rw [npx8_1_2_3_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_3_5_6_7_prime) hfac

theorem npx8_1_2_3_7_8_9_10_prime : (448561 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_7_8_9_10_val : factSum {1, 2, 3, 7, 8, 9, 10} = 4037049 := by decide
theorem npx8_1_2_3_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 7, 8, 9, 10}) := by
  have hd : 448561 ^ 1 ∣ factSum {1, 2, 3, 7, 8, 9, 10} ∧ ¬ 448561 ^ 2 ∣ factSum {1, 2, 3, 7, 8, 9, 10} := by
    rw [npx8_1_2_3_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 448561) (npx8_1_2_3_7_8_9_10_prime) hfac

theorem npx8_1_2_3_8_10_prime : (31 : ℕ).Prime := by norm_num
theorem npx8_1_2_3_8_10_val : factSum {1, 2, 3, 8, 10} = 3669129 := by decide
theorem npx8_1_2_3_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 8, 10}) := by
  have hd : 31 ^ 1 ∣ factSum {1, 2, 3, 8, 10} ∧ ¬ 31 ^ 2 ∣ factSum {1, 2, 3, 8, 10} := by
    rw [npx8_1_2_3_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_3_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx8_1_2_3_8_10_prime) hfac

theorem npx8_1_2_4_6_8_9_10_prime : (49787 : ℕ).Prime := by norm_num
theorem npx8_1_2_4_6_8_9_10_val : factSum {1, 2, 4, 6, 8, 9, 10} = 4032747 := by decide
theorem npx8_1_2_4_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 8, 9, 10}) := by
  have hd : 49787 ^ 1 ∣ factSum {1, 2, 4, 6, 8, 9, 10} ∧ ¬ 49787 ^ 2 ∣ factSum {1, 2, 4, 6, 8, 9, 10} := by
    rw [npx8_1_2_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 49787) (npx8_1_2_4_6_8_9_10_prime) hfac

theorem npx8_1_2_4_7_10_prime : (73 : ℕ).Prime := by norm_num
theorem npx8_1_2_4_7_10_val : factSum {1, 2, 4, 7, 10} = 3633867 := by decide
theorem npx8_1_2_4_7_10 : ¬ IsPowerful (factSum {1, 2, 4, 7, 10}) := by
  have hd : 73 ^ 1 ∣ factSum {1, 2, 4, 7, 10} ∧ ¬ 73 ^ 2 ∣ factSum {1, 2, 4, 7, 10} := by
    rw [npx8_1_2_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 73) (npx8_1_2_4_7_10_prime) hfac

theorem npx8_1_2_4_8_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx8_1_2_4_8_9_val : factSum {1, 2, 4, 8, 9} = 403227 := by decide
theorem npx8_1_2_4_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 8, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 4, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 8, 9} := by
    rw [npx8_1_2_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx8_1_2_4_8_9_prime) hfac

theorem npx8_1_2_5_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_5_val : factSum {1, 2, 5} = 123 := by decide
theorem npx8_1_2_5 : ¬ IsPowerful (factSum {1, 2, 5}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5} := by
    rw [npx8_1_2_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_5_prime) hfac

theorem npx8_1_2_5_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_5_6_7_9_10_val : factSum {1, 2, 5, 6, 7, 9, 10} = 3997563 := by decide
theorem npx8_1_2_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 9, 10} := by
    rw [npx8_1_2_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_5_6_7_9_10_prime) hfac

theorem npx8_1_2_5_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_5_6_10_val : factSum {1, 2, 5, 6, 10} = 3629643 := by decide
theorem npx8_1_2_5_6_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 10} := by
    rw [npx8_1_2_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_5_6_10_prime) hfac

theorem npx8_1_2_5_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_5_7_9_val : factSum {1, 2, 5, 7, 9} = 368043 := by decide
theorem npx8_1_2_5_7_9 : ¬ IsPowerful (factSum {1, 2, 5, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 9} := by
    rw [npx8_1_2_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_5_7_9_prime) hfac

theorem npx8_1_2_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_1_2_6_7_8_val : factSum {1, 2, 6, 7, 8} = 46083 := by decide
theorem npx8_1_2_6_7_8 : ¬ IsPowerful (factSum {1, 2, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 8} := by
    rw [npx8_1_2_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_2_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_1_2_6_7_8_prime) hfac

theorem npx8_1_3_4_prime : (31 : ℕ).Prime := by norm_num
theorem npx8_1_3_4_val : factSum {1, 3, 4} = 31 := by decide
theorem npx8_1_3_4 : ¬ IsPowerful (factSum {1, 3, 4}) := by
  have hd : 31 ^ 1 ∣ factSum {1, 3, 4} ∧ ¬ 31 ^ 2 ∣ factSum {1, 3, 4} := by
    rw [npx8_1_3_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx8_1_3_4_prime) hfac

theorem npx8_1_3_4_5_8_9_10_prime : (4032151 : ℕ).Prime := by norm_num
theorem npx8_1_3_4_5_8_9_10_val : factSum {1, 3, 4, 5, 8, 9, 10} = 4032151 := by decide
theorem npx8_1_3_4_5_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 8, 9, 10}) := by
  have hd : 4032151 ^ 1 ∣ factSum {1, 3, 4, 5, 8, 9, 10} ∧ ¬ 4032151 ^ 2 ∣ factSum {1, 3, 4, 5, 8, 9, 10} := by
    rw [npx8_1_3_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4032151) (npx8_1_3_4_5_8_9_10_prime) hfac

theorem npx8_1_3_4_6_7_9_10_prime : (3997471 : ℕ).Prime := by norm_num
theorem npx8_1_3_4_6_7_9_10_val : factSum {1, 3, 4, 6, 7, 9, 10} = 3997471 := by decide
theorem npx8_1_3_4_6_7_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 9, 10}) := by
  have hd : 3997471 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 9, 10} ∧ ¬ 3997471 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 9, 10} := by
    rw [npx8_1_3_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3997471) (npx8_1_3_4_6_7_9_10_prime) hfac

theorem npx8_1_3_4_6_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx8_1_3_4_6_10_val : factSum {1, 3, 4, 6, 10} = 3629551 := by decide
theorem npx8_1_3_4_6_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 3, 4, 6, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 4, 6, 10} := by
    rw [npx8_1_3_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx8_1_3_4_6_10_prime) hfac

theorem npx8_1_3_4_7_9_prime : (199 : ℕ).Prime := by norm_num
theorem npx8_1_3_4_7_9_val : factSum {1, 3, 4, 7, 9} = 367951 := by decide
theorem npx8_1_3_4_7_9 : ¬ IsPowerful (factSum {1, 3, 4, 7, 9}) := by
  have hd : 199 ^ 1 ∣ factSum {1, 3, 4, 7, 9} ∧ ¬ 199 ^ 2 ∣ factSum {1, 3, 4, 7, 9} := by
    rw [npx8_1_3_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 199) (npx8_1_3_4_7_9_prime) hfac

theorem npx8_1_3_5_6_7_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx8_1_3_5_6_7_8_10_val : factSum {1, 3, 5, 6, 7, 8, 10} = 3675007 := by decide
theorem npx8_1_3_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8, 10} := by
    rw [npx8_1_3_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx8_1_3_5_6_7_8_10_prime) hfac

theorem npx8_1_3_5_6_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx8_1_3_5_6_9_val : factSum {1, 3, 5, 6, 9} = 363727 := by decide
theorem npx8_1_3_5_6_9 : ¬ IsPowerful (factSum {1, 3, 5, 6, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 5, 6, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 5, 6, 9} := by
    rw [npx8_1_3_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx8_1_3_5_6_9_prime) hfac

theorem npx8_1_3_5_7_8_prime : (13 : ℕ).Prime := by norm_num
theorem npx8_1_3_5_7_8_val : factSum {1, 3, 5, 7, 8} = 45487 := by decide
theorem npx8_1_3_5_7_8 : ¬ IsPowerful (factSum {1, 3, 5, 7, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 5, 7, 8} := by
    rw [npx8_1_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx8_1_3_5_7_8_prime) hfac

theorem npx8_1_4_5_6_7_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_1_4_5_6_7_8_9_val : factSum {1, 4, 5, 6, 7, 8, 9} = 409105 := by decide
theorem npx8_1_4_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 8, 9} := by
    rw [npx8_1_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_1_4_5_6_7_8_9_prime) hfac

theorem npx8_1_4_5_6_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_1_4_5_6_8_val : factSum {1, 4, 5, 6, 8} = 41185 := by decide
theorem npx8_1_4_5_6_8 : ¬ IsPowerful (factSum {1, 4, 5, 6, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 8} := by
    rw [npx8_1_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_1_4_5_6_8_prime) hfac

theorem npx8_1_4_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_1_4_9_10_val : factSum {1, 4, 9, 10} = 3991705 := by decide
theorem npx8_1_4_9_10 : ¬ IsPowerful (factSum {1, 4, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 9, 10} := by
    rw [npx8_1_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_1_4_9_10_prime) hfac

theorem npx8_1_5_7_8_9_10_prime : (4201 : ℕ).Prime := by norm_num
theorem npx8_1_5_7_8_9_10_val : factSum {1, 5, 7, 8, 9, 10} = 4037161 := by decide
theorem npx8_1_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 5, 7, 8, 9, 10}) := by
  have hd : 4201 ^ 1 ∣ factSum {1, 5, 7, 8, 9, 10} ∧ ¬ 4201 ^ 2 ∣ factSum {1, 5, 7, 8, 9, 10} := by
    rw [npx8_1_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4201) (npx8_1_5_7_8_9_10_prime) hfac

theorem npx8_1_5_8_10_prime : (3669241 : ℕ).Prime := by norm_num
theorem npx8_1_5_8_10_val : factSum {1, 5, 8, 10} = 3669241 := by decide
theorem npx8_1_5_8_10 : ¬ IsPowerful (factSum {1, 5, 8, 10}) := by
  have hd : 3669241 ^ 1 ∣ factSum {1, 5, 8, 10} ∧ ¬ 3669241 ^ 2 ∣ factSum {1, 5, 8, 10} := by
    rw [npx8_1_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3669241) (npx8_1_5_8_10_prime) hfac

theorem npx8_1_6_7_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx8_1_6_7_10_val : factSum {1, 6, 7, 10} = 3634561 := by decide
theorem npx8_1_6_7_10 : ¬ IsPowerful (factSum {1, 6, 7, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 10} := by
    rw [npx8_1_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx8_1_6_7_10_prime) hfac

theorem npx8_1_6_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx8_1_6_8_9_val : factSum {1, 6, 8, 9} = 403921 := by decide
theorem npx8_1_6_8_9 : ¬ IsPowerful (factSum {1, 6, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8, 9} := by
    rw [npx8_1_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_1_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx8_1_6_8_9_prime) hfac

theorem npx8_2_3_4_5_7_9_10_prime : (4129 : ℕ).Prime := by norm_num
theorem npx8_2_3_4_5_7_9_10_val : factSum {2, 3, 4, 5, 7, 9, 10} = 3996872 := by decide
theorem npx8_2_3_4_5_7_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 9, 10}) := by
  have hd : 4129 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 9, 10} ∧ ¬ 4129 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 9, 10} := by
    rw [npx8_2_3_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4129) (npx8_2_3_4_5_7_9_10_prime) hfac

theorem npx8_2_3_4_5_10_prime : (71 : ℕ).Prime := by norm_num
theorem npx8_2_3_4_5_10_val : factSum {2, 3, 4, 5, 10} = 3628952 := by decide
theorem npx8_2_3_4_5_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 10}) := by
  have hd : 71 ^ 1 ∣ factSum {2, 3, 4, 5, 10} ∧ ¬ 71 ^ 2 ∣ factSum {2, 3, 4, 5, 10} := by
    rw [npx8_2_3_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx8_2_3_4_5_10_prime) hfac

theorem npx8_2_3_4_6_7_8_10_prime : (41 : ℕ).Prime := by norm_num
theorem npx8_2_3_4_6_7_8_10_val : factSum {2, 3, 4, 6, 7, 8, 10} = 3674912 := by decide
theorem npx8_2_3_4_6_7_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 8, 10}) := by
  have hd : 41 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8, 10} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8, 10} := by
    rw [npx8_2_3_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx8_2_3_4_6_7_8_10_prime) hfac

theorem npx8_2_3_4_6_9_prime : (22727 : ℕ).Prime := by norm_num
theorem npx8_2_3_4_6_9_val : factSum {2, 3, 4, 6, 9} = 363632 := by decide
theorem npx8_2_3_4_6_9 : ¬ IsPowerful (factSum {2, 3, 4, 6, 9}) := by
  have hd : 22727 ^ 1 ∣ factSum {2, 3, 4, 6, 9} ∧ ¬ 22727 ^ 2 ∣ factSum {2, 3, 4, 6, 9} := by
    rw [npx8_2_3_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 22727) (npx8_2_3_4_6_9_prime) hfac

theorem npx8_2_3_4_7_8_prime : (2837 : ℕ).Prime := by norm_num
theorem npx8_2_3_4_7_8_val : factSum {2, 3, 4, 7, 8} = 45392 := by decide
theorem npx8_2_3_4_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 7, 8}) := by
  have hd : 2837 ^ 1 ∣ factSum {2, 3, 4, 7, 8} ∧ ¬ 2837 ^ 2 ∣ factSum {2, 3, 4, 7, 8} := by
    rw [npx8_2_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2837) (npx8_2_3_4_7_8_prime) hfac

theorem npx8_2_3_5_6_7_8_9_prime : (17 : ℕ).Prime := by norm_num
theorem npx8_2_3_5_6_7_8_9_val : factSum {2, 3, 5, 6, 7, 8, 9} = 409088 := by decide
theorem npx8_2_3_5_6_7_8_9 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7, 8, 9}) := by
  have hd : 17 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 8, 9} := by
    rw [npx8_2_3_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx8_2_3_5_6_7_8_9_prime) hfac

theorem npx8_2_3_5_6_8_prime : (31 : ℕ).Prime := by norm_num
theorem npx8_2_3_5_6_8_val : factSum {2, 3, 5, 6, 8} = 41168 := by decide
theorem npx8_2_3_5_6_8 : ¬ IsPowerful (factSum {2, 3, 5, 6, 8}) := by
  have hd : 31 ^ 1 ∣ factSum {2, 3, 5, 6, 8} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 6, 8} := by
    rw [npx8_2_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx8_2_3_5_6_8_prime) hfac

theorem npx8_2_3_9_10_prime : (498961 : ℕ).Prime := by norm_num
theorem npx8_2_3_9_10_val : factSum {2, 3, 9, 10} = 3991688 := by decide
theorem npx8_2_3_9_10 : ¬ IsPowerful (factSum {2, 3, 9, 10}) := by
  have hd : 498961 ^ 1 ∣ factSum {2, 3, 9, 10} ∧ ¬ 498961 ^ 2 ∣ factSum {2, 3, 9, 10} := by
    rw [npx8_2_3_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_3_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 498961) (npx8_2_3_9_10_prime) hfac

theorem npx8_2_4_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_4_5_6_7_val : factSum {2, 4, 5, 6, 7} = 5906 := by decide
theorem npx8_2_4_5_6_7 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7} := by
    rw [npx8_2_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_4_5_6_7_prime) hfac

theorem npx8_2_4_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_4_7_8_9_10_val : factSum {2, 4, 7, 8, 9, 10} = 4037066 := by decide
theorem npx8_2_4_7_8_9_10 : ¬ IsPowerful (factSum {2, 4, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 8, 9, 10} := by
    rw [npx8_2_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_4_7_8_9_10_prime) hfac

theorem npx8_2_4_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_4_8_10_val : factSum {2, 4, 8, 10} = 3669146 := by decide
theorem npx8_2_4_8_10 : ¬ IsPowerful (factSum {2, 4, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 8, 10} := by
    rw [npx8_2_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_4_8_10_prime) hfac

theorem npx8_2_5_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_5_6_8_9_10_val : factSum {2, 5, 6, 8, 9, 10} = 4032842 := by decide
theorem npx8_2_5_6_8_9_10 : ¬ IsPowerful (factSum {2, 5, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 8, 9, 10} := by
    rw [npx8_2_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_5_6_8_9_10_prime) hfac

theorem npx8_2_5_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_5_7_10_val : factSum {2, 5, 7, 10} = 3633962 := by decide
theorem npx8_2_5_7_10 : ¬ IsPowerful (factSum {2, 5, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 10} := by
    rw [npx8_2_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_5_7_10_prime) hfac

theorem npx8_2_5_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_5_8_9_val : factSum {2, 5, 8, 9} = 403322 := by decide
theorem npx8_2_5_8_9 : ¬ IsPowerful (factSum {2, 5, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 8, 9} := by
    rw [npx8_2_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_5_8_9_prime) hfac

theorem npx8_2_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_6_val : factSum {2, 6} = 722 := by decide
theorem npx8_2_6 : ¬ IsPowerful (factSum {2, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6} := by
    rw [npx8_2_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_6_prime) hfac

theorem npx8_2_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_2_6_7_9_val : factSum {2, 6, 7, 9} = 368642 := by decide
theorem npx8_2_6_7_9 : ¬ IsPowerful (factSum {2, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 9} := by
    rw [npx8_2_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_2_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_2_6_7_9_prime) hfac

theorem npx8_3_4_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_4_6_8_9_10_val : factSum {3, 4, 6, 8, 9, 10} = 4032750 := by decide
theorem npx8_3_4_6_8_9_10 : ¬ IsPowerful (factSum {3, 4, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 8, 9, 10} := by
    rw [npx8_3_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_4_6_8_9_10_prime) hfac

theorem npx8_3_4_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_4_7_10_val : factSum {3, 4, 7, 10} = 3633870 := by decide
theorem npx8_3_4_7_10 : ¬ IsPowerful (factSum {3, 4, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 10} := by
    rw [npx8_3_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_4_7_10_prime) hfac

theorem npx8_3_4_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_4_8_9_val : factSum {3, 4, 8, 9} = 403230 := by decide
theorem npx8_3_4_8_9 : ¬ IsPowerful (factSum {3, 4, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 8, 9} := by
    rw [npx8_3_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_4_8_9_prime) hfac

theorem npx8_3_5_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_5_val : factSum {3, 5} = 126 := by decide
theorem npx8_3_5 : ¬ IsPowerful (factSum {3, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5} := by
    rw [npx8_3_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_5_prime) hfac

theorem npx8_3_5_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_5_6_7_9_10_val : factSum {3, 5, 6, 7, 9, 10} = 3997566 := by decide
theorem npx8_3_5_6_7_9_10 : ¬ IsPowerful (factSum {3, 5, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 9, 10} := by
    rw [npx8_3_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_5_6_7_9_10_prime) hfac

theorem npx8_3_5_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_5_6_10_val : factSum {3, 5, 6, 10} = 3629646 := by decide
theorem npx8_3_5_6_10 : ¬ IsPowerful (factSum {3, 5, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 10} := by
    rw [npx8_3_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_5_6_10_prime) hfac

theorem npx8_3_5_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_5_7_9_val : factSum {3, 5, 7, 9} = 368046 := by decide
theorem npx8_3_5_7_9 : ¬ IsPowerful (factSum {3, 5, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 9} := by
    rw [npx8_3_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_5_7_9_prime) hfac

theorem npx8_3_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx8_3_6_7_8_val : factSum {3, 6, 7, 8} = 46086 := by decide
theorem npx8_3_6_7_8 : ¬ IsPowerful (factSum {3, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 8} := by
    rw [npx8_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx8_3_6_7_8_prime) hfac

theorem npx8_4_5_6_7_8_10_prime : (47 : ℕ).Prime := by norm_num
theorem npx8_4_5_6_7_8_10_val : factSum {4, 5, 6, 7, 8, 10} = 3675024 := by decide
theorem npx8_4_5_6_7_8_10 : ¬ IsPowerful (factSum {4, 5, 6, 7, 8, 10}) := by
  have hd : 47 ^ 1 ∣ factSum {4, 5, 6, 7, 8, 10} ∧ ¬ 47 ^ 2 ∣ factSum {4, 5, 6, 7, 8, 10} := by
    rw [npx8_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx8_4_5_6_7_8_10_prime) hfac

theorem npx8_4_5_6_9_prime : (421 : ℕ).Prime := by norm_num
theorem npx8_4_5_6_9_val : factSum {4, 5, 6, 9} = 363744 := by decide
theorem npx8_4_5_6_9 : ¬ IsPowerful (factSum {4, 5, 6, 9}) := by
  have hd : 421 ^ 1 ∣ factSum {4, 5, 6, 9} ∧ ¬ 421 ^ 2 ∣ factSum {4, 5, 6, 9} := by
    rw [npx8_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 421) (npx8_4_5_6_9_prime) hfac

theorem npx8_4_5_7_8_prime : (79 : ℕ).Prime := by norm_num
theorem npx8_4_5_7_8_val : factSum {4, 5, 7, 8} = 45504 := by decide
theorem npx8_4_5_7_8 : ¬ IsPowerful (factSum {4, 5, 7, 8}) := by
  have hd : 79 ^ 1 ∣ factSum {4, 5, 7, 8} ∧ ¬ 79 ^ 2 ∣ factSum {4, 5, 7, 8} := by
    rw [npx8_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx8_4_5_7_8_prime) hfac

theorem npx8_5_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx8_5_9_10_val : factSum {5, 9, 10} = 3991800 := by decide
theorem npx8_5_9_10 : ¬ IsPowerful (factSum {5, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 9, 10} := by
    rw [npx8_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx8_5_9_10_prime) hfac

theorem npx8_6_7_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_6_7_8_9_10_val : factSum {6, 7, 8, 9, 10} = 4037760 := by decide
theorem npx8_6_7_8_9_10 : ¬ IsPowerful (factSum {6, 7, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 8, 9, 10} := by
    rw [npx8_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_6_7_8_9_10_prime) hfac

theorem npx8_6_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_6_8_10_val : factSum {6, 8, 10} = 3669840 := by decide
theorem npx8_6_8_10 : ¬ IsPowerful (factSum {6, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 8, 10} := by
    rw [npx8_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_6_8_10_prime) hfac

theorem npx8_7_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_7_8_9_val : factSum {7, 8, 9} = 408240 := by decide
theorem npx8_7_8_9 : ¬ IsPowerful (factSum {7, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {7, 8, 9} := by
    rw [npx8_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_7_8_9_prime) hfac

theorem npx8_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx8_8_val : factSum {8} = 40320 := by decide
theorem npx8_8 : ¬ IsPowerful (factSum {8}) := by
  have hd : 5 ^ 1 ∣ factSum {8} ∧ ¬ 5 ^ 2 ∣ factSum {8} := by
    rw [npx8_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx8_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx8_8_prime) hfac

/-- Shard 8: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_8_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 8)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_8 := by
  decide

/-- Every member of `excluded10_8` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_8 :
    ∀ S ∈ excluded10_8, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_8, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx8_1_2_3_4_5_6_9_10
  · subst h; exact npx8_1_2_3_4_5_7_8_10
  · subst h; exact npx8_1_2_3_4_5_9
  · subst h; exact npx8_1_2_3_4_6_7_8_9
  · subst h; exact npx8_1_2_3_4_6_8
  · subst h; exact npx8_1_2_3_5_6_7
  · subst h; exact npx8_1_2_3_7_8_9_10
  · subst h; exact npx8_1_2_3_8_10
  · subst h; exact npx8_1_2_4_6_8_9_10
  · subst h; exact npx8_1_2_4_7_10
  · subst h; exact npx8_1_2_4_8_9
  · subst h; exact npx8_1_2_5
  · subst h; exact npx8_1_2_5_6_7_9_10
  · subst h; exact npx8_1_2_5_6_10
  · subst h; exact npx8_1_2_5_7_9
  · subst h; exact npx8_1_2_6_7_8
  · subst h; exact npx8_1_3_4
  · subst h; exact npx8_1_3_4_5_8_9_10
  · subst h; exact npx8_1_3_4_6_7_9_10
  · subst h; exact npx8_1_3_4_6_10
  · subst h; exact npx8_1_3_4_7_9
  · subst h; exact npx8_1_3_5_6_7_8_10
  · subst h; exact npx8_1_3_5_6_9
  · subst h; exact npx8_1_3_5_7_8
  · subst h; exact npx8_1_4_5_6_7_8_9
  · subst h; exact npx8_1_4_5_6_8
  · subst h; exact npx8_1_4_9_10
  · subst h; exact npx8_1_5_7_8_9_10
  · subst h; exact npx8_1_5_8_10
  · subst h; exact npx8_1_6_7_10
  · subst h; exact npx8_1_6_8_9
  · subst h; exact npx8_2_3_4_5_7_9_10
  · subst h; exact npx8_2_3_4_5_10
  · subst h; exact npx8_2_3_4_6_7_8_10
  · subst h; exact npx8_2_3_4_6_9
  · subst h; exact npx8_2_3_4_7_8
  · subst h; exact npx8_2_3_5_6_7_8_9
  · subst h; exact npx8_2_3_5_6_8
  · subst h; exact npx8_2_3_9_10
  · subst h; exact npx8_2_4_5_6_7
  · subst h; exact npx8_2_4_7_8_9_10
  · subst h; exact npx8_2_4_8_10
  · subst h; exact npx8_2_5_6_8_9_10
  · subst h; exact npx8_2_5_7_10
  · subst h; exact npx8_2_5_8_9
  · subst h; exact npx8_2_6
  · subst h; exact npx8_2_6_7_9
  · subst h; exact npx8_3_4_6_8_9_10
  · subst h; exact npx8_3_4_7_10
  · subst h; exact npx8_3_4_8_9
  · subst h; exact npx8_3_5
  · subst h; exact npx8_3_5_6_7_9_10
  · subst h; exact npx8_3_5_6_10
  · subst h; exact npx8_3_5_7_9
  · subst h; exact npx8_3_6_7_8
  · subst h; exact npx8_4_5_6_7_8_10
  · subst h; exact npx8_4_5_6_9
  · subst h; exact npx8_4_5_7_8
  · subst h; exact npx8_5_9_10
  · subst h; exact npx8_6_7_8_9_10
  · subst h; exact npx8_6_8_10
  · subst h; exact npx8_7_8_9
  · subst h; exact npx8_8

/-- Shard 8: powerfulness forces membership in the twenty-three. -/
theorem shard_8 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 8)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_8_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_8 S hex)

/-! ## Shard 9: `S.sum % 16 = 9` -/

/-- The excluded members of shard 9. -/
def excluded10_9 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 7, 9, 10},
   {1, 2, 3, 4, 5, 10},
   {1, 2, 3, 4, 6, 7, 8, 10},
   {1, 2, 3, 4, 6, 9},
   {1, 2, 3, 4, 7, 8},
   {1, 2, 3, 5, 6, 7, 8, 9},
   {1, 2, 3, 5, 6, 8},
   {1, 2, 3, 9, 10},
   {1, 2, 4, 5, 6, 7},
   {1, 2, 4, 7, 8, 9, 10},
   {1, 2, 4, 8, 10},
   {1, 2, 5, 6, 8, 9, 10},
   {1, 2, 5, 7, 10},
   {1, 2, 5, 8, 9},
   {1, 2, 6},
   {1, 2, 6, 7, 9},
   {1, 3, 4, 6, 8, 9, 10},
   {1, 3, 4, 7, 10},
   {1, 3, 4, 8, 9},
   {1, 3, 5},
   {1, 3, 5, 6, 7, 9, 10},
   {1, 3, 5, 6, 10},
   {1, 3, 5, 7, 9},
   {1, 3, 6, 7, 8},
   {1, 4, 5, 6, 7, 8, 10},
   {1, 4, 5, 6, 9},
   {1, 4, 5, 7, 8},
   {1, 5, 9, 10},
   {1, 6, 7, 8, 9, 10},
   {1, 6, 8, 10},
   {1, 7, 8, 9},
   {1, 8},
   {2, 3, 4, 5, 8, 9, 10},
   {2, 3, 4, 6, 7, 9, 10},
   {2, 3, 4, 6, 10},
   {2, 3, 4, 7, 9},
   {2, 3, 5, 6, 7, 8, 10},
   {2, 3, 5, 6, 9},
   {2, 3, 5, 7, 8},
   {2, 4, 5, 6, 7, 8, 9},
   {2, 4, 5, 6, 8},
   {2, 4, 9, 10},
   {2, 5, 7, 8, 9, 10},
   {2, 5, 8, 10},
   {2, 6, 7, 10},
   {2, 6, 8, 9},
   {2, 7},
   {3, 4, 5, 6, 7},
   {3, 4, 7, 8, 9, 10},
   {3, 4, 8, 10},
   {3, 5, 6, 8, 9, 10},
   {3, 5, 7, 10},
   {3, 5, 8, 9},
   {3, 6},
   {3, 6, 7, 9},
   {4, 5, 6, 7, 9, 10},
   {4, 5, 6, 10},
   {4, 5, 7, 9},
   {4, 6, 7, 8},
   {6, 9, 10},
   {7, 8, 10},
   {9}}

theorem npx9_1_2_3_4_5_7_9_10_prime : (101 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_4_5_7_9_10_val : factSum {1, 2, 3, 4, 5, 7, 9, 10} = 3996873 := by decide
theorem npx9_1_2_3_4_5_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 9, 10}) := by
  have hd : 101 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 9, 10} ∧ ¬ 101 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 9, 10} := by
    rw [npx9_1_2_3_4_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_4_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 101) (npx9_1_2_3_4_5_7_9_10_prime) hfac

theorem npx9_1_2_3_4_5_10_prime : (31 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_4_5_10_val : factSum {1, 2, 3, 4, 5, 10} = 3628953 := by decide
theorem npx9_1_2_3_4_5_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 10}) := by
  have hd : 31 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 10} ∧ ¬ 31 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 10} := by
    rw [npx9_1_2_3_4_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_4_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx9_1_2_3_4_5_10_prime) hfac

theorem npx9_1_2_3_4_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_4_6_7_8_10_val : factSum {1, 2, 3, 4, 6, 7, 8, 10} = 3674913 := by decide
theorem npx9_1_2_3_4_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 8, 10} := by
    rw [npx9_1_2_3_4_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_4_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_3_4_6_7_8_10_prime) hfac

theorem npx9_1_2_3_4_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_4_6_9_val : factSum {1, 2, 3, 4, 6, 9} = 363633 := by decide
theorem npx9_1_2_3_4_6_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 9} := by
    rw [npx9_1_2_3_4_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_4_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_3_4_6_9_prime) hfac

theorem npx9_1_2_3_4_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_4_7_8_val : factSum {1, 2, 3, 4, 7, 8} = 45393 := by decide
theorem npx9_1_2_3_4_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 8} := by
    rw [npx9_1_2_3_4_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_4_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_3_4_7_8_prime) hfac

theorem npx9_1_2_3_5_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_5_6_7_8_9_val : factSum {1, 2, 3, 5, 6, 7, 8, 9} = 409089 := by decide
theorem npx9_1_2_3_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 8, 9} := by
    rw [npx9_1_2_3_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_3_5_6_7_8_9_prime) hfac

theorem npx9_1_2_3_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_5_6_8_val : factSum {1, 2, 3, 5, 6, 8} = 41169 := by decide
theorem npx9_1_2_3_5_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 8} := by
    rw [npx9_1_2_3_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_3_5_6_8_prime) hfac

theorem npx9_1_2_3_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx9_1_2_3_9_10_val : factSum {1, 2, 3, 9, 10} = 3991689 := by decide
theorem npx9_1_2_3_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 3, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 9, 10} := by
    rw [npx9_1_2_3_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_3_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx9_1_2_3_9_10_prime) hfac

theorem npx9_1_2_4_5_6_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_4_5_6_7_val : factSum {1, 2, 4, 5, 6, 7} = 5907 := by decide
theorem npx9_1_2_4_5_6_7 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7} := by
    rw [npx9_1_2_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_4_5_6_7_prime) hfac

theorem npx9_1_2_4_7_8_9_10_prime : (149521 : ℕ).Prime := by norm_num
theorem npx9_1_2_4_7_8_9_10_val : factSum {1, 2, 4, 7, 8, 9, 10} = 4037067 := by decide
theorem npx9_1_2_4_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 7, 8, 9, 10}) := by
  have hd : 149521 ^ 1 ∣ factSum {1, 2, 4, 7, 8, 9, 10} ∧ ¬ 149521 ^ 2 ∣ factSum {1, 2, 4, 7, 8, 9, 10} := by
    rw [npx9_1_2_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 149521) (npx9_1_2_4_7_8_9_10_prime) hfac

theorem npx9_1_2_4_8_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx9_1_2_4_8_10_val : factSum {1, 2, 4, 8, 10} = 3669147 := by decide
theorem npx9_1_2_4_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 8, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 2, 4, 8, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 2, 4, 8, 10} := by
    rw [npx9_1_2_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx9_1_2_4_8_10_prime) hfac

theorem npx9_1_2_5_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_5_6_8_9_10_val : factSum {1, 2, 5, 6, 8, 9, 10} = 4032843 := by decide
theorem npx9_1_2_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 8, 9, 10} := by
    rw [npx9_1_2_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_5_6_8_9_10_prime) hfac

theorem npx9_1_2_5_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_5_7_10_val : factSum {1, 2, 5, 7, 10} = 3633963 := by decide
theorem npx9_1_2_5_7_10 : ¬ IsPowerful (factSum {1, 2, 5, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 10} := by
    rw [npx9_1_2_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_5_7_10_prime) hfac

theorem npx9_1_2_5_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_5_8_9_val : factSum {1, 2, 5, 8, 9} = 403323 := by decide
theorem npx9_1_2_5_8_9 : ¬ IsPowerful (factSum {1, 2, 5, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 8, 9} := by
    rw [npx9_1_2_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_5_8_9_prime) hfac

theorem npx9_1_2_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_6_val : factSum {1, 2, 6} = 723 := by decide
theorem npx9_1_2_6 : ¬ IsPowerful (factSum {1, 2, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6} := by
    rw [npx9_1_2_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_6_prime) hfac

theorem npx9_1_2_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_1_2_6_7_9_val : factSum {1, 2, 6, 7, 9} = 368643 := by decide
theorem npx9_1_2_6_7_9 : ¬ IsPowerful (factSum {1, 2, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 9} := by
    rw [npx9_1_2_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_2_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_1_2_6_7_9_prime) hfac

theorem npx9_1_3_4_6_8_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx9_1_3_4_6_8_9_10_val : factSum {1, 3, 4, 6, 8, 9, 10} = 4032751 := by decide
theorem npx9_1_3_4_6_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 8, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 4, 6, 8, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 6, 8, 9, 10} := by
    rw [npx9_1_3_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx9_1_3_4_6_8_9_10_prime) hfac

theorem npx9_1_3_4_7_10_prime : (41 : ℕ).Prime := by norm_num
theorem npx9_1_3_4_7_10_val : factSum {1, 3, 4, 7, 10} = 3633871 := by decide
theorem npx9_1_3_4_7_10 : ¬ IsPowerful (factSum {1, 3, 4, 7, 10}) := by
  have hd : 41 ^ 1 ∣ factSum {1, 3, 4, 7, 10} ∧ ¬ 41 ^ 2 ∣ factSum {1, 3, 4, 7, 10} := by
    rw [npx9_1_3_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx9_1_3_4_7_10_prime) hfac

theorem npx9_1_3_4_8_9_prime : (269 : ℕ).Prime := by norm_num
theorem npx9_1_3_4_8_9_val : factSum {1, 3, 4, 8, 9} = 403231 := by decide
theorem npx9_1_3_4_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 8, 9}) := by
  have hd : 269 ^ 1 ∣ factSum {1, 3, 4, 8, 9} ∧ ¬ 269 ^ 2 ∣ factSum {1, 3, 4, 8, 9} := by
    rw [npx9_1_3_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 269) (npx9_1_3_4_8_9_prime) hfac

theorem npx9_1_3_5_prime : (127 : ℕ).Prime := by norm_num
theorem npx9_1_3_5_val : factSum {1, 3, 5} = 127 := by decide
theorem npx9_1_3_5 : ¬ IsPowerful (factSum {1, 3, 5}) := by
  have hd : 127 ^ 1 ∣ factSum {1, 3, 5} ∧ ¬ 127 ^ 2 ∣ factSum {1, 3, 5} := by
    rw [npx9_1_3_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 127) (npx9_1_3_5_prime) hfac

theorem npx9_1_3_5_6_7_9_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx9_1_3_5_6_7_9_10_val : factSum {1, 3, 5, 6, 7, 9, 10} = 3997567 := by decide
theorem npx9_1_3_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 9, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 9, 10} := by
    rw [npx9_1_3_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx9_1_3_5_6_7_9_10_prime) hfac

theorem npx9_1_3_5_6_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx9_1_3_5_6_10_val : factSum {1, 3, 5, 6, 10} = 3629647 := by decide
theorem npx9_1_3_5_6_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 10} := by
    rw [npx9_1_3_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx9_1_3_5_6_10_prime) hfac

theorem npx9_1_3_5_7_9_prime : (368047 : ℕ).Prime := by norm_num
theorem npx9_1_3_5_7_9_val : factSum {1, 3, 5, 7, 9} = 368047 := by decide
theorem npx9_1_3_5_7_9 : ¬ IsPowerful (factSum {1, 3, 5, 7, 9}) := by
  have hd : 368047 ^ 1 ∣ factSum {1, 3, 5, 7, 9} ∧ ¬ 368047 ^ 2 ∣ factSum {1, 3, 5, 7, 9} := by
    rw [npx9_1_3_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 368047) (npx9_1_3_5_7_9_prime) hfac

theorem npx9_1_3_6_7_8_prime : (17 : ℕ).Prime := by norm_num
theorem npx9_1_3_6_7_8_val : factSum {1, 3, 6, 7, 8} = 46087 := by decide
theorem npx9_1_3_6_7_8 : ¬ IsPowerful (factSum {1, 3, 6, 7, 8}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 6, 7, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 6, 7, 8} := by
    rw [npx9_1_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx9_1_3_6_7_8_prime) hfac

theorem npx9_1_4_5_6_7_8_10_prime : (29 : ℕ).Prime := by norm_num
theorem npx9_1_4_5_6_7_8_10_val : factSum {1, 4, 5, 6, 7, 8, 10} = 3675025 := by decide
theorem npx9_1_4_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7, 8, 10}) := by
  have hd : 29 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 8, 10} ∧ ¬ 29 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 8, 10} := by
    rw [npx9_1_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx9_1_4_5_6_7_8_10_prime) hfac

theorem npx9_1_4_5_6_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx9_1_4_5_6_9_val : factSum {1, 4, 5, 6, 9} = 363745 := by decide
theorem npx9_1_4_5_6_9 : ¬ IsPowerful (factSum {1, 4, 5, 6, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 9} := by
    rw [npx9_1_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx9_1_4_5_6_9_prime) hfac

theorem npx9_1_4_5_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx9_1_4_5_7_8_val : factSum {1, 4, 5, 7, 8} = 45505 := by decide
theorem npx9_1_4_5_7_8 : ¬ IsPowerful (factSum {1, 4, 5, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 8} := by
    rw [npx9_1_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx9_1_4_5_7_8_prime) hfac

theorem npx9_1_5_9_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx9_1_5_9_10_val : factSum {1, 5, 9, 10} = 3991801 := by decide
theorem npx9_1_5_9_10 : ¬ IsPowerful (factSum {1, 5, 9, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 5, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 5, 9, 10} := by
    rw [npx9_1_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx9_1_5_9_10_prime) hfac

theorem npx9_1_6_7_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx9_1_6_7_8_9_10_val : factSum {1, 6, 7, 8, 9, 10} = 4037761 := by decide
theorem npx9_1_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 6, 7, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8, 9, 10} := by
    rw [npx9_1_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx9_1_6_7_8_9_10_prime) hfac

theorem npx9_1_6_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx9_1_6_8_10_val : factSum {1, 6, 8, 10} = 3669841 := by decide
theorem npx9_1_6_8_10 : ¬ IsPowerful (factSum {1, 6, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8, 10} := by
    rw [npx9_1_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx9_1_6_8_10_prime) hfac

theorem npx9_1_7_8_9_prime : (408241 : ℕ).Prime := by norm_num
theorem npx9_1_7_8_9_val : factSum {1, 7, 8, 9} = 408241 := by decide
theorem npx9_1_7_8_9 : ¬ IsPowerful (factSum {1, 7, 8, 9}) := by
  have hd : 408241 ^ 1 ∣ factSum {1, 7, 8, 9} ∧ ¬ 408241 ^ 2 ∣ factSum {1, 7, 8, 9} := by
    rw [npx9_1_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 408241) (npx9_1_7_8_9_prime) hfac

theorem npx9_1_8_prime : (61 : ℕ).Prime := by norm_num
theorem npx9_1_8_val : factSum {1, 8} = 40321 := by decide
theorem npx9_1_8 : ¬ IsPowerful (factSum {1, 8}) := by
  have hd : 61 ^ 1 ∣ factSum {1, 8} ∧ ¬ 61 ^ 2 ∣ factSum {1, 8} := by
    rw [npx9_1_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_1_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 61) (npx9_1_8_prime) hfac

theorem npx9_2_3_4_5_8_9_10_prime : (701 : ℕ).Prime := by norm_num
theorem npx9_2_3_4_5_8_9_10_val : factSum {2, 3, 4, 5, 8, 9, 10} = 4032152 := by decide
theorem npx9_2_3_4_5_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 8, 9, 10}) := by
  have hd : 701 ^ 1 ∣ factSum {2, 3, 4, 5, 8, 9, 10} ∧ ¬ 701 ^ 2 ∣ factSum {2, 3, 4, 5, 8, 9, 10} := by
    rw [npx9_2_3_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 701) (npx9_2_3_4_5_8_9_10_prime) hfac

theorem npx9_2_3_4_6_7_9_10_prime : (53 : ℕ).Prime := by norm_num
theorem npx9_2_3_4_6_7_9_10_val : factSum {2, 3, 4, 6, 7, 9, 10} = 3997472 := by decide
theorem npx9_2_3_4_6_7_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 9, 10}) := by
  have hd : 53 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 9, 10} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 9, 10} := by
    rw [npx9_2_3_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 53) (npx9_2_3_4_6_7_9_10_prime) hfac

theorem npx9_2_3_4_6_10_prime : (37 : ℕ).Prime := by norm_num
theorem npx9_2_3_4_6_10_val : factSum {2, 3, 4, 6, 10} = 3629552 := by decide
theorem npx9_2_3_4_6_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 10}) := by
  have hd : 37 ^ 1 ∣ factSum {2, 3, 4, 6, 10} ∧ ¬ 37 ^ 2 ∣ factSum {2, 3, 4, 6, 10} := by
    rw [npx9_2_3_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx9_2_3_4_6_10_prime) hfac

theorem npx9_2_3_4_7_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx9_2_3_4_7_9_val : factSum {2, 3, 4, 7, 9} = 367952 := by decide
theorem npx9_2_3_4_7_9 : ¬ IsPowerful (factSum {2, 3, 4, 7, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 4, 7, 9} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 7, 9} := by
    rw [npx9_2_3_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx9_2_3_4_7_9_prime) hfac

theorem npx9_2_3_5_6_7_8_10_prime : (28711 : ℕ).Prime := by norm_num
theorem npx9_2_3_5_6_7_8_10_val : factSum {2, 3, 5, 6, 7, 8, 10} = 3675008 := by decide
theorem npx9_2_3_5_6_7_8_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7, 8, 10}) := by
  have hd : 28711 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 8, 10} ∧ ¬ 28711 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 8, 10} := by
    rw [npx9_2_3_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 28711) (npx9_2_3_5_6_7_8_10_prime) hfac

theorem npx9_2_3_5_6_9_prime : (127 : ℕ).Prime := by norm_num
theorem npx9_2_3_5_6_9_val : factSum {2, 3, 5, 6, 9} = 363728 := by decide
theorem npx9_2_3_5_6_9 : ¬ IsPowerful (factSum {2, 3, 5, 6, 9}) := by
  have hd : 127 ^ 1 ∣ factSum {2, 3, 5, 6, 9} ∧ ¬ 127 ^ 2 ∣ factSum {2, 3, 5, 6, 9} := by
    rw [npx9_2_3_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 127) (npx9_2_3_5_6_9_prime) hfac

theorem npx9_2_3_5_7_8_prime : (2843 : ℕ).Prime := by norm_num
theorem npx9_2_3_5_7_8_val : factSum {2, 3, 5, 7, 8} = 45488 := by decide
theorem npx9_2_3_5_7_8 : ¬ IsPowerful (factSum {2, 3, 5, 7, 8}) := by
  have hd : 2843 ^ 1 ∣ factSum {2, 3, 5, 7, 8} ∧ ¬ 2843 ^ 2 ∣ factSum {2, 3, 5, 7, 8} := by
    rw [npx9_2_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2843) (npx9_2_3_5_7_8_prime) hfac

theorem npx9_2_4_5_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_4_5_6_7_8_9_val : factSum {2, 4, 5, 6, 7, 8, 9} = 409106 := by decide
theorem npx9_2_4_5_6_7_8_9 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 8, 9} := by
    rw [npx9_2_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_4_5_6_7_8_9_prime) hfac

theorem npx9_2_4_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_4_5_6_8_val : factSum {2, 4, 5, 6, 8} = 41186 := by decide
theorem npx9_2_4_5_6_8 : ¬ IsPowerful (factSum {2, 4, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 8} := by
    rw [npx9_2_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_4_5_6_8_prime) hfac

theorem npx9_2_4_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_4_9_10_val : factSum {2, 4, 9, 10} = 3991706 := by decide
theorem npx9_2_4_9_10 : ¬ IsPowerful (factSum {2, 4, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 9, 10} := by
    rw [npx9_2_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_4_9_10_prime) hfac

theorem npx9_2_5_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_5_7_8_9_10_val : factSum {2, 5, 7, 8, 9, 10} = 4037162 := by decide
theorem npx9_2_5_7_8_9_10 : ¬ IsPowerful (factSum {2, 5, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 8, 9, 10} := by
    rw [npx9_2_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_5_7_8_9_10_prime) hfac

theorem npx9_2_5_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_5_8_10_val : factSum {2, 5, 8, 10} = 3669242 := by decide
theorem npx9_2_5_8_10 : ¬ IsPowerful (factSum {2, 5, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 8, 10} := by
    rw [npx9_2_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_5_8_10_prime) hfac

theorem npx9_2_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_6_7_10_val : factSum {2, 6, 7, 10} = 3634562 := by decide
theorem npx9_2_6_7_10 : ¬ IsPowerful (factSum {2, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 10} := by
    rw [npx9_2_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_6_7_10_prime) hfac

theorem npx9_2_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_6_8_9_val : factSum {2, 6, 8, 9} = 403922 := by decide
theorem npx9_2_6_8_9 : ¬ IsPowerful (factSum {2, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 8, 9} := by
    rw [npx9_2_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_6_8_9_prime) hfac

theorem npx9_2_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_2_7_val : factSum {2, 7} = 5042 := by decide
theorem npx9_2_7 : ¬ IsPowerful (factSum {2, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7} := by
    rw [npx9_2_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_2_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_2_7_prime) hfac

theorem npx9_3_4_5_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_4_5_6_7_val : factSum {3, 4, 5, 6, 7} = 5910 := by decide
theorem npx9_3_4_5_6_7 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7} := by
    rw [npx9_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_4_5_6_7_prime) hfac

theorem npx9_3_4_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_4_7_8_9_10_val : factSum {3, 4, 7, 8, 9, 10} = 4037070 := by decide
theorem npx9_3_4_7_8_9_10 : ¬ IsPowerful (factSum {3, 4, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 8, 9, 10} := by
    rw [npx9_3_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_4_7_8_9_10_prime) hfac

theorem npx9_3_4_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_4_8_10_val : factSum {3, 4, 8, 10} = 3669150 := by decide
theorem npx9_3_4_8_10 : ¬ IsPowerful (factSum {3, 4, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 8, 10} := by
    rw [npx9_3_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_4_8_10_prime) hfac

theorem npx9_3_5_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_5_6_8_9_10_val : factSum {3, 5, 6, 8, 9, 10} = 4032846 := by decide
theorem npx9_3_5_6_8_9_10 : ¬ IsPowerful (factSum {3, 5, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 8, 9, 10} := by
    rw [npx9_3_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_5_6_8_9_10_prime) hfac

theorem npx9_3_5_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_5_7_10_val : factSum {3, 5, 7, 10} = 3633966 := by decide
theorem npx9_3_5_7_10 : ¬ IsPowerful (factSum {3, 5, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 10} := by
    rw [npx9_3_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_5_7_10_prime) hfac

theorem npx9_3_5_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_5_8_9_val : factSum {3, 5, 8, 9} = 403326 := by decide
theorem npx9_3_5_8_9 : ¬ IsPowerful (factSum {3, 5, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 8, 9} := by
    rw [npx9_3_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_5_8_9_prime) hfac

theorem npx9_3_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_6_val : factSum {3, 6} = 726 := by decide
theorem npx9_3_6 : ¬ IsPowerful (factSum {3, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6} := by
    rw [npx9_3_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_6_prime) hfac

theorem npx9_3_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx9_3_6_7_9_val : factSum {3, 6, 7, 9} = 368646 := by decide
theorem npx9_3_6_7_9 : ¬ IsPowerful (factSum {3, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 9} := by
    rw [npx9_3_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_3_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx9_3_6_7_9_prime) hfac

theorem npx9_4_5_6_7_9_10_prime : (17 : ℕ).Prime := by norm_num
theorem npx9_4_5_6_7_9_10_val : factSum {4, 5, 6, 7, 9, 10} = 3997584 := by decide
theorem npx9_4_5_6_7_9_10 : ¬ IsPowerful (factSum {4, 5, 6, 7, 9, 10}) := by
  have hd : 17 ^ 1 ∣ factSum {4, 5, 6, 7, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {4, 5, 6, 7, 9, 10} := by
    rw [npx9_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx9_4_5_6_7_9_10_prime) hfac

theorem npx9_4_5_6_10_prime : (4201 : ℕ).Prime := by norm_num
theorem npx9_4_5_6_10_val : factSum {4, 5, 6, 10} = 3629664 := by decide
theorem npx9_4_5_6_10 : ¬ IsPowerful (factSum {4, 5, 6, 10}) := by
  have hd : 4201 ^ 1 ∣ factSum {4, 5, 6, 10} ∧ ¬ 4201 ^ 2 ∣ factSum {4, 5, 6, 10} := by
    rw [npx9_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4201) (npx9_4_5_6_10_prime) hfac

theorem npx9_4_5_7_9_prime : (71 : ℕ).Prime := by norm_num
theorem npx9_4_5_7_9_val : factSum {4, 5, 7, 9} = 368064 := by decide
theorem npx9_4_5_7_9 : ¬ IsPowerful (factSum {4, 5, 7, 9}) := by
  have hd : 71 ^ 1 ∣ factSum {4, 5, 7, 9} ∧ ¬ 71 ^ 2 ∣ factSum {4, 5, 7, 9} := by
    rw [npx9_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx9_4_5_7_9_prime) hfac

theorem npx9_4_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx9_4_6_7_8_val : factSum {4, 6, 7, 8} = 46104 := by decide
theorem npx9_4_6_7_8 : ¬ IsPowerful (factSum {4, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 8} := by
    rw [npx9_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx9_4_6_7_8_prime) hfac

theorem npx9_6_9_10_prime : (1109 : ℕ).Prime := by norm_num
theorem npx9_6_9_10_val : factSum {6, 9, 10} = 3992400 := by decide
theorem npx9_6_9_10 : ¬ IsPowerful (factSum {6, 9, 10}) := by
  have hd : 1109 ^ 1 ∣ factSum {6, 9, 10} ∧ ¬ 1109 ^ 2 ∣ factSum {6, 9, 10} := by
    rw [npx9_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1109) (npx9_6_9_10_prime) hfac

theorem npx9_7_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx9_7_8_10_val : factSum {7, 8, 10} = 3674160 := by decide
theorem npx9_7_8_10 : ¬ IsPowerful (factSum {7, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {7, 8, 10} := by
    rw [npx9_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx9_7_8_10_prime) hfac

theorem npx9_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx9_9_val : factSum {9} = 362880 := by decide
theorem npx9_9 : ¬ IsPowerful (factSum {9}) := by
  have hd : 5 ^ 1 ∣ factSum {9} ∧ ¬ 5 ^ 2 ∣ factSum {9} := by
    rw [npx9_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx9_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx9_9_prime) hfac

/-- Shard 9: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_9_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 9)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_9 := by
  decide

/-- Every member of `excluded10_9` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_9 :
    ∀ S ∈ excluded10_9, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_9, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx9_1_2_3_4_5_7_9_10
  · subst h; exact npx9_1_2_3_4_5_10
  · subst h; exact npx9_1_2_3_4_6_7_8_10
  · subst h; exact npx9_1_2_3_4_6_9
  · subst h; exact npx9_1_2_3_4_7_8
  · subst h; exact npx9_1_2_3_5_6_7_8_9
  · subst h; exact npx9_1_2_3_5_6_8
  · subst h; exact npx9_1_2_3_9_10
  · subst h; exact npx9_1_2_4_5_6_7
  · subst h; exact npx9_1_2_4_7_8_9_10
  · subst h; exact npx9_1_2_4_8_10
  · subst h; exact npx9_1_2_5_6_8_9_10
  · subst h; exact npx9_1_2_5_7_10
  · subst h; exact npx9_1_2_5_8_9
  · subst h; exact npx9_1_2_6
  · subst h; exact npx9_1_2_6_7_9
  · subst h; exact npx9_1_3_4_6_8_9_10
  · subst h; exact npx9_1_3_4_7_10
  · subst h; exact npx9_1_3_4_8_9
  · subst h; exact npx9_1_3_5
  · subst h; exact npx9_1_3_5_6_7_9_10
  · subst h; exact npx9_1_3_5_6_10
  · subst h; exact npx9_1_3_5_7_9
  · subst h; exact npx9_1_3_6_7_8
  · subst h; exact npx9_1_4_5_6_7_8_10
  · subst h; exact npx9_1_4_5_6_9
  · subst h; exact npx9_1_4_5_7_8
  · subst h; exact npx9_1_5_9_10
  · subst h; exact npx9_1_6_7_8_9_10
  · subst h; exact npx9_1_6_8_10
  · subst h; exact npx9_1_7_8_9
  · subst h; exact npx9_1_8
  · subst h; exact npx9_2_3_4_5_8_9_10
  · subst h; exact npx9_2_3_4_6_7_9_10
  · subst h; exact npx9_2_3_4_6_10
  · subst h; exact npx9_2_3_4_7_9
  · subst h; exact npx9_2_3_5_6_7_8_10
  · subst h; exact npx9_2_3_5_6_9
  · subst h; exact npx9_2_3_5_7_8
  · subst h; exact npx9_2_4_5_6_7_8_9
  · subst h; exact npx9_2_4_5_6_8
  · subst h; exact npx9_2_4_9_10
  · subst h; exact npx9_2_5_7_8_9_10
  · subst h; exact npx9_2_5_8_10
  · subst h; exact npx9_2_6_7_10
  · subst h; exact npx9_2_6_8_9
  · subst h; exact npx9_2_7
  · subst h; exact npx9_3_4_5_6_7
  · subst h; exact npx9_3_4_7_8_9_10
  · subst h; exact npx9_3_4_8_10
  · subst h; exact npx9_3_5_6_8_9_10
  · subst h; exact npx9_3_5_7_10
  · subst h; exact npx9_3_5_8_9
  · subst h; exact npx9_3_6
  · subst h; exact npx9_3_6_7_9
  · subst h; exact npx9_4_5_6_7_9_10
  · subst h; exact npx9_4_5_6_10
  · subst h; exact npx9_4_5_7_9
  · subst h; exact npx9_4_6_7_8
  · subst h; exact npx9_6_9_10
  · subst h; exact npx9_7_8_10
  · subst h; exact npx9_9

/-- Shard 9: powerfulness forces membership in the twenty-three. -/
theorem shard_9 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 9)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_9_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_9 S hex)

/-! ## Shard 10: `S.sum % 16 = 10` -/

/-- The excluded members of shard 10. -/
def excluded10_10 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4},
   {1, 2, 3, 4, 5, 8, 9, 10},
   {1, 2, 3, 4, 6, 7, 9, 10},
   {1, 2, 3, 4, 6, 10},
   {1, 2, 3, 4, 7, 9},
   {1, 2, 3, 5, 6, 7, 8, 10},
   {1, 2, 3, 5, 6, 9},
   {1, 2, 3, 5, 7, 8},
   {1, 2, 4, 5, 6, 7, 8, 9},
   {1, 2, 4, 5, 6, 8},
   {1, 2, 4, 9, 10},
   {1, 2, 5, 7, 8, 9, 10},
   {1, 2, 5, 8, 10},
   {1, 2, 6, 7, 10},
   {1, 2, 6, 8, 9},
   {1, 2, 7},
   {1, 3, 4, 5, 6, 7},
   {1, 3, 4, 7, 8, 9, 10},
   {1, 3, 4, 8, 10},
   {1, 3, 5, 6, 8, 9, 10},
   {1, 3, 5, 7, 10},
   {1, 3, 5, 8, 9},
   {1, 3, 6},
   {1, 3, 6, 7, 9},
   {1, 4, 5},
   {1, 4, 5, 6, 7, 9, 10},
   {1, 4, 5, 6, 10},
   {1, 4, 5, 7, 9},
   {1, 4, 6, 7, 8},
   {1, 6, 9, 10},
   {1, 7, 8, 10},
   {1, 9},
   {2, 3, 4, 6, 8, 9, 10},
   {2, 3, 4, 7, 10},
   {2, 3, 4, 8, 9},
   {2, 3, 5, 6, 7, 9, 10},
   {2, 3, 5, 6, 10},
   {2, 3, 5, 7, 9},
   {2, 3, 6, 7, 8},
   {2, 4, 5, 6, 7, 8, 10},
   {2, 4, 5, 6, 9},
   {2, 4, 5, 7, 8},
   {2, 5, 9, 10},
   {2, 6, 7, 8, 9, 10},
   {2, 6, 8, 10},
   {2, 7, 8, 9},
   {2, 8},
   {3, 4, 5, 6, 7, 8, 9},
   {3, 4, 5, 6, 8},
   {3, 4, 9, 10},
   {3, 5, 7, 8, 9, 10},
   {3, 5, 8, 10},
   {3, 6, 7, 10},
   {3, 6, 8, 9},
   {3, 7},
   {4, 5, 6, 8, 9, 10},
   {4, 5, 7, 10},
   {4, 5, 8, 9},
   {4, 6},
   {4, 6, 7, 9},
   {5, 6, 7, 8},
   {7, 9, 10},
   {10}}

theorem npx10_1_2_3_4_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_4_val : factSum {1, 2, 3, 4} = 33 := by decide
theorem npx10_1_2_3_4 : ¬ IsPowerful (factSum {1, 2, 3, 4}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4} := by
    rw [npx10_1_2_3_4_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_4_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_4_prime) hfac

theorem npx10_1_2_3_4_5_8_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_4_5_8_9_10_val : factSum {1, 2, 3, 4, 5, 8, 9, 10} = 4032153 := by decide
theorem npx10_1_2_3_4_5_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 8, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8, 9, 10} := by
    rw [npx10_1_2_3_4_5_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_4_5_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx10_1_2_3_4_5_8_9_10_prime) hfac

theorem npx10_1_2_3_4_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_4_6_7_9_10_val : factSum {1, 2, 3, 4, 6, 7, 9, 10} = 3997473 := by decide
theorem npx10_1_2_3_4_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 9, 10} := by
    rw [npx10_1_2_3_4_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_4_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_4_6_7_9_10_prime) hfac

theorem npx10_1_2_3_4_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_4_6_10_val : factSum {1, 2, 3, 4, 6, 10} = 3629553 := by decide
theorem npx10_1_2_3_4_6_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 10} := by
    rw [npx10_1_2_3_4_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_4_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_4_6_10_prime) hfac

theorem npx10_1_2_3_4_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_4_7_9_val : factSum {1, 2, 3, 4, 7, 9} = 367953 := by decide
theorem npx10_1_2_3_4_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 9} := by
    rw [npx10_1_2_3_4_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_4_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_4_7_9_prime) hfac

theorem npx10_1_2_3_5_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_5_6_7_8_10_val : factSum {1, 2, 3, 5, 6, 7, 8, 10} = 3675009 := by decide
theorem npx10_1_2_3_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 8, 10} := by
    rw [npx10_1_2_3_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_5_6_7_8_10_prime) hfac

theorem npx10_1_2_3_5_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_5_6_9_val : factSum {1, 2, 3, 5, 6, 9} = 363729 := by decide
theorem npx10_1_2_3_5_6_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 9} := by
    rw [npx10_1_2_3_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_5_6_9_prime) hfac

theorem npx10_1_2_3_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_3_5_7_8_val : factSum {1, 2, 3, 5, 7, 8} = 45489 := by decide
theorem npx10_1_2_3_5_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 8} := by
    rw [npx10_1_2_3_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_3_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_3_5_7_8_prime) hfac

theorem npx10_1_2_4_5_6_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_4_5_6_7_8_9_val : factSum {1, 2, 4, 5, 6, 7, 8, 9} = 409107 := by decide
theorem npx10_1_2_4_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 8, 9} := by
    rw [npx10_1_2_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_4_5_6_7_8_9_prime) hfac

theorem npx10_1_2_4_5_6_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_4_5_6_8_val : factSum {1, 2, 4, 5, 6, 8} = 41187 := by decide
theorem npx10_1_2_4_5_6_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 8} := by
    rw [npx10_1_2_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_4_5_6_8_prime) hfac

theorem npx10_1_2_4_9_10_prime : (163 : ℕ).Prime := by norm_num
theorem npx10_1_2_4_9_10_val : factSum {1, 2, 4, 9, 10} = 3991707 := by decide
theorem npx10_1_2_4_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 9, 10}) := by
  have hd : 163 ^ 1 ∣ factSum {1, 2, 4, 9, 10} ∧ ¬ 163 ^ 2 ∣ factSum {1, 2, 4, 9, 10} := by
    rw [npx10_1_2_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 163) (npx10_1_2_4_9_10_prime) hfac

theorem npx10_1_2_5_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_5_7_8_9_10_val : factSum {1, 2, 5, 7, 8, 9, 10} = 4037163 := by decide
theorem npx10_1_2_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 8, 9, 10} := by
    rw [npx10_1_2_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_5_7_8_9_10_prime) hfac

theorem npx10_1_2_5_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_5_8_10_val : factSum {1, 2, 5, 8, 10} = 3669243 := by decide
theorem npx10_1_2_5_8_10 : ¬ IsPowerful (factSum {1, 2, 5, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 8, 10} := by
    rw [npx10_1_2_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_5_8_10_prime) hfac

theorem npx10_1_2_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_6_7_10_val : factSum {1, 2, 6, 7, 10} = 3634563 := by decide
theorem npx10_1_2_6_7_10 : ¬ IsPowerful (factSum {1, 2, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 10} := by
    rw [npx10_1_2_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_6_7_10_prime) hfac

theorem npx10_1_2_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_6_8_9_val : factSum {1, 2, 6, 8, 9} = 403923 := by decide
theorem npx10_1_2_6_8_9 : ¬ IsPowerful (factSum {1, 2, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 8, 9} := by
    rw [npx10_1_2_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_6_8_9_prime) hfac

theorem npx10_1_2_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_1_2_7_val : factSum {1, 2, 7} = 5043 := by decide
theorem npx10_1_2_7 : ¬ IsPowerful (factSum {1, 2, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7} := by
    rw [npx10_1_2_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_2_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_1_2_7_prime) hfac

theorem npx10_1_3_4_5_6_7_prime : (23 : ℕ).Prime := by norm_num
theorem npx10_1_3_4_5_6_7_val : factSum {1, 3, 4, 5, 6, 7} = 5911 := by decide
theorem npx10_1_3_4_5_6_7 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7} := by
    rw [npx10_1_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx10_1_3_4_5_6_7_prime) hfac

theorem npx10_1_3_4_7_8_9_10_prime : (101 : ℕ).Prime := by norm_num
theorem npx10_1_3_4_7_8_9_10_val : factSum {1, 3, 4, 7, 8, 9, 10} = 4037071 := by decide
theorem npx10_1_3_4_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 7, 8, 9, 10}) := by
  have hd : 101 ^ 1 ∣ factSum {1, 3, 4, 7, 8, 9, 10} ∧ ¬ 101 ^ 2 ∣ factSum {1, 3, 4, 7, 8, 9, 10} := by
    rw [npx10_1_3_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 101) (npx10_1_3_4_7_8_9_10_prime) hfac

theorem npx10_1_3_4_8_10_prime : (59 : ℕ).Prime := by norm_num
theorem npx10_1_3_4_8_10_val : factSum {1, 3, 4, 8, 10} = 3669151 := by decide
theorem npx10_1_3_4_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 8, 10}) := by
  have hd : 59 ^ 1 ∣ factSum {1, 3, 4, 8, 10} ∧ ¬ 59 ^ 2 ∣ factSum {1, 3, 4, 8, 10} := by
    rw [npx10_1_3_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 59) (npx10_1_3_4_8_10_prime) hfac

theorem npx10_1_3_5_6_8_9_10_prime : (487 : ℕ).Prime := by norm_num
theorem npx10_1_3_5_6_8_9_10_val : factSum {1, 3, 5, 6, 8, 9, 10} = 4032847 := by decide
theorem npx10_1_3_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 6, 8, 9, 10}) := by
  have hd : 487 ^ 1 ∣ factSum {1, 3, 5, 6, 8, 9, 10} ∧ ¬ 487 ^ 2 ∣ factSum {1, 3, 5, 6, 8, 9, 10} := by
    rw [npx10_1_3_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 487) (npx10_1_3_5_6_8_9_10_prime) hfac

theorem npx10_1_3_5_7_10_prime : (113 : ℕ).Prime := by norm_num
theorem npx10_1_3_5_7_10_val : factSum {1, 3, 5, 7, 10} = 3633967 := by decide
theorem npx10_1_3_5_7_10 : ¬ IsPowerful (factSum {1, 3, 5, 7, 10}) := by
  have hd : 113 ^ 1 ∣ factSum {1, 3, 5, 7, 10} ∧ ¬ 113 ^ 2 ∣ factSum {1, 3, 5, 7, 10} := by
    rw [npx10_1_3_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 113) (npx10_1_3_5_7_10_prime) hfac

theorem npx10_1_3_5_8_9_prime : (403327 : ℕ).Prime := by norm_num
theorem npx10_1_3_5_8_9_val : factSum {1, 3, 5, 8, 9} = 403327 := by decide
theorem npx10_1_3_5_8_9 : ¬ IsPowerful (factSum {1, 3, 5, 8, 9}) := by
  have hd : 403327 ^ 1 ∣ factSum {1, 3, 5, 8, 9} ∧ ¬ 403327 ^ 2 ∣ factSum {1, 3, 5, 8, 9} := by
    rw [npx10_1_3_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 403327) (npx10_1_3_5_8_9_prime) hfac

theorem npx10_1_3_6_prime : (727 : ℕ).Prime := by norm_num
theorem npx10_1_3_6_val : factSum {1, 3, 6} = 727 := by decide
theorem npx10_1_3_6 : ¬ IsPowerful (factSum {1, 3, 6}) := by
  have hd : 727 ^ 1 ∣ factSum {1, 3, 6} ∧ ¬ 727 ^ 2 ∣ factSum {1, 3, 6} := by
    rw [npx10_1_3_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 727) (npx10_1_3_6_prime) hfac

theorem npx10_1_3_6_7_9_prime : (368647 : ℕ).Prime := by norm_num
theorem npx10_1_3_6_7_9_val : factSum {1, 3, 6, 7, 9} = 368647 := by decide
theorem npx10_1_3_6_7_9 : ¬ IsPowerful (factSum {1, 3, 6, 7, 9}) := by
  have hd : 368647 ^ 1 ∣ factSum {1, 3, 6, 7, 9} ∧ ¬ 368647 ^ 2 ∣ factSum {1, 3, 6, 7, 9} := by
    rw [npx10_1_3_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_3_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 368647) (npx10_1_3_6_7_9_prime) hfac

theorem npx10_1_4_5_prime : (5 : ℕ).Prime := by norm_num
theorem npx10_1_4_5_val : factSum {1, 4, 5} = 145 := by decide
theorem npx10_1_4_5 : ¬ IsPowerful (factSum {1, 4, 5}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5} := by
    rw [npx10_1_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx10_1_4_5_prime) hfac

theorem npx10_1_4_5_6_7_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx10_1_4_5_6_7_9_10_val : factSum {1, 4, 5, 6, 7, 9, 10} = 3997585 := by decide
theorem npx10_1_4_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 7, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 9, 10} := by
    rw [npx10_1_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx10_1_4_5_6_7_9_10_prime) hfac

theorem npx10_1_4_5_6_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx10_1_4_5_6_10_val : factSum {1, 4, 5, 6, 10} = 3629665 := by decide
theorem npx10_1_4_5_6_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 10} := by
    rw [npx10_1_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx10_1_4_5_6_10_prime) hfac

theorem npx10_1_4_5_7_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx10_1_4_5_7_9_val : factSum {1, 4, 5, 7, 9} = 368065 := by decide
theorem npx10_1_4_5_7_9 : ¬ IsPowerful (factSum {1, 4, 5, 7, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 9} := by
    rw [npx10_1_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx10_1_4_5_7_9_prime) hfac

theorem npx10_1_4_6_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx10_1_4_6_7_8_val : factSum {1, 4, 6, 7, 8} = 46105 := by decide
theorem npx10_1_4_6_7_8 : ¬ IsPowerful (factSum {1, 4, 6, 7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 8} := by
    rw [npx10_1_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx10_1_4_6_7_8_prime) hfac

theorem npx10_1_6_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx10_1_6_9_10_val : factSum {1, 6, 9, 10} = 3992401 := by decide
theorem npx10_1_6_9_10 : ¬ IsPowerful (factSum {1, 6, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 9, 10} := by
    rw [npx10_1_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx10_1_6_9_10_prime) hfac

theorem npx10_1_7_8_10_prime : (83 : ℕ).Prime := by norm_num
theorem npx10_1_7_8_10_val : factSum {1, 7, 8, 10} = 3674161 := by decide
theorem npx10_1_7_8_10 : ¬ IsPowerful (factSum {1, 7, 8, 10}) := by
  have hd : 83 ^ 1 ∣ factSum {1, 7, 8, 10} ∧ ¬ 83 ^ 2 ∣ factSum {1, 7, 8, 10} := by
    rw [npx10_1_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 83) (npx10_1_7_8_10_prime) hfac

theorem npx10_1_9_prime : (19 : ℕ).Prime := by norm_num
theorem npx10_1_9_val : factSum {1, 9} = 362881 := by decide
theorem npx10_1_9 : ¬ IsPowerful (factSum {1, 9}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 9} ∧ ¬ 19 ^ 2 ∣ factSum {1, 9} := by
    rw [npx10_1_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_1_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx10_1_9_prime) hfac

theorem npx10_2_3_4_6_8_9_10_prime : (307 : ℕ).Prime := by norm_num
theorem npx10_2_3_4_6_8_9_10_val : factSum {2, 3, 4, 6, 8, 9, 10} = 4032752 := by decide
theorem npx10_2_3_4_6_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 6, 8, 9, 10}) := by
  have hd : 307 ^ 1 ∣ factSum {2, 3, 4, 6, 8, 9, 10} ∧ ¬ 307 ^ 2 ∣ factSum {2, 3, 4, 6, 8, 9, 10} := by
    rw [npx10_2_3_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 307) (npx10_2_3_4_6_8_9_10_prime) hfac

theorem npx10_2_3_4_7_10_prime : (1877 : ℕ).Prime := by norm_num
theorem npx10_2_3_4_7_10_val : factSum {2, 3, 4, 7, 10} = 3633872 := by decide
theorem npx10_2_3_4_7_10 : ¬ IsPowerful (factSum {2, 3, 4, 7, 10}) := by
  have hd : 1877 ^ 1 ∣ factSum {2, 3, 4, 7, 10} ∧ ¬ 1877 ^ 2 ∣ factSum {2, 3, 4, 7, 10} := by
    rw [npx10_2_3_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1877) (npx10_2_3_4_7_10_prime) hfac

theorem npx10_2_3_4_8_9_prime : (12601 : ℕ).Prime := by norm_num
theorem npx10_2_3_4_8_9_val : factSum {2, 3, 4, 8, 9} = 403232 := by decide
theorem npx10_2_3_4_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 8, 9}) := by
  have hd : 12601 ^ 1 ∣ factSum {2, 3, 4, 8, 9} ∧ ¬ 12601 ^ 2 ∣ factSum {2, 3, 4, 8, 9} := by
    rw [npx10_2_3_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 12601) (npx10_2_3_4_8_9_prime) hfac

theorem npx10_2_3_5_6_7_9_10_prime : (31231 : ℕ).Prime := by norm_num
theorem npx10_2_3_5_6_7_9_10_val : factSum {2, 3, 5, 6, 7, 9, 10} = 3997568 := by decide
theorem npx10_2_3_5_6_7_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 7, 9, 10}) := by
  have hd : 31231 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 9, 10} ∧ ¬ 31231 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 9, 10} := by
    rw [npx10_2_3_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31231) (npx10_2_3_5_6_7_9_10_prime) hfac

theorem npx10_2_3_5_6_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx10_2_3_5_6_10_val : factSum {2, 3, 5, 6, 10} = 3629648 := by decide
theorem npx10_2_3_5_6_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 5, 6, 10} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 5, 6, 10} := by
    rw [npx10_2_3_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx10_2_3_5_6_10_prime) hfac

theorem npx10_2_3_5_7_9_prime : (23003 : ℕ).Prime := by norm_num
theorem npx10_2_3_5_7_9_val : factSum {2, 3, 5, 7, 9} = 368048 := by decide
theorem npx10_2_3_5_7_9 : ¬ IsPowerful (factSum {2, 3, 5, 7, 9}) := by
  have hd : 23003 ^ 1 ∣ factSum {2, 3, 5, 7, 9} ∧ ¬ 23003 ^ 2 ∣ factSum {2, 3, 5, 7, 9} := by
    rw [npx10_2_3_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23003) (npx10_2_3_5_7_9_prime) hfac

theorem npx10_2_3_6_7_8_prime : (7 : ℕ).Prime := by norm_num
theorem npx10_2_3_6_7_8_val : factSum {2, 3, 6, 7, 8} = 46088 := by decide
theorem npx10_2_3_6_7_8 : ¬ IsPowerful (factSum {2, 3, 6, 7, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8} := by
    rw [npx10_2_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx10_2_3_6_7_8_prime) hfac

theorem npx10_2_4_5_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_4_5_6_7_8_10_val : factSum {2, 4, 5, 6, 7, 8, 10} = 3675026 := by decide
theorem npx10_2_4_5_6_7_8_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 8, 10} := by
    rw [npx10_2_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_4_5_6_7_8_10_prime) hfac

theorem npx10_2_4_5_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_4_5_6_9_val : factSum {2, 4, 5, 6, 9} = 363746 := by decide
theorem npx10_2_4_5_6_9 : ¬ IsPowerful (factSum {2, 4, 5, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 9} := by
    rw [npx10_2_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_4_5_6_9_prime) hfac

theorem npx10_2_4_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_4_5_7_8_val : factSum {2, 4, 5, 7, 8} = 45506 := by decide
theorem npx10_2_4_5_7_8 : ¬ IsPowerful (factSum {2, 4, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 8} := by
    rw [npx10_2_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_4_5_7_8_prime) hfac

theorem npx10_2_5_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_5_9_10_val : factSum {2, 5, 9, 10} = 3991802 := by decide
theorem npx10_2_5_9_10 : ¬ IsPowerful (factSum {2, 5, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 9, 10} := by
    rw [npx10_2_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_5_9_10_prime) hfac

theorem npx10_2_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_6_7_8_9_10_val : factSum {2, 6, 7, 8, 9, 10} = 4037762 := by decide
theorem npx10_2_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 8, 9, 10} := by
    rw [npx10_2_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_6_7_8_9_10_prime) hfac

theorem npx10_2_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_6_8_10_val : factSum {2, 6, 8, 10} = 3669842 := by decide
theorem npx10_2_6_8_10 : ¬ IsPowerful (factSum {2, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 8, 10} := by
    rw [npx10_2_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_6_8_10_prime) hfac

theorem npx10_2_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_7_8_9_val : factSum {2, 7, 8, 9} = 408242 := by decide
theorem npx10_2_7_8_9 : ¬ IsPowerful (factSum {2, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 8, 9} := by
    rw [npx10_2_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_7_8_9_prime) hfac

theorem npx10_2_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_2_8_val : factSum {2, 8} = 40322 := by decide
theorem npx10_2_8 : ¬ IsPowerful (factSum {2, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 8} := by
    rw [npx10_2_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_2_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_2_8_prime) hfac

theorem npx10_3_4_5_6_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_4_5_6_7_8_9_val : factSum {3, 4, 5, 6, 7, 8, 9} = 409110 := by decide
theorem npx10_3_4_5_6_7_8_9 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 8, 9} := by
    rw [npx10_3_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_4_5_6_7_8_9_prime) hfac

theorem npx10_3_4_5_6_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_4_5_6_8_val : factSum {3, 4, 5, 6, 8} = 41190 := by decide
theorem npx10_3_4_5_6_8 : ¬ IsPowerful (factSum {3, 4, 5, 6, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 8} := by
    rw [npx10_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_4_5_6_8_prime) hfac

theorem npx10_3_4_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_4_9_10_val : factSum {3, 4, 9, 10} = 3991710 := by decide
theorem npx10_3_4_9_10 : ¬ IsPowerful (factSum {3, 4, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 9, 10} := by
    rw [npx10_3_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_4_9_10_prime) hfac

theorem npx10_3_5_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_5_7_8_9_10_val : factSum {3, 5, 7, 8, 9, 10} = 4037166 := by decide
theorem npx10_3_5_7_8_9_10 : ¬ IsPowerful (factSum {3, 5, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 8, 9, 10} := by
    rw [npx10_3_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_5_7_8_9_10_prime) hfac

theorem npx10_3_5_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_5_8_10_val : factSum {3, 5, 8, 10} = 3669246 := by decide
theorem npx10_3_5_8_10 : ¬ IsPowerful (factSum {3, 5, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 8, 10} := by
    rw [npx10_3_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_5_8_10_prime) hfac

theorem npx10_3_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_6_7_10_val : factSum {3, 6, 7, 10} = 3634566 := by decide
theorem npx10_3_6_7_10 : ¬ IsPowerful (factSum {3, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 10} := by
    rw [npx10_3_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_6_7_10_prime) hfac

theorem npx10_3_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_6_8_9_val : factSum {3, 6, 8, 9} = 403926 := by decide
theorem npx10_3_6_8_9 : ¬ IsPowerful (factSum {3, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 8, 9} := by
    rw [npx10_3_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_6_8_9_prime) hfac

theorem npx10_3_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx10_3_7_val : factSum {3, 7} = 5046 := by decide
theorem npx10_3_7 : ¬ IsPowerful (factSum {3, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7} := by
    rw [npx10_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx10_3_7_prime) hfac

theorem npx10_4_5_6_8_9_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx10_4_5_6_8_9_10_val : factSum {4, 5, 6, 8, 9, 10} = 4032864 := by decide
theorem npx10_4_5_6_8_9_10 : ¬ IsPowerful (factSum {4, 5, 6, 8, 9, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {4, 5, 6, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 6, 8, 9, 10} := by
    rw [npx10_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx10_4_5_6_8_9_10_prime) hfac

theorem npx10_4_5_7_10_prime : (701 : ℕ).Prime := by norm_num
theorem npx10_4_5_7_10_val : factSum {4, 5, 7, 10} = 3633984 := by decide
theorem npx10_4_5_7_10 : ¬ IsPowerful (factSum {4, 5, 7, 10}) := by
  have hd : 701 ^ 1 ∣ factSum {4, 5, 7, 10} ∧ ¬ 701 ^ 2 ∣ factSum {4, 5, 7, 10} := by
    rw [npx10_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 701) (npx10_4_5_7_10_prime) hfac

theorem npx10_4_5_8_9_prime : (2801 : ℕ).Prime := by norm_num
theorem npx10_4_5_8_9_val : factSum {4, 5, 8, 9} = 403344 := by decide
theorem npx10_4_5_8_9 : ¬ IsPowerful (factSum {4, 5, 8, 9}) := by
  have hd : 2801 ^ 1 ∣ factSum {4, 5, 8, 9} ∧ ¬ 2801 ^ 2 ∣ factSum {4, 5, 8, 9} := by
    rw [npx10_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2801) (npx10_4_5_8_9_prime) hfac

theorem npx10_4_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_4_6_val : factSum {4, 6} = 744 := by decide
theorem npx10_4_6 : ¬ IsPowerful (factSum {4, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6} := by
    rw [npx10_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_4_6_prime) hfac

theorem npx10_4_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_4_6_7_9_val : factSum {4, 6, 7, 9} = 368664 := by decide
theorem npx10_4_6_7_9 : ¬ IsPowerful (factSum {4, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 9} := by
    rw [npx10_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_4_6_7_9_prime) hfac

theorem npx10_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx10_5_6_7_8_val : factSum {5, 6, 7, 8} = 46200 := by decide
theorem npx10_5_6_7_8 : ¬ IsPowerful (factSum {5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 8} := by
    rw [npx10_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx10_5_6_7_8_prime) hfac

theorem npx10_7_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx10_7_9_10_val : factSum {7, 9, 10} = 3996720 := by decide
theorem npx10_7_9_10 : ¬ IsPowerful (factSum {7, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {7, 9, 10} := by
    rw [npx10_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx10_7_9_10_prime) hfac

theorem npx10_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx10_10_val : factSum {10} = 3628800 := by decide
theorem npx10_10 : ¬ IsPowerful (factSum {10}) := by
  have hd : 7 ^ 1 ∣ factSum {10} ∧ ¬ 7 ^ 2 ∣ factSum {10} := by
    rw [npx10_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx10_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx10_10_prime) hfac

/-- Shard 10: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_10_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 10)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_10 := by
  decide

/-- Every member of `excluded10_10` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_10 :
    ∀ S ∈ excluded10_10, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_10, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx10_1_2_3_4
  · subst h; exact npx10_1_2_3_4_5_8_9_10
  · subst h; exact npx10_1_2_3_4_6_7_9_10
  · subst h; exact npx10_1_2_3_4_6_10
  · subst h; exact npx10_1_2_3_4_7_9
  · subst h; exact npx10_1_2_3_5_6_7_8_10
  · subst h; exact npx10_1_2_3_5_6_9
  · subst h; exact npx10_1_2_3_5_7_8
  · subst h; exact npx10_1_2_4_5_6_7_8_9
  · subst h; exact npx10_1_2_4_5_6_8
  · subst h; exact npx10_1_2_4_9_10
  · subst h; exact npx10_1_2_5_7_8_9_10
  · subst h; exact npx10_1_2_5_8_10
  · subst h; exact npx10_1_2_6_7_10
  · subst h; exact npx10_1_2_6_8_9
  · subst h; exact npx10_1_2_7
  · subst h; exact npx10_1_3_4_5_6_7
  · subst h; exact npx10_1_3_4_7_8_9_10
  · subst h; exact npx10_1_3_4_8_10
  · subst h; exact npx10_1_3_5_6_8_9_10
  · subst h; exact npx10_1_3_5_7_10
  · subst h; exact npx10_1_3_5_8_9
  · subst h; exact npx10_1_3_6
  · subst h; exact npx10_1_3_6_7_9
  · subst h; exact npx10_1_4_5
  · subst h; exact npx10_1_4_5_6_7_9_10
  · subst h; exact npx10_1_4_5_6_10
  · subst h; exact npx10_1_4_5_7_9
  · subst h; exact npx10_1_4_6_7_8
  · subst h; exact npx10_1_6_9_10
  · subst h; exact npx10_1_7_8_10
  · subst h; exact npx10_1_9
  · subst h; exact npx10_2_3_4_6_8_9_10
  · subst h; exact npx10_2_3_4_7_10
  · subst h; exact npx10_2_3_4_8_9
  · subst h; exact npx10_2_3_5_6_7_9_10
  · subst h; exact npx10_2_3_5_6_10
  · subst h; exact npx10_2_3_5_7_9
  · subst h; exact npx10_2_3_6_7_8
  · subst h; exact npx10_2_4_5_6_7_8_10
  · subst h; exact npx10_2_4_5_6_9
  · subst h; exact npx10_2_4_5_7_8
  · subst h; exact npx10_2_5_9_10
  · subst h; exact npx10_2_6_7_8_9_10
  · subst h; exact npx10_2_6_8_10
  · subst h; exact npx10_2_7_8_9
  · subst h; exact npx10_2_8
  · subst h; exact npx10_3_4_5_6_7_8_9
  · subst h; exact npx10_3_4_5_6_8
  · subst h; exact npx10_3_4_9_10
  · subst h; exact npx10_3_5_7_8_9_10
  · subst h; exact npx10_3_5_8_10
  · subst h; exact npx10_3_6_7_10
  · subst h; exact npx10_3_6_8_9
  · subst h; exact npx10_3_7
  · subst h; exact npx10_4_5_6_8_9_10
  · subst h; exact npx10_4_5_7_10
  · subst h; exact npx10_4_5_8_9
  · subst h; exact npx10_4_6
  · subst h; exact npx10_4_6_7_9
  · subst h; exact npx10_5_6_7_8
  · subst h; exact npx10_7_9_10
  · subst h; exact npx10_10

/-- Shard 10: powerfulness forces membership in the twenty-three. -/
theorem shard_10 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 10)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_10_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_10 S hex)

/-! ## Shard 11: `S.sum % 16 = 11` -/

/-- The excluded members of shard 11. -/
def excluded10_11 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 6, 8, 9, 10},
   {1, 2, 3, 4, 7, 10},
   {1, 2, 3, 4, 8, 9},
   {1, 2, 3, 5},
   {1, 2, 3, 5, 6, 7, 9, 10},
   {1, 2, 3, 5, 6, 10},
   {1, 2, 3, 5, 7, 9},
   {1, 2, 3, 6, 7, 8},
   {1, 2, 4, 5, 6, 7, 8, 10},
   {1, 2, 4, 5, 6, 9},
   {1, 2, 4, 5, 7, 8},
   {1, 2, 5, 9, 10},
   {1, 2, 6, 7, 8, 9, 10},
   {1, 2, 6, 8, 10},
   {1, 2, 7, 8, 9},
   {1, 2, 8},
   {1, 3, 4, 5, 6, 7, 8, 9},
   {1, 3, 4, 5, 6, 8},
   {1, 3, 4, 9, 10},
   {1, 3, 5, 7, 8, 9, 10},
   {1, 3, 5, 8, 10},
   {1, 3, 6, 7, 10},
   {1, 3, 6, 8, 9},
   {1, 3, 7},
   {1, 4, 5, 6, 8, 9, 10},
   {1, 4, 5, 7, 10},
   {1, 4, 5, 8, 9},
   {1, 4, 6},
   {1, 4, 6, 7, 9},
   {1, 5, 6, 7, 8},
   {1, 7, 9, 10},
   {1, 10},
   {2, 3, 4, 5, 6, 7},
   {2, 3, 4, 7, 8, 9, 10},
   {2, 3, 4, 8, 10},
   {2, 3, 5, 6, 8, 9, 10},
   {2, 3, 5, 7, 10},
   {2, 3, 5, 8, 9},
   {2, 3, 6},
   {2, 3, 6, 7, 9},
   {2, 4, 5},
   {2, 4, 5, 6, 7, 9, 10},
   {2, 4, 5, 6, 10},
   {2, 4, 5, 7, 9},
   {2, 4, 6, 7, 8},
   {2, 6, 9, 10},
   {2, 7, 8, 10},
   {2, 9},
   {3, 4, 5, 6, 7, 8, 10},
   {3, 4, 5, 6, 9},
   {3, 4, 5, 7, 8},
   {3, 5, 9, 10},
   {3, 6, 7, 8, 9, 10},
   {3, 6, 8, 10},
   {3, 7, 8, 9},
   {3, 8},
   {4, 5, 7, 8, 9, 10},
   {4, 5, 8, 10},
   {4, 6, 7, 10},
   {4, 6, 8, 9},
   {4, 7},
   {5, 6},
   {5, 6, 7, 9},
   {8, 9, 10}}

theorem npx11_1_2_3_4_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_4_6_8_9_10_val : factSum {1, 2, 3, 4, 6, 8, 9, 10} = 4032753 := by decide
theorem npx11_1_2_3_4_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 8, 9, 10} := by
    rw [npx11_1_2_3_4_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_4_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_4_6_8_9_10_prime) hfac

theorem npx11_1_2_3_4_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_4_7_10_val : factSum {1, 2, 3, 4, 7, 10} = 3633873 := by decide
theorem npx11_1_2_3_4_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 10} := by
    rw [npx11_1_2_3_4_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_4_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_4_7_10_prime) hfac

theorem npx11_1_2_3_4_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_4_8_9_val : factSum {1, 2, 3, 4, 8, 9} = 403233 := by decide
theorem npx11_1_2_3_4_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 8, 9} := by
    rw [npx11_1_2_3_4_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_4_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_4_8_9_prime) hfac

theorem npx11_1_2_3_5_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_5_val : factSum {1, 2, 3, 5} = 129 := by decide
theorem npx11_1_2_3_5 : ¬ IsPowerful (factSum {1, 2, 3, 5}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5} := by
    rw [npx11_1_2_3_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_5_prime) hfac

theorem npx11_1_2_3_5_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_5_6_7_9_10_val : factSum {1, 2, 3, 5, 6, 7, 9, 10} = 3997569 := by decide
theorem npx11_1_2_3_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 9, 10} := by
    rw [npx11_1_2_3_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_5_6_7_9_10_prime) hfac

theorem npx11_1_2_3_5_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_5_6_10_val : factSum {1, 2, 3, 5, 6, 10} = 3629649 := by decide
theorem npx11_1_2_3_5_6_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 10} := by
    rw [npx11_1_2_3_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_5_6_10_prime) hfac

theorem npx11_1_2_3_5_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_5_7_9_val : factSum {1, 2, 3, 5, 7, 9} = 368049 := by decide
theorem npx11_1_2_3_5_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 9} := by
    rw [npx11_1_2_3_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_3_5_7_9_prime) hfac

theorem npx11_1_2_3_6_7_8_prime : (569 : ℕ).Prime := by norm_num
theorem npx11_1_2_3_6_7_8_val : factSum {1, 2, 3, 6, 7, 8} = 46089 := by decide
theorem npx11_1_2_3_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 8}) := by
  have hd : 569 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8} ∧ ¬ 569 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8} := by
    rw [npx11_1_2_3_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_3_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 569) (npx11_1_2_3_6_7_8_prime) hfac

theorem npx11_1_2_4_5_6_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_4_5_6_7_8_10_val : factSum {1, 2, 4, 5, 6, 7, 8, 10} = 3675027 := by decide
theorem npx11_1_2_4_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 8, 10} := by
    rw [npx11_1_2_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_4_5_6_7_8_10_prime) hfac

theorem npx11_1_2_4_5_6_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_4_5_6_9_val : factSum {1, 2, 4, 5, 6, 9} = 363747 := by decide
theorem npx11_1_2_4_5_6_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 9} := by
    rw [npx11_1_2_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_4_5_6_9_prime) hfac

theorem npx11_1_2_4_5_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_4_5_7_8_val : factSum {1, 2, 4, 5, 7, 8} = 45507 := by decide
theorem npx11_1_2_4_5_7_8 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 8} := by
    rw [npx11_1_2_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_4_5_7_8_prime) hfac

theorem npx11_1_2_5_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_5_9_10_val : factSum {1, 2, 5, 9, 10} = 3991803 := by decide
theorem npx11_1_2_5_9_10 : ¬ IsPowerful (factSum {1, 2, 5, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 9, 10} := by
    rw [npx11_1_2_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_5_9_10_prime) hfac

theorem npx11_1_2_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_6_7_8_9_10_val : factSum {1, 2, 6, 7, 8, 9, 10} = 4037763 := by decide
theorem npx11_1_2_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 8, 9, 10} := by
    rw [npx11_1_2_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_6_7_8_9_10_prime) hfac

theorem npx11_1_2_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_6_8_10_val : factSum {1, 2, 6, 8, 10} = 3669843 := by decide
theorem npx11_1_2_6_8_10 : ¬ IsPowerful (factSum {1, 2, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 8, 10} := by
    rw [npx11_1_2_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_6_8_10_prime) hfac

theorem npx11_1_2_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_7_8_9_val : factSum {1, 2, 7, 8, 9} = 408243 := by decide
theorem npx11_1_2_7_8_9 : ¬ IsPowerful (factSum {1, 2, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 8, 9} := by
    rw [npx11_1_2_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_7_8_9_prime) hfac

theorem npx11_1_2_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_1_2_8_val : factSum {1, 2, 8} = 40323 := by decide
theorem npx11_1_2_8 : ¬ IsPowerful (factSum {1, 2, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 8} := by
    rw [npx11_1_2_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_2_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_1_2_8_prime) hfac

theorem npx11_1_3_4_5_6_7_8_9_prime : (569 : ℕ).Prime := by norm_num
theorem npx11_1_3_4_5_6_7_8_9_val : factSum {1, 3, 4, 5, 6, 7, 8, 9} = 409111 := by decide
theorem npx11_1_3_4_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 8, 9}) := by
  have hd : 569 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9} ∧ ¬ 569 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9} := by
    rw [npx11_1_3_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 569) (npx11_1_3_4_5_6_7_8_9_prime) hfac

theorem npx11_1_3_4_5_6_8_prime : (17 : ℕ).Prime := by norm_num
theorem npx11_1_3_4_5_6_8_val : factSum {1, 3, 4, 5, 6, 8} = 41191 := by decide
theorem npx11_1_3_4_5_6_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 8}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8} := by
    rw [npx11_1_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx11_1_3_4_5_6_8_prime) hfac

theorem npx11_1_3_4_9_10_prime : (3991711 : ℕ).Prime := by norm_num
theorem npx11_1_3_4_9_10_val : factSum {1, 3, 4, 9, 10} = 3991711 := by decide
theorem npx11_1_3_4_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 9, 10}) := by
  have hd : 3991711 ^ 1 ∣ factSum {1, 3, 4, 9, 10} ∧ ¬ 3991711 ^ 2 ∣ factSum {1, 3, 4, 9, 10} := by
    rw [npx11_1_3_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3991711) (npx11_1_3_4_9_10_prime) hfac

theorem npx11_1_3_5_7_8_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx11_1_3_5_7_8_9_10_val : factSum {1, 3, 5, 7, 8, 9, 10} = 4037167 := by decide
theorem npx11_1_3_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 7, 8, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 5, 7, 8, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 5, 7, 8, 9, 10} := by
    rw [npx11_1_3_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx11_1_3_5_7_8_9_10_prime) hfac

theorem npx11_1_3_5_8_10_prime : (157 : ℕ).Prime := by norm_num
theorem npx11_1_3_5_8_10_val : factSum {1, 3, 5, 8, 10} = 3669247 := by decide
theorem npx11_1_3_5_8_10 : ¬ IsPowerful (factSum {1, 3, 5, 8, 10}) := by
  have hd : 157 ^ 1 ∣ factSum {1, 3, 5, 8, 10} ∧ ¬ 157 ^ 2 ∣ factSum {1, 3, 5, 8, 10} := by
    rw [npx11_1_3_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 157) (npx11_1_3_5_8_10_prime) hfac

theorem npx11_1_3_6_7_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx11_1_3_6_7_10_val : factSum {1, 3, 6, 7, 10} = 3634567 := by decide
theorem npx11_1_3_6_7_10 : ¬ IsPowerful (factSum {1, 3, 6, 7, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 3, 6, 7, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 6, 7, 10} := by
    rw [npx11_1_3_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx11_1_3_6_7_10_prime) hfac

theorem npx11_1_3_6_8_9_prime : (79 : ℕ).Prime := by norm_num
theorem npx11_1_3_6_8_9_val : factSum {1, 3, 6, 8, 9} = 403927 := by decide
theorem npx11_1_3_6_8_9 : ¬ IsPowerful (factSum {1, 3, 6, 8, 9}) := by
  have hd : 79 ^ 1 ∣ factSum {1, 3, 6, 8, 9} ∧ ¬ 79 ^ 2 ∣ factSum {1, 3, 6, 8, 9} := by
    rw [npx11_1_3_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx11_1_3_6_8_9_prime) hfac

theorem npx11_1_3_7_prime : (103 : ℕ).Prime := by norm_num
theorem npx11_1_3_7_val : factSum {1, 3, 7} = 5047 := by decide
theorem npx11_1_3_7 : ¬ IsPowerful (factSum {1, 3, 7}) := by
  have hd : 103 ^ 1 ∣ factSum {1, 3, 7} ∧ ¬ 103 ^ 2 ∣ factSum {1, 3, 7} := by
    rw [npx11_1_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 103) (npx11_1_3_7_prime) hfac

theorem npx11_1_4_5_6_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx11_1_4_5_6_8_9_10_val : factSum {1, 4, 5, 6, 8, 9, 10} = 4032865 := by decide
theorem npx11_1_4_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 6, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 8, 9, 10} := by
    rw [npx11_1_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx11_1_4_5_6_8_9_10_prime) hfac

theorem npx11_1_4_5_7_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx11_1_4_5_7_10_val : factSum {1, 4, 5, 7, 10} = 3633985 := by decide
theorem npx11_1_4_5_7_10 : ¬ IsPowerful (factSum {1, 4, 5, 7, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 10} := by
    rw [npx11_1_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx11_1_4_5_7_10_prime) hfac

theorem npx11_1_4_5_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx11_1_4_5_8_9_val : factSum {1, 4, 5, 8, 9} = 403345 := by decide
theorem npx11_1_4_5_8_9 : ¬ IsPowerful (factSum {1, 4, 5, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 8, 9} := by
    rw [npx11_1_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx11_1_4_5_8_9_prime) hfac

theorem npx11_1_4_6_prime : (5 : ℕ).Prime := by norm_num
theorem npx11_1_4_6_val : factSum {1, 4, 6} = 745 := by decide
theorem npx11_1_4_6 : ¬ IsPowerful (factSum {1, 4, 6}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6} := by
    rw [npx11_1_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx11_1_4_6_prime) hfac

theorem npx11_1_4_6_7_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx11_1_4_6_7_9_val : factSum {1, 4, 6, 7, 9} = 368665 := by decide
theorem npx11_1_4_6_7_9 : ¬ IsPowerful (factSum {1, 4, 6, 7, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 9} := by
    rw [npx11_1_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx11_1_4_6_7_9_prime) hfac

theorem npx11_1_5_6_7_8_prime : (47 : ℕ).Prime := by norm_num
theorem npx11_1_5_6_7_8_val : factSum {1, 5, 6, 7, 8} = 46201 := by decide
theorem npx11_1_5_6_7_8 : ¬ IsPowerful (factSum {1, 5, 6, 7, 8}) := by
  have hd : 47 ^ 1 ∣ factSum {1, 5, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 5, 6, 7, 8} := by
    rw [npx11_1_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx11_1_5_6_7_8_prime) hfac

theorem npx11_1_7_9_10_prime : (41 : ℕ).Prime := by norm_num
theorem npx11_1_7_9_10_val : factSum {1, 7, 9, 10} = 3996721 := by decide
theorem npx11_1_7_9_10 : ¬ IsPowerful (factSum {1, 7, 9, 10}) := by
  have hd : 41 ^ 1 ∣ factSum {1, 7, 9, 10} ∧ ¬ 41 ^ 2 ∣ factSum {1, 7, 9, 10} := by
    rw [npx11_1_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx11_1_7_9_10_prime) hfac

theorem npx11_1_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx11_1_10_val : factSum {1, 10} = 3628801 := by decide
theorem npx11_1_10 : ¬ IsPowerful (factSum {1, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 10} := by
    rw [npx11_1_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_1_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx11_1_10_prime) hfac

theorem npx11_2_3_4_5_6_7_prime : (739 : ℕ).Prime := by norm_num
theorem npx11_2_3_4_5_6_7_val : factSum {2, 3, 4, 5, 6, 7} = 5912 := by decide
theorem npx11_2_3_4_5_6_7 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7}) := by
  have hd : 739 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7} ∧ ¬ 739 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7} := by
    rw [npx11_2_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 739) (npx11_2_3_4_5_6_7_prime) hfac

theorem npx11_2_3_4_7_8_9_10_prime : (1493 : ℕ).Prime := by norm_num
theorem npx11_2_3_4_7_8_9_10_val : factSum {2, 3, 4, 7, 8, 9, 10} = 4037072 := by decide
theorem npx11_2_3_4_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 7, 8, 9, 10}) := by
  have hd : 1493 ^ 1 ∣ factSum {2, 3, 4, 7, 8, 9, 10} ∧ ¬ 1493 ^ 2 ∣ factSum {2, 3, 4, 7, 8, 9, 10} := by
    rw [npx11_2_3_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 1493) (npx11_2_3_4_7_8_9_10_prime) hfac

theorem npx11_2_3_4_8_10_prime : (114661 : ℕ).Prime := by norm_num
theorem npx11_2_3_4_8_10_val : factSum {2, 3, 4, 8, 10} = 3669152 := by decide
theorem npx11_2_3_4_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 8, 10}) := by
  have hd : 114661 ^ 1 ∣ factSum {2, 3, 4, 8, 10} ∧ ¬ 114661 ^ 2 ∣ factSum {2, 3, 4, 8, 10} := by
    rw [npx11_2_3_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 114661) (npx11_2_3_4_8_10_prime) hfac

theorem npx11_2_3_5_6_8_9_10_prime : (269 : ℕ).Prime := by norm_num
theorem npx11_2_3_5_6_8_9_10_val : factSum {2, 3, 5, 6, 8, 9, 10} = 4032848 := by decide
theorem npx11_2_3_5_6_8_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 6, 8, 9, 10}) := by
  have hd : 269 ^ 1 ∣ factSum {2, 3, 5, 6, 8, 9, 10} ∧ ¬ 269 ^ 2 ∣ factSum {2, 3, 5, 6, 8, 9, 10} := by
    rw [npx11_2_3_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 269) (npx11_2_3_5_6_8_9_10_prime) hfac

theorem npx11_2_3_5_7_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx11_2_3_5_7_10_val : factSum {2, 3, 5, 7, 10} = 3633968 := by decide
theorem npx11_2_3_5_7_10 : ¬ IsPowerful (factSum {2, 3, 5, 7, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {2, 3, 5, 7, 10} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 5, 7, 10} := by
    rw [npx11_2_3_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx11_2_3_5_7_10_prime) hfac

theorem npx11_2_3_5_8_9_prime : (23 : ℕ).Prime := by norm_num
theorem npx11_2_3_5_8_9_val : factSum {2, 3, 5, 8, 9} = 403328 := by decide
theorem npx11_2_3_5_8_9 : ¬ IsPowerful (factSum {2, 3, 5, 8, 9}) := by
  have hd : 23 ^ 1 ∣ factSum {2, 3, 5, 8, 9} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 8, 9} := by
    rw [npx11_2_3_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx11_2_3_5_8_9_prime) hfac

theorem npx11_2_3_6_prime : (7 : ℕ).Prime := by norm_num
theorem npx11_2_3_6_val : factSum {2, 3, 6} = 728 := by decide
theorem npx11_2_3_6 : ¬ IsPowerful (factSum {2, 3, 6}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6} := by
    rw [npx11_2_3_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx11_2_3_6_prime) hfac

theorem npx11_2_3_6_7_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx11_2_3_6_7_9_val : factSum {2, 3, 6, 7, 9} = 368648 := by decide
theorem npx11_2_3_6_7_9 : ¬ IsPowerful (factSum {2, 3, 6, 7, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 9} := by
    rw [npx11_2_3_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_3_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx11_2_3_6_7_9_prime) hfac

theorem npx11_2_4_5_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_4_5_val : factSum {2, 4, 5} = 146 := by decide
theorem npx11_2_4_5 : ¬ IsPowerful (factSum {2, 4, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5} := by
    rw [npx11_2_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_4_5_prime) hfac

theorem npx11_2_4_5_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_4_5_6_7_9_10_val : factSum {2, 4, 5, 6, 7, 9, 10} = 3997586 := by decide
theorem npx11_2_4_5_6_7_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 9, 10} := by
    rw [npx11_2_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_4_5_6_7_9_10_prime) hfac

theorem npx11_2_4_5_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_4_5_6_10_val : factSum {2, 4, 5, 6, 10} = 3629666 := by decide
theorem npx11_2_4_5_6_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 10} := by
    rw [npx11_2_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_4_5_6_10_prime) hfac

theorem npx11_2_4_5_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_4_5_7_9_val : factSum {2, 4, 5, 7, 9} = 368066 := by decide
theorem npx11_2_4_5_7_9 : ¬ IsPowerful (factSum {2, 4, 5, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 9} := by
    rw [npx11_2_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_4_5_7_9_prime) hfac

theorem npx11_2_4_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_4_6_7_8_val : factSum {2, 4, 6, 7, 8} = 46106 := by decide
theorem npx11_2_4_6_7_8 : ¬ IsPowerful (factSum {2, 4, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 8} := by
    rw [npx11_2_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_4_6_7_8_prime) hfac

theorem npx11_2_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_6_9_10_val : factSum {2, 6, 9, 10} = 3992402 := by decide
theorem npx11_2_6_9_10 : ¬ IsPowerful (factSum {2, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 9, 10} := by
    rw [npx11_2_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_6_9_10_prime) hfac

theorem npx11_2_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_7_8_10_val : factSum {2, 7, 8, 10} = 3674162 := by decide
theorem npx11_2_7_8_10 : ¬ IsPowerful (factSum {2, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 8, 10} := by
    rw [npx11_2_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_7_8_10_prime) hfac

theorem npx11_2_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_2_9_val : factSum {2, 9} = 362882 := by decide
theorem npx11_2_9 : ¬ IsPowerful (factSum {2, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 9} := by
    rw [npx11_2_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_2_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_2_9_prime) hfac

theorem npx11_3_4_5_6_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_4_5_6_7_8_10_val : factSum {3, 4, 5, 6, 7, 8, 10} = 3675030 := by decide
theorem npx11_3_4_5_6_7_8_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 8, 10} := by
    rw [npx11_3_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_4_5_6_7_8_10_prime) hfac

theorem npx11_3_4_5_6_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_4_5_6_9_val : factSum {3, 4, 5, 6, 9} = 363750 := by decide
theorem npx11_3_4_5_6_9 : ¬ IsPowerful (factSum {3, 4, 5, 6, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 9} := by
    rw [npx11_3_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_4_5_6_9_prime) hfac

theorem npx11_3_4_5_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_4_5_7_8_val : factSum {3, 4, 5, 7, 8} = 45510 := by decide
theorem npx11_3_4_5_7_8 : ¬ IsPowerful (factSum {3, 4, 5, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 8} := by
    rw [npx11_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_4_5_7_8_prime) hfac

theorem npx11_3_5_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_5_9_10_val : factSum {3, 5, 9, 10} = 3991806 := by decide
theorem npx11_3_5_9_10 : ¬ IsPowerful (factSum {3, 5, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 9, 10} := by
    rw [npx11_3_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_5_9_10_prime) hfac

theorem npx11_3_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_6_7_8_9_10_val : factSum {3, 6, 7, 8, 9, 10} = 4037766 := by decide
theorem npx11_3_6_7_8_9_10 : ¬ IsPowerful (factSum {3, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 8, 9, 10} := by
    rw [npx11_3_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_6_7_8_9_10_prime) hfac

theorem npx11_3_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_6_8_10_val : factSum {3, 6, 8, 10} = 3669846 := by decide
theorem npx11_3_6_8_10 : ¬ IsPowerful (factSum {3, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 8, 10} := by
    rw [npx11_3_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_6_8_10_prime) hfac

theorem npx11_3_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_7_8_9_val : factSum {3, 7, 8, 9} = 408246 := by decide
theorem npx11_3_7_8_9 : ¬ IsPowerful (factSum {3, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 8, 9} := by
    rw [npx11_3_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_7_8_9_prime) hfac

theorem npx11_3_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx11_3_8_val : factSum {3, 8} = 40326 := by decide
theorem npx11_3_8 : ¬ IsPowerful (factSum {3, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 8} := by
    rw [npx11_3_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_3_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx11_3_8_prime) hfac

theorem npx11_4_5_7_8_9_10_prime : (43 : ℕ).Prime := by norm_num
theorem npx11_4_5_7_8_9_10_val : factSum {4, 5, 7, 8, 9, 10} = 4037184 := by decide
theorem npx11_4_5_7_8_9_10 : ¬ IsPowerful (factSum {4, 5, 7, 8, 9, 10}) := by
  have hd : 43 ^ 1 ∣ factSum {4, 5, 7, 8, 9, 10} ∧ ¬ 43 ^ 2 ∣ factSum {4, 5, 7, 8, 9, 10} := by
    rw [npx11_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 43) (npx11_4_5_7_8_9_10_prime) hfac

theorem npx11_4_5_8_10_prime : (83 : ℕ).Prime := by norm_num
theorem npx11_4_5_8_10_val : factSum {4, 5, 8, 10} = 3669264 := by decide
theorem npx11_4_5_8_10 : ¬ IsPowerful (factSum {4, 5, 8, 10}) := by
  have hd : 83 ^ 1 ∣ factSum {4, 5, 8, 10} ∧ ¬ 83 ^ 2 ∣ factSum {4, 5, 8, 10} := by
    rw [npx11_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 83) (npx11_4_5_8_10_prime) hfac

theorem npx11_4_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_4_6_7_10_val : factSum {4, 6, 7, 10} = 3634584 := by decide
theorem npx11_4_6_7_10 : ¬ IsPowerful (factSum {4, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 10} := by
    rw [npx11_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_4_6_7_10_prime) hfac

theorem npx11_4_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_4_6_8_9_val : factSum {4, 6, 8, 9} = 403944 := by decide
theorem npx11_4_6_8_9 : ¬ IsPowerful (factSum {4, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 8, 9} := by
    rw [npx11_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_4_6_8_9_prime) hfac

theorem npx11_4_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_4_7_val : factSum {4, 7} = 5064 := by decide
theorem npx11_4_7 : ¬ IsPowerful (factSum {4, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7} := by
    rw [npx11_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_4_7_prime) hfac

theorem npx11_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_5_6_val : factSum {5, 6} = 840 := by decide
theorem npx11_5_6 : ¬ IsPowerful (factSum {5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6} := by
    rw [npx11_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_5_6_prime) hfac

theorem npx11_5_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx11_5_6_7_9_val : factSum {5, 6, 7, 9} = 368760 := by decide
theorem npx11_5_6_7_9 : ¬ IsPowerful (factSum {5, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 9} := by
    rw [npx11_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx11_5_6_7_9_prime) hfac

theorem npx11_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx11_8_9_10_val : factSum {8, 9, 10} = 4032000 := by decide
theorem npx11_8_9_10 : ¬ IsPowerful (factSum {8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {8, 9, 10} := by
    rw [npx11_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx11_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx11_8_9_10_prime) hfac

/-- Shard 11: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_11_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 11)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_11 := by
  decide

/-- Every member of `excluded10_11` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_11 :
    ∀ S ∈ excluded10_11, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_11, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx11_1_2_3_4_6_8_9_10
  · subst h; exact npx11_1_2_3_4_7_10
  · subst h; exact npx11_1_2_3_4_8_9
  · subst h; exact npx11_1_2_3_5
  · subst h; exact npx11_1_2_3_5_6_7_9_10
  · subst h; exact npx11_1_2_3_5_6_10
  · subst h; exact npx11_1_2_3_5_7_9
  · subst h; exact npx11_1_2_3_6_7_8
  · subst h; exact npx11_1_2_4_5_6_7_8_10
  · subst h; exact npx11_1_2_4_5_6_9
  · subst h; exact npx11_1_2_4_5_7_8
  · subst h; exact npx11_1_2_5_9_10
  · subst h; exact npx11_1_2_6_7_8_9_10
  · subst h; exact npx11_1_2_6_8_10
  · subst h; exact npx11_1_2_7_8_9
  · subst h; exact npx11_1_2_8
  · subst h; exact npx11_1_3_4_5_6_7_8_9
  · subst h; exact npx11_1_3_4_5_6_8
  · subst h; exact npx11_1_3_4_9_10
  · subst h; exact npx11_1_3_5_7_8_9_10
  · subst h; exact npx11_1_3_5_8_10
  · subst h; exact npx11_1_3_6_7_10
  · subst h; exact npx11_1_3_6_8_9
  · subst h; exact npx11_1_3_7
  · subst h; exact npx11_1_4_5_6_8_9_10
  · subst h; exact npx11_1_4_5_7_10
  · subst h; exact npx11_1_4_5_8_9
  · subst h; exact npx11_1_4_6
  · subst h; exact npx11_1_4_6_7_9
  · subst h; exact npx11_1_5_6_7_8
  · subst h; exact npx11_1_7_9_10
  · subst h; exact npx11_1_10
  · subst h; exact npx11_2_3_4_5_6_7
  · subst h; exact npx11_2_3_4_7_8_9_10
  · subst h; exact npx11_2_3_4_8_10
  · subst h; exact npx11_2_3_5_6_8_9_10
  · subst h; exact npx11_2_3_5_7_10
  · subst h; exact npx11_2_3_5_8_9
  · subst h; exact npx11_2_3_6
  · subst h; exact npx11_2_3_6_7_9
  · subst h; exact npx11_2_4_5
  · subst h; exact npx11_2_4_5_6_7_9_10
  · subst h; exact npx11_2_4_5_6_10
  · subst h; exact npx11_2_4_5_7_9
  · subst h; exact npx11_2_4_6_7_8
  · subst h; exact npx11_2_6_9_10
  · subst h; exact npx11_2_7_8_10
  · subst h; exact npx11_2_9
  · subst h; exact npx11_3_4_5_6_7_8_10
  · subst h; exact npx11_3_4_5_6_9
  · subst h; exact npx11_3_4_5_7_8
  · subst h; exact npx11_3_5_9_10
  · subst h; exact npx11_3_6_7_8_9_10
  · subst h; exact npx11_3_6_8_10
  · subst h; exact npx11_3_7_8_9
  · subst h; exact npx11_3_8
  · subst h; exact npx11_4_5_7_8_9_10
  · subst h; exact npx11_4_5_8_10
  · subst h; exact npx11_4_6_7_10
  · subst h; exact npx11_4_6_8_9
  · subst h; exact npx11_4_7
  · subst h; exact npx11_5_6
  · subst h; exact npx11_5_6_7_9
  · subst h; exact npx11_8_9_10

/-- Shard 11: powerfulness forces membership in the twenty-three. -/
theorem shard_11 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 11)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_11_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_11 S hex)

/-! ## Shard 12: `S.sum % 16 = 12` -/

/-- The excluded members of shard 12. -/
def excluded10_12 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 7},
   {1, 2, 3, 4, 7, 8, 9, 10},
   {1, 2, 3, 4, 8, 10},
   {1, 2, 3, 5, 6, 8, 9, 10},
   {1, 2, 3, 5, 7, 10},
   {1, 2, 3, 5, 8, 9},
   {1, 2, 3, 6, 7, 9},
   {1, 2, 4, 5},
   {1, 2, 4, 5, 6, 7, 9, 10},
   {1, 2, 4, 5, 6, 10},
   {1, 2, 4, 5, 7, 9},
   {1, 2, 4, 6, 7, 8},
   {1, 2, 6, 9, 10},
   {1, 2, 7, 8, 10},
   {1, 2, 9},
   {1, 3, 4, 5, 6, 7, 8, 10},
   {1, 3, 4, 5, 6, 9},
   {1, 3, 4, 5, 7, 8},
   {1, 3, 5, 9, 10},
   {1, 3, 6, 7, 8, 9, 10},
   {1, 3, 6, 8, 10},
   {1, 3, 7, 8, 9},
   {1, 3, 8},
   {1, 4, 5, 7, 8, 9, 10},
   {1, 4, 5, 8, 10},
   {1, 4, 6, 7, 10},
   {1, 4, 6, 8, 9},
   {1, 4, 7},
   {1, 5, 6, 7, 9},
   {1, 8, 9, 10},
   {2, 3, 4, 5, 6, 7, 8, 9},
   {2, 3, 4, 5, 6, 8},
   {2, 3, 4, 9, 10},
   {2, 3, 5, 7, 8, 9, 10},
   {2, 3, 5, 8, 10},
   {2, 3, 6, 7, 10},
   {2, 3, 6, 8, 9},
   {2, 3, 7},
   {2, 4, 5, 6, 8, 9, 10},
   {2, 4, 5, 7, 10},
   {2, 4, 5, 8, 9},
   {2, 4, 6},
   {2, 4, 6, 7, 9},
   {2, 5, 6, 7, 8},
   {2, 7, 9, 10},
   {2, 10},
   {3, 4, 5},
   {3, 4, 5, 6, 7, 9, 10},
   {3, 4, 5, 6, 10},
   {3, 4, 5, 7, 9},
   {3, 4, 6, 7, 8},
   {3, 6, 9, 10},
   {3, 7, 8, 10},
   {3, 9},
   {4, 5, 9, 10},
   {4, 6, 7, 8, 9, 10},
   {4, 6, 8, 10},
   {4, 7, 8, 9},
   {4, 8},
   {5, 6, 7, 10},
   {5, 6, 8, 9},
   {5, 7}}

theorem npx12_1_2_3_4_5_6_7_prime : (73 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_4_5_6_7_val : factSum {1, 2, 3, 4, 5, 6, 7} = 5913 := by decide
theorem npx12_1_2_3_4_5_6_7 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7}) := by
  have hd : 73 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7} := by
    rw [npx12_1_2_3_4_5_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_4_5_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 73) (npx12_1_2_3_4_5_6_7_prime) hfac

theorem npx12_1_2_3_4_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_4_7_8_9_10_val : factSum {1, 2, 3, 4, 7, 8, 9, 10} = 4037073 := by decide
theorem npx12_1_2_3_4_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 8, 9, 10} := by
    rw [npx12_1_2_3_4_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_4_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_3_4_7_8_9_10_prime) hfac

theorem npx12_1_2_3_4_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_4_8_10_val : factSum {1, 2, 3, 4, 8, 10} = 3669153 := by decide
theorem npx12_1_2_3_4_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 8, 10} := by
    rw [npx12_1_2_3_4_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_4_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_3_4_8_10_prime) hfac

theorem npx12_1_2_3_5_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_5_6_8_9_10_val : factSum {1, 2, 3, 5, 6, 8, 9, 10} = 4032849 := by decide
theorem npx12_1_2_3_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 8, 9, 10} := by
    rw [npx12_1_2_3_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_3_5_6_8_9_10_prime) hfac

theorem npx12_1_2_3_5_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_5_7_10_val : factSum {1, 2, 3, 5, 7, 10} = 3633969 := by decide
theorem npx12_1_2_3_5_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 10} := by
    rw [npx12_1_2_3_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_3_5_7_10_prime) hfac

theorem npx12_1_2_3_5_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_5_8_9_val : factSum {1, 2, 3, 5, 8, 9} = 403329 := by decide
theorem npx12_1_2_3_5_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 5, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 8, 9} := by
    rw [npx12_1_2_3_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_3_5_8_9_prime) hfac

theorem npx12_1_2_3_6_7_9_prime : (40961 : ℕ).Prime := by norm_num
theorem npx12_1_2_3_6_7_9_val : factSum {1, 2, 3, 6, 7, 9} = 368649 := by decide
theorem npx12_1_2_3_6_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 9}) := by
  have hd : 40961 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 9} ∧ ¬ 40961 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 9} := by
    rw [npx12_1_2_3_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_3_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40961) (npx12_1_2_3_6_7_9_prime) hfac

theorem npx12_1_2_4_5_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_4_5_val : factSum {1, 2, 4, 5} = 147 := by decide
theorem npx12_1_2_4_5 : ¬ IsPowerful (factSum {1, 2, 4, 5}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5} := by
    rw [npx12_1_2_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_4_5_prime) hfac

theorem npx12_1_2_4_5_6_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_4_5_6_7_9_10_val : factSum {1, 2, 4, 5, 6, 7, 9, 10} = 3997587 := by decide
theorem npx12_1_2_4_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 9, 10} := by
    rw [npx12_1_2_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_4_5_6_7_9_10_prime) hfac

theorem npx12_1_2_4_5_6_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_4_5_6_10_val : factSum {1, 2, 4, 5, 6, 10} = 3629667 := by decide
theorem npx12_1_2_4_5_6_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 10} := by
    rw [npx12_1_2_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_4_5_6_10_prime) hfac

theorem npx12_1_2_4_5_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_4_5_7_9_val : factSum {1, 2, 4, 5, 7, 9} = 368067 := by decide
theorem npx12_1_2_4_5_7_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 9} := by
    rw [npx12_1_2_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_4_5_7_9_prime) hfac

theorem npx12_1_2_4_6_7_8_prime : (47 : ℕ).Prime := by norm_num
theorem npx12_1_2_4_6_7_8_val : factSum {1, 2, 4, 6, 7, 8} = 46107 := by decide
theorem npx12_1_2_4_6_7_8 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 8}) := by
  have hd : 47 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8} := by
    rw [npx12_1_2_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx12_1_2_4_6_7_8_prime) hfac

theorem npx12_1_2_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_6_9_10_val : factSum {1, 2, 6, 9, 10} = 3992403 := by decide
theorem npx12_1_2_6_9_10 : ¬ IsPowerful (factSum {1, 2, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 9, 10} := by
    rw [npx12_1_2_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_6_9_10_prime) hfac

theorem npx12_1_2_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_7_8_10_val : factSum {1, 2, 7, 8, 10} = 3674163 := by decide
theorem npx12_1_2_7_8_10 : ¬ IsPowerful (factSum {1, 2, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 8, 10} := by
    rw [npx12_1_2_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_7_8_10_prime) hfac

theorem npx12_1_2_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_1_2_9_val : factSum {1, 2, 9} = 362883 := by decide
theorem npx12_1_2_9 : ¬ IsPowerful (factSum {1, 2, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 9} := by
    rw [npx12_1_2_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_2_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_1_2_9_prime) hfac

theorem npx12_1_3_4_5_6_7_8_10_prime : (71 : ℕ).Prime := by norm_num
theorem npx12_1_3_4_5_6_7_8_10_val : factSum {1, 3, 4, 5, 6, 7, 8, 10} = 3675031 := by decide
theorem npx12_1_3_4_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 8, 10}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 10} := by
    rw [npx12_1_3_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx12_1_3_4_5_6_7_8_10_prime) hfac

theorem npx12_1_3_4_5_6_9_prime : (363751 : ℕ).Prime := by norm_num
theorem npx12_1_3_4_5_6_9_val : factSum {1, 3, 4, 5, 6, 9} = 363751 := by decide
theorem npx12_1_3_4_5_6_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 9}) := by
  have hd : 363751 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 9} ∧ ¬ 363751 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 9} := by
    rw [npx12_1_3_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 363751) (npx12_1_3_4_5_6_9_prime) hfac

theorem npx12_1_3_4_5_7_8_prime : (71 : ℕ).Prime := by norm_num
theorem npx12_1_3_4_5_7_8_val : factSum {1, 3, 4, 5, 7, 8} = 45511 := by decide
theorem npx12_1_3_4_5_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 8}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8} := by
    rw [npx12_1_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx12_1_3_4_5_7_8_prime) hfac

theorem npx12_1_3_5_9_10_prime : (3991807 : ℕ).Prime := by norm_num
theorem npx12_1_3_5_9_10_val : factSum {1, 3, 5, 9, 10} = 3991807 := by decide
theorem npx12_1_3_5_9_10 : ¬ IsPowerful (factSum {1, 3, 5, 9, 10}) := by
  have hd : 3991807 ^ 1 ∣ factSum {1, 3, 5, 9, 10} ∧ ¬ 3991807 ^ 2 ∣ factSum {1, 3, 5, 9, 10} := by
    rw [npx12_1_3_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3991807) (npx12_1_3_5_9_10_prime) hfac

theorem npx12_1_3_6_7_8_9_10_prime : (4037767 : ℕ).Prime := by norm_num
theorem npx12_1_3_6_7_8_9_10_val : factSum {1, 3, 6, 7, 8, 9, 10} = 4037767 := by decide
theorem npx12_1_3_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 6, 7, 8, 9, 10}) := by
  have hd : 4037767 ^ 1 ∣ factSum {1, 3, 6, 7, 8, 9, 10} ∧ ¬ 4037767 ^ 2 ∣ factSum {1, 3, 6, 7, 8, 9, 10} := by
    rw [npx12_1_3_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4037767) (npx12_1_3_6_7_8_9_10_prime) hfac

theorem npx12_1_3_6_8_10_prime : (3669847 : ℕ).Prime := by norm_num
theorem npx12_1_3_6_8_10_val : factSum {1, 3, 6, 8, 10} = 3669847 := by decide
theorem npx12_1_3_6_8_10 : ¬ IsPowerful (factSum {1, 3, 6, 8, 10}) := by
  have hd : 3669847 ^ 1 ∣ factSum {1, 3, 6, 8, 10} ∧ ¬ 3669847 ^ 2 ∣ factSum {1, 3, 6, 8, 10} := by
    rw [npx12_1_3_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3669847) (npx12_1_3_6_8_10_prime) hfac

theorem npx12_1_3_7_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx12_1_3_7_8_9_val : factSum {1, 3, 7, 8, 9} = 408247 := by decide
theorem npx12_1_3_7_8_9 : ¬ IsPowerful (factSum {1, 3, 7, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8, 9} := by
    rw [npx12_1_3_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx12_1_3_7_8_9_prime) hfac

theorem npx12_1_3_8_prime : (823 : ℕ).Prime := by norm_num
theorem npx12_1_3_8_val : factSum {1, 3, 8} = 40327 := by decide
theorem npx12_1_3_8 : ¬ IsPowerful (factSum {1, 3, 8}) := by
  have hd : 823 ^ 1 ∣ factSum {1, 3, 8} ∧ ¬ 823 ^ 2 ∣ factSum {1, 3, 8} := by
    rw [npx12_1_3_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_3_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 823) (npx12_1_3_8_prime) hfac

theorem npx12_1_4_5_7_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx12_1_4_5_7_8_9_10_val : factSum {1, 4, 5, 7, 8, 9, 10} = 4037185 := by decide
theorem npx12_1_4_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 7, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 8, 9, 10} := by
    rw [npx12_1_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx12_1_4_5_7_8_9_10_prime) hfac

theorem npx12_1_4_5_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx12_1_4_5_8_10_val : factSum {1, 4, 5, 8, 10} = 3669265 := by decide
theorem npx12_1_4_5_8_10 : ¬ IsPowerful (factSum {1, 4, 5, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 5, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 8, 10} := by
    rw [npx12_1_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx12_1_4_5_8_10_prime) hfac

theorem npx12_1_4_6_7_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx12_1_4_6_7_10_val : factSum {1, 4, 6, 7, 10} = 3634585 := by decide
theorem npx12_1_4_6_7_10 : ¬ IsPowerful (factSum {1, 4, 6, 7, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 10} := by
    rw [npx12_1_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx12_1_4_6_7_10_prime) hfac

theorem npx12_1_4_6_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx12_1_4_6_8_9_val : factSum {1, 4, 6, 8, 9} = 403945 := by decide
theorem npx12_1_4_6_8_9 : ¬ IsPowerful (factSum {1, 4, 6, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 8, 9} := by
    rw [npx12_1_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx12_1_4_6_8_9_prime) hfac

theorem npx12_1_4_7_prime : (5 : ℕ).Prime := by norm_num
theorem npx12_1_4_7_val : factSum {1, 4, 7} = 5065 := by decide
theorem npx12_1_4_7 : ¬ IsPowerful (factSum {1, 4, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7} := by
    rw [npx12_1_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx12_1_4_7_prime) hfac

theorem npx12_1_5_6_7_9_prime : (499 : ℕ).Prime := by norm_num
theorem npx12_1_5_6_7_9_val : factSum {1, 5, 6, 7, 9} = 368761 := by decide
theorem npx12_1_5_6_7_9 : ¬ IsPowerful (factSum {1, 5, 6, 7, 9}) := by
  have hd : 499 ^ 1 ∣ factSum {1, 5, 6, 7, 9} ∧ ¬ 499 ^ 2 ∣ factSum {1, 5, 6, 7, 9} := by
    rw [npx12_1_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 499) (npx12_1_5_6_7_9_prime) hfac

theorem npx12_1_8_9_10_prime : (37 : ℕ).Prime := by norm_num
theorem npx12_1_8_9_10_val : factSum {1, 8, 9, 10} = 4032001 := by decide
theorem npx12_1_8_9_10 : ¬ IsPowerful (factSum {1, 8, 9, 10}) := by
  have hd : 37 ^ 1 ∣ factSum {1, 8, 9, 10} ∧ ¬ 37 ^ 2 ∣ factSum {1, 8, 9, 10} := by
    rw [npx12_1_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_1_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx12_1_8_9_10_prime) hfac

theorem npx12_2_3_4_5_6_7_8_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx12_2_3_4_5_6_7_8_9_val : factSum {2, 3, 4, 5, 6, 7, 8, 9} = 409112 := by decide
theorem npx12_2_3_4_5_6_7_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 8, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9} := by
    rw [npx12_2_3_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx12_2_3_4_5_6_7_8_9_prime) hfac

theorem npx12_2_3_4_5_6_8_prime : (19 : ℕ).Prime := by norm_num
theorem npx12_2_3_4_5_6_8_val : factSum {2, 3, 4, 5, 6, 8} = 41192 := by decide
theorem npx12_2_3_4_5_6_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 8}) := by
  have hd : 19 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8} := by
    rw [npx12_2_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx12_2_3_4_5_6_8_prime) hfac

theorem npx12_2_3_4_9_10_prime : (79 : ℕ).Prime := by norm_num
theorem npx12_2_3_4_9_10_val : factSum {2, 3, 4, 9, 10} = 3991712 := by decide
theorem npx12_2_3_4_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 9, 10}) := by
  have hd : 79 ^ 1 ∣ factSum {2, 3, 4, 9, 10} ∧ ¬ 79 ^ 2 ∣ factSum {2, 3, 4, 9, 10} := by
    rw [npx12_2_3_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx12_2_3_4_9_10_prime) hfac

theorem npx12_2_3_5_7_8_9_10_prime : (252323 : ℕ).Prime := by norm_num
theorem npx12_2_3_5_7_8_9_10_val : factSum {2, 3, 5, 7, 8, 9, 10} = 4037168 := by decide
theorem npx12_2_3_5_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 7, 8, 9, 10}) := by
  have hd : 252323 ^ 1 ∣ factSum {2, 3, 5, 7, 8, 9, 10} ∧ ¬ 252323 ^ 2 ∣ factSum {2, 3, 5, 7, 8, 9, 10} := by
    rw [npx12_2_3_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 252323) (npx12_2_3_5_7_8_9_10_prime) hfac

theorem npx12_2_3_5_8_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx12_2_3_5_8_10_val : factSum {2, 3, 5, 8, 10} = 3669248 := by decide
theorem npx12_2_3_5_8_10 : ¬ IsPowerful (factSum {2, 3, 5, 8, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 5, 8, 10} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 5, 8, 10} := by
    rw [npx12_2_3_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx12_2_3_5_8_10_prime) hfac

theorem npx12_2_3_6_7_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx12_2_3_6_7_10_val : factSum {2, 3, 6, 7, 10} = 3634568 := by decide
theorem npx12_2_3_6_7_10 : ¬ IsPowerful (factSum {2, 3, 6, 7, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 10} := by
    rw [npx12_2_3_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx12_2_3_6_7_10_prime) hfac

theorem npx12_2_3_6_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx12_2_3_6_8_9_val : factSum {2, 3, 6, 8, 9} = 403928 := by decide
theorem npx12_2_3_6_8_9 : ¬ IsPowerful (factSum {2, 3, 6, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8, 9} := by
    rw [npx12_2_3_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx12_2_3_6_8_9_prime) hfac

theorem npx12_2_3_7_prime : (631 : ℕ).Prime := by norm_num
theorem npx12_2_3_7_val : factSum {2, 3, 7} = 5048 := by decide
theorem npx12_2_3_7 : ¬ IsPowerful (factSum {2, 3, 7}) := by
  have hd : 631 ^ 1 ∣ factSum {2, 3, 7} ∧ ¬ 631 ^ 2 ∣ factSum {2, 3, 7} := by
    rw [npx12_2_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 631) (npx12_2_3_7_prime) hfac

theorem npx12_2_4_5_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_4_5_6_8_9_10_val : factSum {2, 4, 5, 6, 8, 9, 10} = 4032866 := by decide
theorem npx12_2_4_5_6_8_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 8, 9, 10} := by
    rw [npx12_2_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_4_5_6_8_9_10_prime) hfac

theorem npx12_2_4_5_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_4_5_7_10_val : factSum {2, 4, 5, 7, 10} = 3633986 := by decide
theorem npx12_2_4_5_7_10 : ¬ IsPowerful (factSum {2, 4, 5, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 10} := by
    rw [npx12_2_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_4_5_7_10_prime) hfac

theorem npx12_2_4_5_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_4_5_8_9_val : factSum {2, 4, 5, 8, 9} = 403346 := by decide
theorem npx12_2_4_5_8_9 : ¬ IsPowerful (factSum {2, 4, 5, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 8, 9} := by
    rw [npx12_2_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_4_5_8_9_prime) hfac

theorem npx12_2_4_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_4_6_val : factSum {2, 4, 6} = 746 := by decide
theorem npx12_2_4_6 : ¬ IsPowerful (factSum {2, 4, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6} := by
    rw [npx12_2_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_4_6_prime) hfac

theorem npx12_2_4_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_4_6_7_9_val : factSum {2, 4, 6, 7, 9} = 368666 := by decide
theorem npx12_2_4_6_7_9 : ¬ IsPowerful (factSum {2, 4, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 9} := by
    rw [npx12_2_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_4_6_7_9_prime) hfac

theorem npx12_2_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_5_6_7_8_val : factSum {2, 5, 6, 7, 8} = 46202 := by decide
theorem npx12_2_5_6_7_8 : ¬ IsPowerful (factSum {2, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 8} := by
    rw [npx12_2_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_5_6_7_8_prime) hfac

theorem npx12_2_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_7_9_10_val : factSum {2, 7, 9, 10} = 3996722 := by decide
theorem npx12_2_7_9_10 : ¬ IsPowerful (factSum {2, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 9, 10} := by
    rw [npx12_2_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_7_9_10_prime) hfac

theorem npx12_2_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_2_10_val : factSum {2, 10} = 3628802 := by decide
theorem npx12_2_10 : ¬ IsPowerful (factSum {2, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 10} := by
    rw [npx12_2_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_2_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_2_10_prime) hfac

theorem npx12_3_4_5_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_4_5_val : factSum {3, 4, 5} = 150 := by decide
theorem npx12_3_4_5 : ¬ IsPowerful (factSum {3, 4, 5}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5} := by
    rw [npx12_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_4_5_prime) hfac

theorem npx12_3_4_5_6_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_4_5_6_7_9_10_val : factSum {3, 4, 5, 6, 7, 9, 10} = 3997590 := by decide
theorem npx12_3_4_5_6_7_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 9, 10} := by
    rw [npx12_3_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_4_5_6_7_9_10_prime) hfac

theorem npx12_3_4_5_6_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_4_5_6_10_val : factSum {3, 4, 5, 6, 10} = 3629670 := by decide
theorem npx12_3_4_5_6_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 10} := by
    rw [npx12_3_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_4_5_6_10_prime) hfac

theorem npx12_3_4_5_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_4_5_7_9_val : factSum {3, 4, 5, 7, 9} = 368070 := by decide
theorem npx12_3_4_5_7_9 : ¬ IsPowerful (factSum {3, 4, 5, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 9} := by
    rw [npx12_3_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_4_5_7_9_prime) hfac

theorem npx12_3_4_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_4_6_7_8_val : factSum {3, 4, 6, 7, 8} = 46110 := by decide
theorem npx12_3_4_6_7_8 : ¬ IsPowerful (factSum {3, 4, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 8} := by
    rw [npx12_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_4_6_7_8_prime) hfac

theorem npx12_3_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_6_9_10_val : factSum {3, 6, 9, 10} = 3992406 := by decide
theorem npx12_3_6_9_10 : ¬ IsPowerful (factSum {3, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 9, 10} := by
    rw [npx12_3_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_6_9_10_prime) hfac

theorem npx12_3_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_7_8_10_val : factSum {3, 7, 8, 10} = 3674166 := by decide
theorem npx12_3_7_8_10 : ¬ IsPowerful (factSum {3, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 8, 10} := by
    rw [npx12_3_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_7_8_10_prime) hfac

theorem npx12_3_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx12_3_9_val : factSum {3, 9} = 362886 := by decide
theorem npx12_3_9 : ¬ IsPowerful (factSum {3, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 9} := by
    rw [npx12_3_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_3_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx12_3_9_prime) hfac

theorem npx12_4_5_9_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx12_4_5_9_10_val : factSum {4, 5, 9, 10} = 3991824 := by decide
theorem npx12_4_5_9_10 : ¬ IsPowerful (factSum {4, 5, 9, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {4, 5, 9, 10} ∧ ¬ 19 ^ 2 ∣ factSum {4, 5, 9, 10} := by
    rw [npx12_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx12_4_5_9_10_prime) hfac

theorem npx12_4_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_4_6_7_8_9_10_val : factSum {4, 6, 7, 8, 9, 10} = 4037784 := by decide
theorem npx12_4_6_7_8_9_10 : ¬ IsPowerful (factSum {4, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 8, 9, 10} := by
    rw [npx12_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_4_6_7_8_9_10_prime) hfac

theorem npx12_4_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_4_6_8_10_val : factSum {4, 6, 8, 10} = 3669864 := by decide
theorem npx12_4_6_8_10 : ¬ IsPowerful (factSum {4, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 8, 10} := by
    rw [npx12_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_4_6_8_10_prime) hfac

theorem npx12_4_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_4_7_8_9_val : factSum {4, 7, 8, 9} = 408264 := by decide
theorem npx12_4_7_8_9 : ¬ IsPowerful (factSum {4, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 8, 9} := by
    rw [npx12_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_4_7_8_9_prime) hfac

theorem npx12_4_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_4_8_val : factSum {4, 8} = 40344 := by decide
theorem npx12_4_8 : ¬ IsPowerful (factSum {4, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 8} := by
    rw [npx12_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_4_8_prime) hfac

theorem npx12_5_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_5_6_7_10_val : factSum {5, 6, 7, 10} = 3634680 := by decide
theorem npx12_5_6_7_10 : ¬ IsPowerful (factSum {5, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 10} := by
    rw [npx12_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_5_6_7_10_prime) hfac

theorem npx12_5_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_5_6_8_9_val : factSum {5, 6, 8, 9} = 404040 := by decide
theorem npx12_5_6_8_9 : ¬ IsPowerful (factSum {5, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 8, 9} := by
    rw [npx12_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_5_6_8_9_prime) hfac

theorem npx12_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx12_5_7_val : factSum {5, 7} = 5160 := by decide
theorem npx12_5_7 : ¬ IsPowerful (factSum {5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7} := by
    rw [npx12_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx12_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx12_5_7_prime) hfac

/-- Shard 12: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_12_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 12)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_12 := by
  decide

/-- Every member of `excluded10_12` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_12 :
    ∀ S ∈ excluded10_12, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_12, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx12_1_2_3_4_5_6_7
  · subst h; exact npx12_1_2_3_4_7_8_9_10
  · subst h; exact npx12_1_2_3_4_8_10
  · subst h; exact npx12_1_2_3_5_6_8_9_10
  · subst h; exact npx12_1_2_3_5_7_10
  · subst h; exact npx12_1_2_3_5_8_9
  · subst h; exact npx12_1_2_3_6_7_9
  · subst h; exact npx12_1_2_4_5
  · subst h; exact npx12_1_2_4_5_6_7_9_10
  · subst h; exact npx12_1_2_4_5_6_10
  · subst h; exact npx12_1_2_4_5_7_9
  · subst h; exact npx12_1_2_4_6_7_8
  · subst h; exact npx12_1_2_6_9_10
  · subst h; exact npx12_1_2_7_8_10
  · subst h; exact npx12_1_2_9
  · subst h; exact npx12_1_3_4_5_6_7_8_10
  · subst h; exact npx12_1_3_4_5_6_9
  · subst h; exact npx12_1_3_4_5_7_8
  · subst h; exact npx12_1_3_5_9_10
  · subst h; exact npx12_1_3_6_7_8_9_10
  · subst h; exact npx12_1_3_6_8_10
  · subst h; exact npx12_1_3_7_8_9
  · subst h; exact npx12_1_3_8
  · subst h; exact npx12_1_4_5_7_8_9_10
  · subst h; exact npx12_1_4_5_8_10
  · subst h; exact npx12_1_4_6_7_10
  · subst h; exact npx12_1_4_6_8_9
  · subst h; exact npx12_1_4_7
  · subst h; exact npx12_1_5_6_7_9
  · subst h; exact npx12_1_8_9_10
  · subst h; exact npx12_2_3_4_5_6_7_8_9
  · subst h; exact npx12_2_3_4_5_6_8
  · subst h; exact npx12_2_3_4_9_10
  · subst h; exact npx12_2_3_5_7_8_9_10
  · subst h; exact npx12_2_3_5_8_10
  · subst h; exact npx12_2_3_6_7_10
  · subst h; exact npx12_2_3_6_8_9
  · subst h; exact npx12_2_3_7
  · subst h; exact npx12_2_4_5_6_8_9_10
  · subst h; exact npx12_2_4_5_7_10
  · subst h; exact npx12_2_4_5_8_9
  · subst h; exact npx12_2_4_6
  · subst h; exact npx12_2_4_6_7_9
  · subst h; exact npx12_2_5_6_7_8
  · subst h; exact npx12_2_7_9_10
  · subst h; exact npx12_2_10
  · subst h; exact npx12_3_4_5
  · subst h; exact npx12_3_4_5_6_7_9_10
  · subst h; exact npx12_3_4_5_6_10
  · subst h; exact npx12_3_4_5_7_9
  · subst h; exact npx12_3_4_6_7_8
  · subst h; exact npx12_3_6_9_10
  · subst h; exact npx12_3_7_8_10
  · subst h; exact npx12_3_9
  · subst h; exact npx12_4_5_9_10
  · subst h; exact npx12_4_6_7_8_9_10
  · subst h; exact npx12_4_6_8_10
  · subst h; exact npx12_4_7_8_9
  · subst h; exact npx12_4_8
  · subst h; exact npx12_5_6_7_10
  · subst h; exact npx12_5_6_8_9
  · subst h; exact npx12_5_7

/-- Shard 12: powerfulness forces membership in the twenty-three. -/
theorem shard_12 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 12)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_12_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_12 S hex)

/-! ## Shard 13: `S.sum % 16 = 13` -/

/-- The excluded members of shard 13. -/
def excluded10_13 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 7, 8, 9},
   {1, 2, 3, 4, 5, 6, 8},
   {1, 2, 3, 4, 9, 10},
   {1, 2, 3, 5, 7, 8, 9, 10},
   {1, 2, 3, 5, 8, 10},
   {1, 2, 3, 6, 7, 10},
   {1, 2, 3, 6, 8, 9},
   {1, 2, 3, 7},
   {1, 2, 4, 5, 6, 8, 9, 10},
   {1, 2, 4, 5, 7, 10},
   {1, 2, 4, 5, 8, 9},
   {1, 2, 4, 6},
   {1, 2, 4, 6, 7, 9},
   {1, 2, 5, 6, 7, 8},
   {1, 2, 7, 9, 10},
   {1, 2, 10},
   {1, 3, 4, 5},
   {1, 3, 4, 5, 6, 7, 9, 10},
   {1, 3, 4, 5, 6, 10},
   {1, 3, 4, 5, 7, 9},
   {1, 3, 4, 6, 7, 8},
   {1, 3, 6, 9, 10},
   {1, 3, 7, 8, 10},
   {1, 3, 9},
   {1, 4, 5, 9, 10},
   {1, 4, 6, 7, 8, 9, 10},
   {1, 4, 6, 8, 10},
   {1, 4, 7, 8, 9},
   {1, 4, 8},
   {1, 5, 6, 7, 10},
   {1, 5, 6, 8, 9},
   {1, 5, 7},
   {2, 3, 4, 5, 6, 7, 8, 10},
   {2, 3, 4, 5, 6, 9},
   {2, 3, 4, 5, 7, 8},
   {2, 3, 5, 9, 10},
   {2, 3, 6, 7, 8, 9, 10},
   {2, 3, 6, 8, 10},
   {2, 3, 7, 8, 9},
   {2, 4, 5, 7, 8, 9, 10},
   {2, 4, 5, 8, 10},
   {2, 4, 6, 7, 10},
   {2, 4, 6, 8, 9},
   {2, 4, 7},
   {2, 5, 6},
   {2, 5, 6, 7, 9},
   {2, 8, 9, 10},
   {3, 4, 5, 6, 8, 9, 10},
   {3, 4, 5, 7, 10},
   {3, 4, 5, 8, 9},
   {3, 4, 6},
   {3, 4, 6, 7, 9},
   {3, 5, 6, 7, 8},
   {3, 7, 9, 10},
   {3, 10},
   {4, 6, 9, 10},
   {4, 7, 8, 10},
   {4, 9},
   {5, 6, 7, 8, 9, 10},
   {5, 6, 8, 10},
   {5, 7, 8, 9},
   {5, 8},
   {6, 7}}

theorem npx13_1_2_3_4_5_6_7_8_9_prime : (131 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_4_5_6_7_8_9_val : factSum {1, 2, 3, 4, 5, 6, 7, 8, 9} = 409113 := by decide
theorem npx13_1_2_3_4_5_6_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 8, 9}) := by
  have hd : 131 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9} ∧ ¬ 131 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9} := by
    rw [npx13_1_2_3_4_5_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_4_5_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 131) (npx13_1_2_3_4_5_6_7_8_9_prime) hfac

theorem npx13_1_2_3_4_5_6_8_prime : (23 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_4_5_6_8_val : factSum {1, 2, 3, 4, 5, 6, 8} = 41193 := by decide
theorem npx13_1_2_3_4_5_6_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 8}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8} := by
    rw [npx13_1_2_3_4_5_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_4_5_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx13_1_2_3_4_5_6_8_prime) hfac

theorem npx13_1_2_3_4_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_4_9_10_val : factSum {1, 2, 3, 4, 9, 10} = 3991713 := by decide
theorem npx13_1_2_3_4_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 9, 10} := by
    rw [npx13_1_2_3_4_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_4_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_3_4_9_10_prime) hfac

theorem npx13_1_2_3_5_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_5_7_8_9_10_val : factSum {1, 2, 3, 5, 7, 8, 9, 10} = 4037169 := by decide
theorem npx13_1_2_3_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 8, 9, 10} := by
    rw [npx13_1_2_3_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_3_5_7_8_9_10_prime) hfac

theorem npx13_1_2_3_5_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_5_8_10_val : factSum {1, 2, 3, 5, 8, 10} = 3669249 := by decide
theorem npx13_1_2_3_5_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 8, 10} := by
    rw [npx13_1_2_3_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_3_5_8_10_prime) hfac

theorem npx13_1_2_3_6_7_10_prime : (283 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_6_7_10_val : factSum {1, 2, 3, 6, 7, 10} = 3634569 := by decide
theorem npx13_1_2_3_6_7_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 10}) := by
  have hd : 283 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 10} ∧ ¬ 283 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 10} := by
    rw [npx13_1_2_3_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 283) (npx13_1_2_3_6_7_10_prime) hfac

theorem npx13_1_2_3_6_8_9_prime : (37 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_6_8_9_val : factSum {1, 2, 3, 6, 8, 9} = 403929 := by decide
theorem npx13_1_2_3_6_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 6, 8, 9}) := by
  have hd : 37 ^ 1 ∣ factSum {1, 2, 3, 6, 8, 9} ∧ ¬ 37 ^ 2 ∣ factSum {1, 2, 3, 6, 8, 9} := by
    rw [npx13_1_2_3_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx13_1_2_3_6_8_9_prime) hfac

theorem npx13_1_2_3_7_prime : (11 : ℕ).Prime := by norm_num
theorem npx13_1_2_3_7_val : factSum {1, 2, 3, 7} = 5049 := by decide
theorem npx13_1_2_3_7 : ¬ IsPowerful (factSum {1, 2, 3, 7}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 3, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 7} := by
    rw [npx13_1_2_3_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_3_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx13_1_2_3_7_prime) hfac

theorem npx13_1_2_4_5_6_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_4_5_6_8_9_10_val : factSum {1, 2, 4, 5, 6, 8, 9, 10} = 4032867 := by decide
theorem npx13_1_2_4_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 6, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 8, 9, 10} := by
    rw [npx13_1_2_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_4_5_6_8_9_10_prime) hfac

theorem npx13_1_2_4_5_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_4_5_7_10_val : factSum {1, 2, 4, 5, 7, 10} = 3633987 := by decide
theorem npx13_1_2_4_5_7_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 10} := by
    rw [npx13_1_2_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_4_5_7_10_prime) hfac

theorem npx13_1_2_4_5_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_4_5_8_9_val : factSum {1, 2, 4, 5, 8, 9} = 403347 := by decide
theorem npx13_1_2_4_5_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 5, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 8, 9} := by
    rw [npx13_1_2_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_4_5_8_9_prime) hfac

theorem npx13_1_2_4_6_prime : (83 : ℕ).Prime := by norm_num
theorem npx13_1_2_4_6_val : factSum {1, 2, 4, 6} = 747 := by decide
theorem npx13_1_2_4_6 : ¬ IsPowerful (factSum {1, 2, 4, 6}) := by
  have hd : 83 ^ 1 ∣ factSum {1, 2, 4, 6} ∧ ¬ 83 ^ 2 ∣ factSum {1, 2, 4, 6} := by
    rw [npx13_1_2_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 83) (npx13_1_2_4_6_prime) hfac

theorem npx13_1_2_4_6_7_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx13_1_2_4_6_7_9_val : factSum {1, 2, 4, 6, 7, 9} = 368667 := by decide
theorem npx13_1_2_4_6_7_9 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 9} := by
    rw [npx13_1_2_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx13_1_2_4_6_7_9_prime) hfac

theorem npx13_1_2_5_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_5_6_7_8_val : factSum {1, 2, 5, 6, 7, 8} = 46203 := by decide
theorem npx13_1_2_5_6_7_8 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 8} := by
    rw [npx13_1_2_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_5_6_7_8_prime) hfac

theorem npx13_1_2_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_7_9_10_val : factSum {1, 2, 7, 9, 10} = 3996723 := by decide
theorem npx13_1_2_7_9_10 : ¬ IsPowerful (factSum {1, 2, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 9, 10} := by
    rw [npx13_1_2_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_7_9_10_prime) hfac

theorem npx13_1_2_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_1_2_10_val : factSum {1, 2, 10} = 3628803 := by decide
theorem npx13_1_2_10 : ¬ IsPowerful (factSum {1, 2, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 10} := by
    rw [npx13_1_2_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_2_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_1_2_10_prime) hfac

theorem npx13_1_3_4_5_prime : (151 : ℕ).Prime := by norm_num
theorem npx13_1_3_4_5_val : factSum {1, 3, 4, 5} = 151 := by decide
theorem npx13_1_3_4_5 : ¬ IsPowerful (factSum {1, 3, 4, 5}) := by
  have hd : 151 ^ 1 ∣ factSum {1, 3, 4, 5} ∧ ¬ 151 ^ 2 ∣ factSum {1, 3, 4, 5} := by
    rw [npx13_1_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 151) (npx13_1_3_4_5_prime) hfac

theorem npx13_1_3_4_5_6_7_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx13_1_3_4_5_6_7_9_10_val : factSum {1, 3, 4, 5, 6, 7, 9, 10} = 3997591 := by decide
theorem npx13_1_3_4_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 7, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 9, 10} := by
    rw [npx13_1_3_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx13_1_3_4_5_6_7_9_10_prime) hfac

theorem npx13_1_3_4_5_6_10_prime : (3629671 : ℕ).Prime := by norm_num
theorem npx13_1_3_4_5_6_10_val : factSum {1, 3, 4, 5, 6, 10} = 3629671 := by decide
theorem npx13_1_3_4_5_6_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 10}) := by
  have hd : 3629671 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 10} ∧ ¬ 3629671 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 10} := by
    rw [npx13_1_3_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3629671) (npx13_1_3_4_5_6_10_prime) hfac

theorem npx13_1_3_4_5_7_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx13_1_3_4_5_7_9_val : factSum {1, 3, 4, 5, 7, 9} = 368071 := by decide
theorem npx13_1_3_4_5_7_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 9} := by
    rw [npx13_1_3_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx13_1_3_4_5_7_9_prime) hfac

theorem npx13_1_3_4_6_7_8_prime : (13 : ℕ).Prime := by norm_num
theorem npx13_1_3_4_6_7_8_val : factSum {1, 3, 4, 6, 7, 8} = 46111 := by decide
theorem npx13_1_3_4_6_7_8 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8} := by
    rw [npx13_1_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx13_1_3_4_6_7_8_prime) hfac

theorem npx13_1_3_6_9_10_prime : (3992407 : ℕ).Prime := by norm_num
theorem npx13_1_3_6_9_10_val : factSum {1, 3, 6, 9, 10} = 3992407 := by decide
theorem npx13_1_3_6_9_10 : ¬ IsPowerful (factSum {1, 3, 6, 9, 10}) := by
  have hd : 3992407 ^ 1 ∣ factSum {1, 3, 6, 9, 10} ∧ ¬ 3992407 ^ 2 ∣ factSum {1, 3, 6, 9, 10} := by
    rw [npx13_1_3_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3992407) (npx13_1_3_6_9_10_prime) hfac

theorem npx13_1_3_7_8_10_prime : (167 : ℕ).Prime := by norm_num
theorem npx13_1_3_7_8_10_val : factSum {1, 3, 7, 8, 10} = 3674167 := by decide
theorem npx13_1_3_7_8_10 : ¬ IsPowerful (factSum {1, 3, 7, 8, 10}) := by
  have hd : 167 ^ 1 ∣ factSum {1, 3, 7, 8, 10} ∧ ¬ 167 ^ 2 ∣ factSum {1, 3, 7, 8, 10} := by
    rw [npx13_1_3_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 167) (npx13_1_3_7_8_10_prime) hfac

theorem npx13_1_3_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx13_1_3_9_val : factSum {1, 3, 9} = 362887 := by decide
theorem npx13_1_3_9 : ¬ IsPowerful (factSum {1, 3, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 9} := by
    rw [npx13_1_3_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_3_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx13_1_3_9_prime) hfac

theorem npx13_1_4_5_9_10_prime : (159673 : ℕ).Prime := by norm_num
theorem npx13_1_4_5_9_10_val : factSum {1, 4, 5, 9, 10} = 3991825 := by decide
theorem npx13_1_4_5_9_10 : ¬ IsPowerful (factSum {1, 4, 5, 9, 10}) := by
  have hd : 159673 ^ 1 ∣ factSum {1, 4, 5, 9, 10} ∧ ¬ 159673 ^ 2 ∣ factSum {1, 4, 5, 9, 10} := by
    rw [npx13_1_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 159673) (npx13_1_4_5_9_10_prime) hfac

theorem npx13_1_4_6_7_8_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx13_1_4_6_7_8_9_10_val : factSum {1, 4, 6, 7, 8, 9, 10} = 4037785 := by decide
theorem npx13_1_4_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 4, 6, 7, 8, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 8, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 8, 9, 10} := by
    rw [npx13_1_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx13_1_4_6_7_8_9_10_prime) hfac

theorem npx13_1_4_6_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx13_1_4_6_8_10_val : factSum {1, 4, 6, 8, 10} = 3669865 := by decide
theorem npx13_1_4_6_8_10 : ¬ IsPowerful (factSum {1, 4, 6, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 6, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 8, 10} := by
    rw [npx13_1_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx13_1_4_6_8_10_prime) hfac

theorem npx13_1_4_7_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx13_1_4_7_8_9_val : factSum {1, 4, 7, 8, 9} = 408265 := by decide
theorem npx13_1_4_7_8_9 : ¬ IsPowerful (factSum {1, 4, 7, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 8, 9} := by
    rw [npx13_1_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx13_1_4_7_8_9_prime) hfac

theorem npx13_1_4_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx13_1_4_8_val : factSum {1, 4, 8} = 40345 := by decide
theorem npx13_1_4_8 : ¬ IsPowerful (factSum {1, 4, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 8} := by
    rw [npx13_1_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx13_1_4_8_prime) hfac

theorem npx13_1_5_6_7_10_prime : (19 : ℕ).Prime := by norm_num
theorem npx13_1_5_6_7_10_val : factSum {1, 5, 6, 7, 10} = 3634681 := by decide
theorem npx13_1_5_6_7_10 : ¬ IsPowerful (factSum {1, 5, 6, 7, 10}) := by
  have hd : 19 ^ 1 ∣ factSum {1, 5, 6, 7, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 5, 6, 7, 10} := by
    rw [npx13_1_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx13_1_5_6_7_10_prime) hfac

theorem npx13_1_5_6_8_9_prime : (11 : ℕ).Prime := by norm_num
theorem npx13_1_5_6_8_9_val : factSum {1, 5, 6, 8, 9} = 404041 := by decide
theorem npx13_1_5_6_8_9 : ¬ IsPowerful (factSum {1, 5, 6, 8, 9}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 5, 6, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 5, 6, 8, 9} := by
    rw [npx13_1_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx13_1_5_6_8_9_prime) hfac

theorem npx13_1_5_7_prime : (13 : ℕ).Prime := by norm_num
theorem npx13_1_5_7_val : factSum {1, 5, 7} = 5161 := by decide
theorem npx13_1_5_7 : ¬ IsPowerful (factSum {1, 5, 7}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 5, 7} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 7} := by
    rw [npx13_1_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_1_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx13_1_5_7_prime) hfac

theorem npx13_2_3_4_5_6_7_8_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx13_2_3_4_5_6_7_8_10_val : factSum {2, 3, 4, 5, 6, 7, 8, 10} = 3675032 := by decide
theorem npx13_2_3_4_5_6_7_8_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 8, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 10} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 10} := by
    rw [npx13_2_3_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx13_2_3_4_5_6_7_8_10_prime) hfac

theorem npx13_2_3_4_5_6_9_prime : (41 : ℕ).Prime := by norm_num
theorem npx13_2_3_4_5_6_9_val : factSum {2, 3, 4, 5, 6, 9} = 363752 := by decide
theorem npx13_2_3_4_5_6_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 9}) := by
  have hd : 41 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 9} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 9} := by
    rw [npx13_2_3_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx13_2_3_4_5_6_9_prime) hfac

theorem npx13_2_3_4_5_7_8_prime : (5689 : ℕ).Prime := by norm_num
theorem npx13_2_3_4_5_7_8_val : factSum {2, 3, 4, 5, 7, 8} = 45512 := by decide
theorem npx13_2_3_4_5_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 8}) := by
  have hd : 5689 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8} ∧ ¬ 5689 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8} := by
    rw [npx13_2_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5689) (npx13_2_3_4_5_7_8_prime) hfac

theorem npx13_2_3_5_9_10_prime : (31 : ℕ).Prime := by norm_num
theorem npx13_2_3_5_9_10_val : factSum {2, 3, 5, 9, 10} = 3991808 := by decide
theorem npx13_2_3_5_9_10 : ¬ IsPowerful (factSum {2, 3, 5, 9, 10}) := by
  have hd : 31 ^ 1 ∣ factSum {2, 3, 5, 9, 10} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 9, 10} := by
    rw [npx13_2_3_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 31) (npx13_2_3_5_9_10_prime) hfac

theorem npx13_2_3_6_7_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx13_2_3_6_7_8_9_10_val : factSum {2, 3, 6, 7, 8, 9, 10} = 4037768 := by decide
theorem npx13_2_3_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 3, 6, 7, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8, 9, 10} := by
    rw [npx13_2_3_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx13_2_3_6_7_8_9_10_prime) hfac

theorem npx13_2_3_6_8_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx13_2_3_6_8_10_val : factSum {2, 3, 6, 8, 10} = 3669848 := by decide
theorem npx13_2_3_6_8_10 : ¬ IsPowerful (factSum {2, 3, 6, 8, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8, 10} := by
    rw [npx13_2_3_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx13_2_3_6_8_10_prime) hfac

theorem npx13_2_3_7_8_9_prime : (51031 : ℕ).Prime := by norm_num
theorem npx13_2_3_7_8_9_val : factSum {2, 3, 7, 8, 9} = 408248 := by decide
theorem npx13_2_3_7_8_9 : ¬ IsPowerful (factSum {2, 3, 7, 8, 9}) := by
  have hd : 51031 ^ 1 ∣ factSum {2, 3, 7, 8, 9} ∧ ¬ 51031 ^ 2 ∣ factSum {2, 3, 7, 8, 9} := by
    rw [npx13_2_3_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_3_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 51031) (npx13_2_3_7_8_9_prime) hfac

theorem npx13_2_4_5_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_4_5_7_8_9_10_val : factSum {2, 4, 5, 7, 8, 9, 10} = 4037186 := by decide
theorem npx13_2_4_5_7_8_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 8, 9, 10} := by
    rw [npx13_2_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_4_5_7_8_9_10_prime) hfac

theorem npx13_2_4_5_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_4_5_8_10_val : factSum {2, 4, 5, 8, 10} = 3669266 := by decide
theorem npx13_2_4_5_8_10 : ¬ IsPowerful (factSum {2, 4, 5, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 8, 10} := by
    rw [npx13_2_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_4_5_8_10_prime) hfac

theorem npx13_2_4_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_4_6_7_10_val : factSum {2, 4, 6, 7, 10} = 3634586 := by decide
theorem npx13_2_4_6_7_10 : ¬ IsPowerful (factSum {2, 4, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 10} := by
    rw [npx13_2_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_4_6_7_10_prime) hfac

theorem npx13_2_4_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_4_6_8_9_val : factSum {2, 4, 6, 8, 9} = 403946 := by decide
theorem npx13_2_4_6_8_9 : ¬ IsPowerful (factSum {2, 4, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 8, 9} := by
    rw [npx13_2_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_4_6_8_9_prime) hfac

theorem npx13_2_4_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_4_7_val : factSum {2, 4, 7} = 5066 := by decide
theorem npx13_2_4_7 : ¬ IsPowerful (factSum {2, 4, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7} := by
    rw [npx13_2_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_4_7_prime) hfac

theorem npx13_2_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_5_6_val : factSum {2, 5, 6} = 842 := by decide
theorem npx13_2_5_6 : ¬ IsPowerful (factSum {2, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6} := by
    rw [npx13_2_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_5_6_prime) hfac

theorem npx13_2_5_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_5_6_7_9_val : factSum {2, 5, 6, 7, 9} = 368762 := by decide
theorem npx13_2_5_6_7_9 : ¬ IsPowerful (factSum {2, 5, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 9} := by
    rw [npx13_2_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_5_6_7_9_prime) hfac

theorem npx13_2_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_2_8_9_10_val : factSum {2, 8, 9, 10} = 4032002 := by decide
theorem npx13_2_8_9_10 : ¬ IsPowerful (factSum {2, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 8, 9, 10} := by
    rw [npx13_2_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_2_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_2_8_9_10_prime) hfac

theorem npx13_3_4_5_6_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_4_5_6_8_9_10_val : factSum {3, 4, 5, 6, 8, 9, 10} = 4032870 := by decide
theorem npx13_3_4_5_6_8_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 6, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 8, 9, 10} := by
    rw [npx13_3_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_4_5_6_8_9_10_prime) hfac

theorem npx13_3_4_5_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_4_5_7_10_val : factSum {3, 4, 5, 7, 10} = 3633990 := by decide
theorem npx13_3_4_5_7_10 : ¬ IsPowerful (factSum {3, 4, 5, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 10} := by
    rw [npx13_3_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_4_5_7_10_prime) hfac

theorem npx13_3_4_5_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_4_5_8_9_val : factSum {3, 4, 5, 8, 9} = 403350 := by decide
theorem npx13_3_4_5_8_9 : ¬ IsPowerful (factSum {3, 4, 5, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 8, 9} := by
    rw [npx13_3_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_4_5_8_9_prime) hfac

theorem npx13_3_4_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_4_6_val : factSum {3, 4, 6} = 750 := by decide
theorem npx13_3_4_6 : ¬ IsPowerful (factSum {3, 4, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6} := by
    rw [npx13_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_4_6_prime) hfac

theorem npx13_3_4_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_4_6_7_9_val : factSum {3, 4, 6, 7, 9} = 368670 := by decide
theorem npx13_3_4_6_7_9 : ¬ IsPowerful (factSum {3, 4, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 9} := by
    rw [npx13_3_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_4_6_7_9_prime) hfac

theorem npx13_3_5_6_7_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_5_6_7_8_val : factSum {3, 5, 6, 7, 8} = 46206 := by decide
theorem npx13_3_5_6_7_8 : ¬ IsPowerful (factSum {3, 5, 6, 7, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 8} := by
    rw [npx13_3_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_5_6_7_8_prime) hfac

theorem npx13_3_7_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_7_9_10_val : factSum {3, 7, 9, 10} = 3996726 := by decide
theorem npx13_3_7_9_10 : ¬ IsPowerful (factSum {3, 7, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 7, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 9, 10} := by
    rw [npx13_3_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_7_9_10_prime) hfac

theorem npx13_3_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx13_3_10_val : factSum {3, 10} = 3628806 := by decide
theorem npx13_3_10 : ¬ IsPowerful (factSum {3, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 10} := by
    rw [npx13_3_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_3_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx13_3_10_prime) hfac

theorem npx13_4_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_4_6_9_10_val : factSum {4, 6, 9, 10} = 3992424 := by decide
theorem npx13_4_6_9_10 : ¬ IsPowerful (factSum {4, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 9, 10} := by
    rw [npx13_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_4_6_9_10_prime) hfac

theorem npx13_4_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_4_7_8_10_val : factSum {4, 7, 8, 10} = 3674184 := by decide
theorem npx13_4_7_8_10 : ¬ IsPowerful (factSum {4, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 8, 10} := by
    rw [npx13_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_4_7_8_10_prime) hfac

theorem npx13_4_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_4_9_val : factSum {4, 9} = 362904 := by decide
theorem npx13_4_9 : ¬ IsPowerful (factSum {4, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 9} ∧ ¬ 3 ^ 2 ∣ factSum {4, 9} := by
    rw [npx13_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_4_9_prime) hfac

theorem npx13_5_6_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_5_6_7_8_9_10_val : factSum {5, 6, 7, 8, 9, 10} = 4037880 := by decide
theorem npx13_5_6_7_8_9_10 : ¬ IsPowerful (factSum {5, 6, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 8, 9, 10} := by
    rw [npx13_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_5_6_7_8_9_10_prime) hfac

theorem npx13_5_6_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_5_6_8_10_val : factSum {5, 6, 8, 10} = 3669960 := by decide
theorem npx13_5_6_8_10 : ¬ IsPowerful (factSum {5, 6, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 8, 10} := by
    rw [npx13_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_5_6_8_10_prime) hfac

theorem npx13_5_7_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_5_7_8_9_val : factSum {5, 7, 8, 9} = 408360 := by decide
theorem npx13_5_7_8_9 : ¬ IsPowerful (factSum {5, 7, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 8, 9} := by
    rw [npx13_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_5_7_8_9_prime) hfac

theorem npx13_5_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx13_5_8_val : factSum {5, 8} = 40440 := by decide
theorem npx13_5_8 : ¬ IsPowerful (factSum {5, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 8} := by
    rw [npx13_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx13_5_8_prime) hfac

theorem npx13_6_7_prime : (5 : ℕ).Prime := by norm_num
theorem npx13_6_7_val : factSum {6, 7} = 5760 := by decide
theorem npx13_6_7 : ¬ IsPowerful (factSum {6, 7}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7} := by
    rw [npx13_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx13_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx13_6_7_prime) hfac

/-- Shard 13: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_13_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 13)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_13 := by
  decide

/-- Every member of `excluded10_13` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_13 :
    ∀ S ∈ excluded10_13, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_13, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx13_1_2_3_4_5_6_7_8_9
  · subst h; exact npx13_1_2_3_4_5_6_8
  · subst h; exact npx13_1_2_3_4_9_10
  · subst h; exact npx13_1_2_3_5_7_8_9_10
  · subst h; exact npx13_1_2_3_5_8_10
  · subst h; exact npx13_1_2_3_6_7_10
  · subst h; exact npx13_1_2_3_6_8_9
  · subst h; exact npx13_1_2_3_7
  · subst h; exact npx13_1_2_4_5_6_8_9_10
  · subst h; exact npx13_1_2_4_5_7_10
  · subst h; exact npx13_1_2_4_5_8_9
  · subst h; exact npx13_1_2_4_6
  · subst h; exact npx13_1_2_4_6_7_9
  · subst h; exact npx13_1_2_5_6_7_8
  · subst h; exact npx13_1_2_7_9_10
  · subst h; exact npx13_1_2_10
  · subst h; exact npx13_1_3_4_5
  · subst h; exact npx13_1_3_4_5_6_7_9_10
  · subst h; exact npx13_1_3_4_5_6_10
  · subst h; exact npx13_1_3_4_5_7_9
  · subst h; exact npx13_1_3_4_6_7_8
  · subst h; exact npx13_1_3_6_9_10
  · subst h; exact npx13_1_3_7_8_10
  · subst h; exact npx13_1_3_9
  · subst h; exact npx13_1_4_5_9_10
  · subst h; exact npx13_1_4_6_7_8_9_10
  · subst h; exact npx13_1_4_6_8_10
  · subst h; exact npx13_1_4_7_8_9
  · subst h; exact npx13_1_4_8
  · subst h; exact npx13_1_5_6_7_10
  · subst h; exact npx13_1_5_6_8_9
  · subst h; exact npx13_1_5_7
  · subst h; exact npx13_2_3_4_5_6_7_8_10
  · subst h; exact npx13_2_3_4_5_6_9
  · subst h; exact npx13_2_3_4_5_7_8
  · subst h; exact npx13_2_3_5_9_10
  · subst h; exact npx13_2_3_6_7_8_9_10
  · subst h; exact npx13_2_3_6_8_10
  · subst h; exact npx13_2_3_7_8_9
  · subst h; exact npx13_2_4_5_7_8_9_10
  · subst h; exact npx13_2_4_5_8_10
  · subst h; exact npx13_2_4_6_7_10
  · subst h; exact npx13_2_4_6_8_9
  · subst h; exact npx13_2_4_7
  · subst h; exact npx13_2_5_6
  · subst h; exact npx13_2_5_6_7_9
  · subst h; exact npx13_2_8_9_10
  · subst h; exact npx13_3_4_5_6_8_9_10
  · subst h; exact npx13_3_4_5_7_10
  · subst h; exact npx13_3_4_5_8_9
  · subst h; exact npx13_3_4_6
  · subst h; exact npx13_3_4_6_7_9
  · subst h; exact npx13_3_5_6_7_8
  · subst h; exact npx13_3_7_9_10
  · subst h; exact npx13_3_10
  · subst h; exact npx13_4_6_9_10
  · subst h; exact npx13_4_7_8_10
  · subst h; exact npx13_4_9
  · subst h; exact npx13_5_6_7_8_9_10
  · subst h; exact npx13_5_6_8_10
  · subst h; exact npx13_5_7_8_9
  · subst h; exact npx13_5_8
  · subst h; exact npx13_6_7

/-- Shard 13: powerfulness forces membership in the twenty-three. -/
theorem shard_13 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 13)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_13_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_13 S hex)

/-! ## Shard 14: `S.sum % 16 = 14` -/

/-- The excluded members of shard 14. -/
def excluded10_14 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5, 6, 7, 8, 10},
   {1, 2, 3, 4, 5, 6, 9},
   {1, 2, 3, 4, 5, 7, 8},
   {1, 2, 3, 5, 9, 10},
   {1, 2, 3, 6, 7, 8, 9, 10},
   {1, 2, 3, 6, 8, 10},
   {1, 2, 3, 7, 8, 9},
   {1, 2, 3, 8},
   {1, 2, 4, 5, 7, 8, 9, 10},
   {1, 2, 4, 5, 8, 10},
   {1, 2, 4, 6, 7, 10},
   {1, 2, 4, 6, 8, 9},
   {1, 2, 4, 7},
   {1, 2, 5, 6},
   {1, 2, 5, 6, 7, 9},
   {1, 2, 8, 9, 10},
   {1, 3, 4, 5, 6, 8, 9, 10},
   {1, 3, 4, 5, 7, 10},
   {1, 3, 4, 5, 8, 9},
   {1, 3, 4, 6},
   {1, 3, 4, 6, 7, 9},
   {1, 3, 5, 6, 7, 8},
   {1, 3, 7, 9, 10},
   {1, 3, 10},
   {1, 4, 6, 9, 10},
   {1, 4, 7, 8, 10},
   {1, 4, 9},
   {1, 5, 6, 7, 8, 9, 10},
   {1, 5, 6, 8, 10},
   {1, 5, 7, 8, 9},
   {1, 5, 8},
   {1, 6, 7},
   {2, 3, 4, 5},
   {2, 3, 4, 5, 6, 7, 9, 10},
   {2, 3, 4, 5, 6, 10},
   {2, 3, 4, 5, 7, 9},
   {2, 3, 4, 6, 7, 8},
   {2, 3, 6, 9, 10},
   {2, 3, 7, 8, 10},
   {2, 3, 9},
   {2, 4, 5, 9, 10},
   {2, 4, 6, 7, 8, 9, 10},
   {2, 4, 6, 8, 10},
   {2, 4, 7, 8, 9},
   {2, 4, 8},
   {2, 5, 6, 7, 10},
   {2, 5, 6, 8, 9},
   {2, 5, 7},
   {3, 4, 5, 7, 8, 9, 10},
   {3, 4, 5, 8, 10},
   {3, 4, 6, 7, 10},
   {3, 4, 6, 8, 9},
   {3, 4, 7},
   {3, 5, 6},
   {3, 5, 6, 7, 9},
   {3, 8, 9, 10},
   {4, 5, 6, 7, 8},
   {4, 7, 9, 10},
   {4, 10},
   {5, 6, 9, 10},
   {5, 7, 8, 10},
   {5, 9},
   {6, 7, 8, 9},
   {6, 8}}

theorem npx14_1_2_3_4_5_6_7_8_10_prime : (408337 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_4_5_6_7_8_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 8, 10} = 3675033 := by decide
theorem npx14_1_2_3_4_5_6_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 8, 10}) := by
  have hd : 408337 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 10} ∧ ¬ 408337 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 10} := by
    rw [npx14_1_2_3_4_5_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_4_5_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 408337) (npx14_1_2_3_4_5_6_7_8_10_prime) hfac

theorem npx14_1_2_3_4_5_6_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_4_5_6_9_val : factSum {1, 2, 3, 4, 5, 6, 9} = 363753 := by decide
theorem npx14_1_2_3_4_5_6_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 9} := by
    rw [npx14_1_2_3_4_5_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_4_5_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx14_1_2_3_4_5_6_9_prime) hfac

theorem npx14_1_2_3_4_5_7_8_prime : (13 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_4_5_7_8_val : factSum {1, 2, 3, 4, 5, 7, 8} = 45513 := by decide
theorem npx14_1_2_3_4_5_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 8}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8} := by
    rw [npx14_1_2_3_4_5_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_4_5_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx14_1_2_3_4_5_7_8_prime) hfac

theorem npx14_1_2_3_5_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_5_9_10_val : factSum {1, 2, 3, 5, 9, 10} = 3991809 := by decide
theorem npx14_1_2_3_5_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 5, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 9, 10} := by
    rw [npx14_1_2_3_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_1_2_3_5_9_10_prime) hfac

theorem npx14_1_2_3_6_7_8_9_10_prime : (79 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_6_7_8_9_10_val : factSum {1, 2, 3, 6, 7, 8, 9, 10} = 4037769 := by decide
theorem npx14_1_2_3_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 7, 8, 9, 10}) := by
  have hd : 79 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8, 9, 10} ∧ ¬ 79 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8, 9, 10} := by
    rw [npx14_1_2_3_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 79) (npx14_1_2_3_6_7_8_9_10_prime) hfac

theorem npx14_1_2_3_6_8_10_prime : (173 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_6_8_10_val : factSum {1, 2, 3, 6, 8, 10} = 3669849 := by decide
theorem npx14_1_2_3_6_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 8, 10}) := by
  have hd : 173 ^ 1 ∣ factSum {1, 2, 3, 6, 8, 10} ∧ ¬ 173 ^ 2 ∣ factSum {1, 2, 3, 6, 8, 10} := by
    rw [npx14_1_2_3_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 173) (npx14_1_2_3_6_8_10_prime) hfac

theorem npx14_1_2_3_7_8_9_prime : (45361 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_7_8_9_val : factSum {1, 2, 3, 7, 8, 9} = 408249 := by decide
theorem npx14_1_2_3_7_8_9 : ¬ IsPowerful (factSum {1, 2, 3, 7, 8, 9}) := by
  have hd : 45361 ^ 1 ∣ factSum {1, 2, 3, 7, 8, 9} ∧ ¬ 45361 ^ 2 ∣ factSum {1, 2, 3, 7, 8, 9} := by
    rw [npx14_1_2_3_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45361) (npx14_1_2_3_7_8_9_prime) hfac

theorem npx14_1_2_3_8_prime : (4481 : ℕ).Prime := by norm_num
theorem npx14_1_2_3_8_val : factSum {1, 2, 3, 8} = 40329 := by decide
theorem npx14_1_2_3_8 : ¬ IsPowerful (factSum {1, 2, 3, 8}) := by
  have hd : 4481 ^ 1 ∣ factSum {1, 2, 3, 8} ∧ ¬ 4481 ^ 2 ∣ factSum {1, 2, 3, 8} := by
    rw [npx14_1_2_3_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_3_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4481) (npx14_1_2_3_8_prime) hfac

theorem npx14_1_2_4_5_7_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_1_2_4_5_7_8_9_10_val : factSum {1, 2, 4, 5, 7, 8, 9, 10} = 4037187 := by decide
theorem npx14_1_2_4_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 7, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 8, 9, 10} := by
    rw [npx14_1_2_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_1_2_4_5_7_8_9_10_prime) hfac

theorem npx14_1_2_4_5_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_1_2_4_5_8_10_val : factSum {1, 2, 4, 5, 8, 10} = 3669267 := by decide
theorem npx14_1_2_4_5_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 8, 10} := by
    rw [npx14_1_2_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_1_2_4_5_8_10_prime) hfac

theorem npx14_1_2_4_6_7_10_prime : (11 : ℕ).Prime := by norm_num
theorem npx14_1_2_4_6_7_10_val : factSum {1, 2, 4, 6, 7, 10} = 3634587 := by decide
theorem npx14_1_2_4_6_7_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 10}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 10} := by
    rw [npx14_1_2_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx14_1_2_4_6_7_10_prime) hfac

theorem npx14_1_2_4_6_8_9_prime : (4987 : ℕ).Prime := by norm_num
theorem npx14_1_2_4_6_8_9_val : factSum {1, 2, 4, 6, 8, 9} = 403947 := by decide
theorem npx14_1_2_4_6_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 6, 8, 9}) := by
  have hd : 4987 ^ 1 ∣ factSum {1, 2, 4, 6, 8, 9} ∧ ¬ 4987 ^ 2 ∣ factSum {1, 2, 4, 6, 8, 9} := by
    rw [npx14_1_2_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4987) (npx14_1_2_4_6_8_9_prime) hfac

theorem npx14_1_2_4_7_prime : (563 : ℕ).Prime := by norm_num
theorem npx14_1_2_4_7_val : factSum {1, 2, 4, 7} = 5067 := by decide
theorem npx14_1_2_4_7 : ¬ IsPowerful (factSum {1, 2, 4, 7}) := by
  have hd : 563 ^ 1 ∣ factSum {1, 2, 4, 7} ∧ ¬ 563 ^ 2 ∣ factSum {1, 2, 4, 7} := by
    rw [npx14_1_2_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 563) (npx14_1_2_4_7_prime) hfac

theorem npx14_1_2_5_6_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_1_2_5_6_val : factSum {1, 2, 5, 6} = 843 := by decide
theorem npx14_1_2_5_6 : ¬ IsPowerful (factSum {1, 2, 5, 6}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6} := by
    rw [npx14_1_2_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_1_2_5_6_prime) hfac

theorem npx14_1_2_5_6_7_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_1_2_5_6_7_9_val : factSum {1, 2, 5, 6, 7, 9} = 368763 := by decide
theorem npx14_1_2_5_6_7_9 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 9} := by
    rw [npx14_1_2_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_1_2_5_6_7_9_prime) hfac

theorem npx14_1_2_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_1_2_8_9_10_val : factSum {1, 2, 8, 9, 10} = 4032003 := by decide
theorem npx14_1_2_8_9_10 : ¬ IsPowerful (factSum {1, 2, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 8, 9, 10} := by
    rw [npx14_1_2_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_2_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_1_2_8_9_10_prime) hfac

theorem npx14_1_3_4_5_6_8_9_10_prime : (71 : ℕ).Prime := by norm_num
theorem npx14_1_3_4_5_6_8_9_10_val : factSum {1, 3, 4, 5, 6, 8, 9, 10} = 4032871 := by decide
theorem npx14_1_3_4_5_6_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 6, 8, 9, 10}) := by
  have hd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8, 9, 10} := by
    rw [npx14_1_3_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 71) (npx14_1_3_4_5_6_8_9_10_prime) hfac

theorem npx14_1_3_4_5_7_10_prime : (3633991 : ℕ).Prime := by norm_num
theorem npx14_1_3_4_5_7_10_val : factSum {1, 3, 4, 5, 7, 10} = 3633991 := by decide
theorem npx14_1_3_4_5_7_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 10}) := by
  have hd : 3633991 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 10} ∧ ¬ 3633991 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 10} := by
    rw [npx14_1_3_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3633991) (npx14_1_3_4_5_7_10_prime) hfac

theorem npx14_1_3_4_5_8_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx14_1_3_4_5_8_9_val : factSum {1, 3, 4, 5, 8, 9} = 403351 := by decide
theorem npx14_1_3_4_5_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 5, 8, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 8, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 8, 9} := by
    rw [npx14_1_3_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx14_1_3_4_5_8_9_prime) hfac

theorem npx14_1_3_4_6_prime : (751 : ℕ).Prime := by norm_num
theorem npx14_1_3_4_6_val : factSum {1, 3, 4, 6} = 751 := by decide
theorem npx14_1_3_4_6 : ¬ IsPowerful (factSum {1, 3, 4, 6}) := by
  have hd : 751 ^ 1 ∣ factSum {1, 3, 4, 6} ∧ ¬ 751 ^ 2 ∣ factSum {1, 3, 4, 6} := by
    rw [npx14_1_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 751) (npx14_1_3_4_6_prime) hfac

theorem npx14_1_3_4_6_7_9_prime : (317 : ℕ).Prime := by norm_num
theorem npx14_1_3_4_6_7_9_val : factSum {1, 3, 4, 6, 7, 9} = 368671 := by decide
theorem npx14_1_3_4_6_7_9 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 9}) := by
  have hd : 317 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 9} ∧ ¬ 317 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 9} := by
    rw [npx14_1_3_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 317) (npx14_1_3_4_6_7_9_prime) hfac

theorem npx14_1_3_5_6_7_8_prime : (23 : ℕ).Prime := by norm_num
theorem npx14_1_3_5_6_7_8_val : factSum {1, 3, 5, 6, 7, 8} = 46207 := by decide
theorem npx14_1_3_5_6_7_8 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 8}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8} := by
    rw [npx14_1_3_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx14_1_3_5_6_7_8_prime) hfac

theorem npx14_1_3_7_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx14_1_3_7_9_10_val : factSum {1, 3, 7, 9, 10} = 3996727 := by decide
theorem npx14_1_3_7_9_10 : ¬ IsPowerful (factSum {1, 3, 7, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 7, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 9, 10} := by
    rw [npx14_1_3_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx14_1_3_7_9_10_prime) hfac

theorem npx14_1_3_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx14_1_3_10_val : factSum {1, 3, 10} = 3628807 := by decide
theorem npx14_1_3_10 : ¬ IsPowerful (factSum {1, 3, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 10} := by
    rw [npx14_1_3_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_3_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx14_1_3_10_prime) hfac

theorem npx14_1_4_6_9_10_prime : (159697 : ℕ).Prime := by norm_num
theorem npx14_1_4_6_9_10_val : factSum {1, 4, 6, 9, 10} = 3992425 := by decide
theorem npx14_1_4_6_9_10 : ¬ IsPowerful (factSum {1, 4, 6, 9, 10}) := by
  have hd : 159697 ^ 1 ∣ factSum {1, 4, 6, 9, 10} ∧ ¬ 159697 ^ 2 ∣ factSum {1, 4, 6, 9, 10} := by
    rw [npx14_1_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 159697) (npx14_1_4_6_9_10_prime) hfac

theorem npx14_1_4_7_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx14_1_4_7_8_10_val : factSum {1, 4, 7, 8, 10} = 3674185 := by decide
theorem npx14_1_4_7_8_10 : ¬ IsPowerful (factSum {1, 4, 7, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 8, 10} := by
    rw [npx14_1_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx14_1_4_7_8_10_prime) hfac

theorem npx14_1_4_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx14_1_4_9_val : factSum {1, 4, 9} = 362905 := by decide
theorem npx14_1_4_9 : ¬ IsPowerful (factSum {1, 4, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 9} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 9} := by
    rw [npx14_1_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx14_1_4_9_prime) hfac

theorem npx14_1_5_6_7_8_9_10_prime : (4037881 : ℕ).Prime := by norm_num
theorem npx14_1_5_6_7_8_9_10_val : factSum {1, 5, 6, 7, 8, 9, 10} = 4037881 := by decide
theorem npx14_1_5_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 5, 6, 7, 8, 9, 10}) := by
  have hd : 4037881 ^ 1 ∣ factSum {1, 5, 6, 7, 8, 9, 10} ∧ ¬ 4037881 ^ 2 ∣ factSum {1, 5, 6, 7, 8, 9, 10} := by
    rw [npx14_1_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4037881) (npx14_1_5_6_7_8_9_10_prime) hfac

theorem npx14_1_5_6_8_10_prime : (3669961 : ℕ).Prime := by norm_num
theorem npx14_1_5_6_8_10_val : factSum {1, 5, 6, 8, 10} = 3669961 := by decide
theorem npx14_1_5_6_8_10 : ¬ IsPowerful (factSum {1, 5, 6, 8, 10}) := by
  have hd : 3669961 ^ 1 ∣ factSum {1, 5, 6, 8, 10} ∧ ¬ 3669961 ^ 2 ∣ factSum {1, 5, 6, 8, 10} := by
    rw [npx14_1_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3669961) (npx14_1_5_6_8_10_prime) hfac

theorem npx14_1_5_7_8_9_prime : (408361 : ℕ).Prime := by norm_num
theorem npx14_1_5_7_8_9_val : factSum {1, 5, 7, 8, 9} = 408361 := by decide
theorem npx14_1_5_7_8_9 : ¬ IsPowerful (factSum {1, 5, 7, 8, 9}) := by
  have hd : 408361 ^ 1 ∣ factSum {1, 5, 7, 8, 9} ∧ ¬ 408361 ^ 2 ∣ factSum {1, 5, 7, 8, 9} := by
    rw [npx14_1_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 408361) (npx14_1_5_7_8_9_prime) hfac

theorem npx14_1_5_8_prime : (37 : ℕ).Prime := by norm_num
theorem npx14_1_5_8_val : factSum {1, 5, 8} = 40441 := by decide
theorem npx14_1_5_8 : ¬ IsPowerful (factSum {1, 5, 8}) := by
  have hd : 37 ^ 1 ∣ factSum {1, 5, 8} ∧ ¬ 37 ^ 2 ∣ factSum {1, 5, 8} := by
    rw [npx14_1_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx14_1_5_8_prime) hfac

theorem npx14_1_6_7_prime : (7 : ℕ).Prime := by norm_num
theorem npx14_1_6_7_val : factSum {1, 6, 7} = 5761 := by decide
theorem npx14_1_6_7 : ¬ IsPowerful (factSum {1, 6, 7}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7} := by
    rw [npx14_1_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_1_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx14_1_6_7_prime) hfac

theorem npx14_2_3_4_5_prime : (19 : ℕ).Prime := by norm_num
theorem npx14_2_3_4_5_val : factSum {2, 3, 4, 5} = 152 := by decide
theorem npx14_2_3_4_5 : ¬ IsPowerful (factSum {2, 3, 4, 5}) := by
  have hd : 19 ^ 1 ∣ factSum {2, 3, 4, 5} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5} := by
    rw [npx14_2_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 19) (npx14_2_3_4_5_prime) hfac

theorem npx14_2_3_4_5_6_7_9_10_prime : (29 : ℕ).Prime := by norm_num
theorem npx14_2_3_4_5_6_7_9_10_val : factSum {2, 3, 4, 5, 6, 7, 9, 10} = 3997592 := by decide
theorem npx14_2_3_4_5_6_7_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 7, 9, 10}) := by
  have hd : 29 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 9, 10} ∧ ¬ 29 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 9, 10} := by
    rw [npx14_2_3_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 29) (npx14_2_3_4_5_6_7_9_10_prime) hfac

theorem npx14_2_3_4_5_6_10_prime : (453709 : ℕ).Prime := by norm_num
theorem npx14_2_3_4_5_6_10_val : factSum {2, 3, 4, 5, 6, 10} = 3629672 := by decide
theorem npx14_2_3_4_5_6_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 10}) := by
  have hd : 453709 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 10} ∧ ¬ 453709 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 10} := by
    rw [npx14_2_3_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 453709) (npx14_2_3_4_5_6_10_prime) hfac

theorem npx14_2_3_4_5_7_9_prime : (139 : ℕ).Prime := by norm_num
theorem npx14_2_3_4_5_7_9_val : factSum {2, 3, 4, 5, 7, 9} = 368072 := by decide
theorem npx14_2_3_4_5_7_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 9}) := by
  have hd : 139 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 9} ∧ ¬ 139 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 9} := by
    rw [npx14_2_3_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 139) (npx14_2_3_4_5_7_9_prime) hfac

theorem npx14_2_3_4_6_7_8_prime : (11 : ℕ).Prime := by norm_num
theorem npx14_2_3_4_6_7_8_val : factSum {2, 3, 4, 6, 7, 8} = 46112 := by decide
theorem npx14_2_3_4_6_7_8 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 8}) := by
  have hd : 11 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8} := by
    rw [npx14_2_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx14_2_3_4_6_7_8_prime) hfac

theorem npx14_2_3_6_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx14_2_3_6_9_10_val : factSum {2, 3, 6, 9, 10} = 3992408 := by decide
theorem npx14_2_3_6_9_10 : ¬ IsPowerful (factSum {2, 3, 6, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {2, 3, 6, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 9, 10} := by
    rw [npx14_2_3_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx14_2_3_6_9_10_prime) hfac

theorem npx14_2_3_7_8_10_prime : (459271 : ℕ).Prime := by norm_num
theorem npx14_2_3_7_8_10_val : factSum {2, 3, 7, 8, 10} = 3674168 := by decide
theorem npx14_2_3_7_8_10 : ¬ IsPowerful (factSum {2, 3, 7, 8, 10}) := by
  have hd : 459271 ^ 1 ∣ factSum {2, 3, 7, 8, 10} ∧ ¬ 459271 ^ 2 ∣ factSum {2, 3, 7, 8, 10} := by
    rw [npx14_2_3_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 459271) (npx14_2_3_7_8_10_prime) hfac

theorem npx14_2_3_9_prime : (45361 : ℕ).Prime := by norm_num
theorem npx14_2_3_9_val : factSum {2, 3, 9} = 362888 := by decide
theorem npx14_2_3_9 : ¬ IsPowerful (factSum {2, 3, 9}) := by
  have hd : 45361 ^ 1 ∣ factSum {2, 3, 9} ∧ ¬ 45361 ^ 2 ∣ factSum {2, 3, 9} := by
    rw [npx14_2_3_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_3_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45361) (npx14_2_3_9_prime) hfac

theorem npx14_2_4_5_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_4_5_9_10_val : factSum {2, 4, 5, 9, 10} = 3991826 := by decide
theorem npx14_2_4_5_9_10 : ¬ IsPowerful (factSum {2, 4, 5, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 5, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 9, 10} := by
    rw [npx14_2_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_4_5_9_10_prime) hfac

theorem npx14_2_4_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_4_6_7_8_9_10_val : factSum {2, 4, 6, 7, 8, 9, 10} = 4037786 := by decide
theorem npx14_2_4_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 4, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 8, 9, 10} := by
    rw [npx14_2_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_4_6_7_8_9_10_prime) hfac

theorem npx14_2_4_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_4_6_8_10_val : factSum {2, 4, 6, 8, 10} = 3669866 := by decide
theorem npx14_2_4_6_8_10 : ¬ IsPowerful (factSum {2, 4, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 8, 10} := by
    rw [npx14_2_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_4_6_8_10_prime) hfac

theorem npx14_2_4_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_4_7_8_9_val : factSum {2, 4, 7, 8, 9} = 408266 := by decide
theorem npx14_2_4_7_8_9 : ¬ IsPowerful (factSum {2, 4, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 8, 9} := by
    rw [npx14_2_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_4_7_8_9_prime) hfac

theorem npx14_2_4_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_4_8_val : factSum {2, 4, 8} = 40346 := by decide
theorem npx14_2_4_8 : ¬ IsPowerful (factSum {2, 4, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 8} := by
    rw [npx14_2_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_4_8_prime) hfac

theorem npx14_2_5_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_5_6_7_10_val : factSum {2, 5, 6, 7, 10} = 3634682 := by decide
theorem npx14_2_5_6_7_10 : ¬ IsPowerful (factSum {2, 5, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 10} := by
    rw [npx14_2_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_5_6_7_10_prime) hfac

theorem npx14_2_5_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_5_6_8_9_val : factSum {2, 5, 6, 8, 9} = 404042 := by decide
theorem npx14_2_5_6_8_9 : ¬ IsPowerful (factSum {2, 5, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 8, 9} := by
    rw [npx14_2_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_5_6_8_9_prime) hfac

theorem npx14_2_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_2_5_7_val : factSum {2, 5, 7} = 5162 := by decide
theorem npx14_2_5_7 : ¬ IsPowerful (factSum {2, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7} := by
    rw [npx14_2_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_2_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_2_5_7_prime) hfac

theorem npx14_3_4_5_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_4_5_7_8_9_10_val : factSum {3, 4, 5, 7, 8, 9, 10} = 4037190 := by decide
theorem npx14_3_4_5_7_8_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 8, 9, 10} := by
    rw [npx14_3_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_4_5_7_8_9_10_prime) hfac

theorem npx14_3_4_5_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_4_5_8_10_val : factSum {3, 4, 5, 8, 10} = 3669270 := by decide
theorem npx14_3_4_5_8_10 : ¬ IsPowerful (factSum {3, 4, 5, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 8, 10} := by
    rw [npx14_3_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_4_5_8_10_prime) hfac

theorem npx14_3_4_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_4_6_7_10_val : factSum {3, 4, 6, 7, 10} = 3634590 := by decide
theorem npx14_3_4_6_7_10 : ¬ IsPowerful (factSum {3, 4, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 10} := by
    rw [npx14_3_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_4_6_7_10_prime) hfac

theorem npx14_3_4_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_4_6_8_9_val : factSum {3, 4, 6, 8, 9} = 403950 := by decide
theorem npx14_3_4_6_8_9 : ¬ IsPowerful (factSum {3, 4, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 8, 9} := by
    rw [npx14_3_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_4_6_8_9_prime) hfac

theorem npx14_3_4_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_4_7_val : factSum {3, 4, 7} = 5070 := by decide
theorem npx14_3_4_7 : ¬ IsPowerful (factSum {3, 4, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7} := by
    rw [npx14_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_4_7_prime) hfac

theorem npx14_3_5_6_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_5_6_val : factSum {3, 5, 6} = 846 := by decide
theorem npx14_3_5_6 : ¬ IsPowerful (factSum {3, 5, 6}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6} := by
    rw [npx14_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_5_6_prime) hfac

theorem npx14_3_5_6_7_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_5_6_7_9_val : factSum {3, 5, 6, 7, 9} = 368766 := by decide
theorem npx14_3_5_6_7_9 : ¬ IsPowerful (factSum {3, 5, 6, 7, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 9} := by
    rw [npx14_3_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_5_6_7_9_prime) hfac

theorem npx14_3_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx14_3_8_9_10_val : factSum {3, 8, 9, 10} = 4032006 := by decide
theorem npx14_3_8_9_10 : ¬ IsPowerful (factSum {3, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 8, 9, 10} := by
    rw [npx14_3_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_3_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx14_3_8_9_10_prime) hfac

theorem npx14_4_5_6_7_8_prime : (107 : ℕ).Prime := by norm_num
theorem npx14_4_5_6_7_8_val : factSum {4, 5, 6, 7, 8} = 46224 := by decide
theorem npx14_4_5_6_7_8 : ¬ IsPowerful (factSum {4, 5, 6, 7, 8}) := by
  have hd : 107 ^ 1 ∣ factSum {4, 5, 6, 7, 8} ∧ ¬ 107 ^ 2 ∣ factSum {4, 5, 6, 7, 8} := by
    rw [npx14_4_5_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_4_5_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 107) (npx14_4_5_6_7_8_prime) hfac

theorem npx14_4_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_4_7_9_10_val : factSum {4, 7, 9, 10} = 3996744 := by decide
theorem npx14_4_7_9_10 : ¬ IsPowerful (factSum {4, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 9, 10} := by
    rw [npx14_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_4_7_9_10_prime) hfac

theorem npx14_4_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_4_10_val : factSum {4, 10} = 3628824 := by decide
theorem npx14_4_10 : ¬ IsPowerful (factSum {4, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 10} := by
    rw [npx14_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_4_10_prime) hfac

theorem npx14_5_6_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_5_6_9_10_val : factSum {5, 6, 9, 10} = 3992520 := by decide
theorem npx14_5_6_9_10 : ¬ IsPowerful (factSum {5, 6, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 6, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 9, 10} := by
    rw [npx14_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_5_6_9_10_prime) hfac

theorem npx14_5_7_8_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_5_7_8_10_val : factSum {5, 7, 8, 10} = 3674280 := by decide
theorem npx14_5_7_8_10 : ¬ IsPowerful (factSum {5, 7, 8, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 8, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 8, 10} := by
    rw [npx14_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_5_7_8_10_prime) hfac

theorem npx14_5_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx14_5_9_val : factSum {5, 9} = 363000 := by decide
theorem npx14_5_9 : ¬ IsPowerful (factSum {5, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 9} ∧ ¬ 3 ^ 2 ∣ factSum {5, 9} := by
    rw [npx14_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx14_5_9_prime) hfac

theorem npx14_6_7_8_9_prime : (5 : ℕ).Prime := by norm_num
theorem npx14_6_7_8_9_val : factSum {6, 7, 8, 9} = 408960 := by decide
theorem npx14_6_7_8_9 : ¬ IsPowerful (factSum {6, 7, 8, 9}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 8, 9} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 8, 9} := by
    rw [npx14_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx14_6_7_8_9_prime) hfac

theorem npx14_6_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx14_6_8_val : factSum {6, 8} = 41040 := by decide
theorem npx14_6_8 : ¬ IsPowerful (factSum {6, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {6, 8} := by
    rw [npx14_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx14_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx14_6_8_prime) hfac

/-- Shard 14: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_14_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 14)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_14 := by
  decide

/-- Every member of `excluded10_14` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_14 :
    ∀ S ∈ excluded10_14, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_14, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx14_1_2_3_4_5_6_7_8_10
  · subst h; exact npx14_1_2_3_4_5_6_9
  · subst h; exact npx14_1_2_3_4_5_7_8
  · subst h; exact npx14_1_2_3_5_9_10
  · subst h; exact npx14_1_2_3_6_7_8_9_10
  · subst h; exact npx14_1_2_3_6_8_10
  · subst h; exact npx14_1_2_3_7_8_9
  · subst h; exact npx14_1_2_3_8
  · subst h; exact npx14_1_2_4_5_7_8_9_10
  · subst h; exact npx14_1_2_4_5_8_10
  · subst h; exact npx14_1_2_4_6_7_10
  · subst h; exact npx14_1_2_4_6_8_9
  · subst h; exact npx14_1_2_4_7
  · subst h; exact npx14_1_2_5_6
  · subst h; exact npx14_1_2_5_6_7_9
  · subst h; exact npx14_1_2_8_9_10
  · subst h; exact npx14_1_3_4_5_6_8_9_10
  · subst h; exact npx14_1_3_4_5_7_10
  · subst h; exact npx14_1_3_4_5_8_9
  · subst h; exact npx14_1_3_4_6
  · subst h; exact npx14_1_3_4_6_7_9
  · subst h; exact npx14_1_3_5_6_7_8
  · subst h; exact npx14_1_3_7_9_10
  · subst h; exact npx14_1_3_10
  · subst h; exact npx14_1_4_6_9_10
  · subst h; exact npx14_1_4_7_8_10
  · subst h; exact npx14_1_4_9
  · subst h; exact npx14_1_5_6_7_8_9_10
  · subst h; exact npx14_1_5_6_8_10
  · subst h; exact npx14_1_5_7_8_9
  · subst h; exact npx14_1_5_8
  · subst h; exact npx14_1_6_7
  · subst h; exact npx14_2_3_4_5
  · subst h; exact npx14_2_3_4_5_6_7_9_10
  · subst h; exact npx14_2_3_4_5_6_10
  · subst h; exact npx14_2_3_4_5_7_9
  · subst h; exact npx14_2_3_4_6_7_8
  · subst h; exact npx14_2_3_6_9_10
  · subst h; exact npx14_2_3_7_8_10
  · subst h; exact npx14_2_3_9
  · subst h; exact npx14_2_4_5_9_10
  · subst h; exact npx14_2_4_6_7_8_9_10
  · subst h; exact npx14_2_4_6_8_10
  · subst h; exact npx14_2_4_7_8_9
  · subst h; exact npx14_2_4_8
  · subst h; exact npx14_2_5_6_7_10
  · subst h; exact npx14_2_5_6_8_9
  · subst h; exact npx14_2_5_7
  · subst h; exact npx14_3_4_5_7_8_9_10
  · subst h; exact npx14_3_4_5_8_10
  · subst h; exact npx14_3_4_6_7_10
  · subst h; exact npx14_3_4_6_8_9
  · subst h; exact npx14_3_4_7
  · subst h; exact npx14_3_5_6
  · subst h; exact npx14_3_5_6_7_9
  · subst h; exact npx14_3_8_9_10
  · subst h; exact npx14_4_5_6_7_8
  · subst h; exact npx14_4_7_9_10
  · subst h; exact npx14_4_10
  · subst h; exact npx14_5_6_9_10
  · subst h; exact npx14_5_7_8_10
  · subst h; exact npx14_5_9
  · subst h; exact npx14_6_7_8_9
  · subst h; exact npx14_6_8

/-- Shard 14: powerfulness forces membership in the twenty-three. -/
theorem shard_14 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 14)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_14_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_14 S hex)

/-! ## Shard 15: `S.sum % 16 = 15` -/

/-- The excluded members of shard 15. -/
def excluded10_15 : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5},
   {1, 2, 3, 4, 5, 6, 7, 9, 10},
   {1, 2, 3, 4, 5, 6, 10},
   {1, 2, 3, 4, 5, 7, 9},
   {1, 2, 3, 4, 6, 7, 8},
   {1, 2, 3, 6, 9, 10},
   {1, 2, 3, 7, 8, 10},
   {1, 2, 3, 9},
   {1, 2, 4, 5, 9, 10},
   {1, 2, 4, 6, 7, 8, 9, 10},
   {1, 2, 4, 6, 8, 10},
   {1, 2, 4, 7, 8, 9},
   {1, 2, 4, 8},
   {1, 2, 5, 6, 7, 10},
   {1, 2, 5, 6, 8, 9},
   {1, 2, 5, 7},
   {1, 3, 4, 5, 7, 8, 9, 10},
   {1, 3, 4, 5, 8, 10},
   {1, 3, 4, 6, 7, 10},
   {1, 3, 4, 6, 8, 9},
   {1, 3, 4, 7},
   {1, 3, 5, 6},
   {1, 3, 5, 6, 7, 9},
   {1, 3, 8, 9, 10},
   {1, 4, 7, 9, 10},
   {1, 4, 10},
   {1, 5, 6, 9, 10},
   {1, 5, 7, 8, 10},
   {1, 5, 9},
   {1, 6, 7, 8, 9},
   {1, 6, 8},
   {2, 3, 4, 5, 6, 8, 9, 10},
   {2, 3, 4, 5, 7, 10},
   {2, 3, 4, 5, 8, 9},
   {2, 3, 4, 6},
   {2, 3, 4, 6, 7, 9},
   {2, 3, 7, 9, 10},
   {2, 3, 10},
   {2, 4, 6, 9, 10},
   {2, 4, 7, 8, 10},
   {2, 4, 9},
   {2, 5, 6, 7, 8, 9, 10},
   {2, 5, 6, 8, 10},
   {2, 5, 7, 8, 9},
   {2, 5, 8},
   {2, 6, 7},
   {3, 4, 5, 9, 10},
   {3, 4, 6, 7, 8, 9, 10},
   {3, 4, 6, 8, 10},
   {3, 4, 7, 8, 9},
   {3, 4, 8},
   {3, 5, 6, 7, 10},
   {3, 5, 6, 8, 9},
   {3, 5, 7},
   {4, 5, 6, 7, 9},
   {4, 8, 9, 10},
   {5, 7, 9, 10},
   {5, 10},
   {6, 7, 8, 10},
   {6, 9},
   {7, 8}}

theorem npx15_1_2_3_4_5_prime : (17 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_4_5_val : factSum {1, 2, 3, 4, 5} = 153 := by decide
theorem npx15_1_2_3_4_5 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 2, 3, 4, 5} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 4, 5} := by
    rw [npx15_1_2_3_4_5_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_4_5_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx15_1_2_3_4_5_prime) hfac

theorem npx15_1_2_3_4_5_6_7_9_10_prime : (16451 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_4_5_6_7_9_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 9, 10} = 3997593 := by decide
theorem npx15_1_2_3_4_5_6_7_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 7, 9, 10}) := by
  have hd : 16451 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9, 10} ∧ ¬ 16451 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9, 10} := by
    rw [npx15_1_2_3_4_5_6_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_4_5_6_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 16451) (npx15_1_2_3_4_5_6_7_9_10_prime) hfac

theorem npx15_1_2_3_4_5_6_10_prime : (43 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_4_5_6_10_val : factSum {1, 2, 3, 4, 5, 6, 10} = 3629673 := by decide
theorem npx15_1_2_3_4_5_6_10 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 6, 10}) := by
  have hd : 43 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 10} ∧ ¬ 43 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 10} := by
    rw [npx15_1_2_3_4_5_6_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_4_5_6_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 43) (npx15_1_2_3_4_5_6_10_prime) hfac

theorem npx15_1_2_3_4_5_7_9_prime : (40897 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_4_5_7_9_val : factSum {1, 2, 3, 4, 5, 7, 9} = 368073 := by decide
theorem npx15_1_2_3_4_5_7_9 : ¬ IsPowerful (factSum {1, 2, 3, 4, 5, 7, 9}) := by
  have hd : 40897 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 9} ∧ ¬ 40897 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 9} := by
    rw [npx15_1_2_3_4_5_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_4_5_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 40897) (npx15_1_2_3_4_5_7_9_prime) hfac

theorem npx15_1_2_3_4_6_7_8_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_4_6_7_8_val : factSum {1, 2, 3, 4, 6, 7, 8} = 46113 := by decide
theorem npx15_1_2_3_4_6_7_8 : ¬ IsPowerful (factSum {1, 2, 3, 4, 6, 7, 8}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 8} := by
    rw [npx15_1_2_3_4_6_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_4_6_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_1_2_3_4_6_7_8_prime) hfac

theorem npx15_1_2_3_6_9_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_6_9_10_val : factSum {1, 2, 3, 6, 9, 10} = 3992409 := by decide
theorem npx15_1_2_3_6_9_10 : ¬ IsPowerful (factSum {1, 2, 3, 6, 9, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 2, 3, 6, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 6, 9, 10} := by
    rw [npx15_1_2_3_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx15_1_2_3_6_9_10_prime) hfac

theorem npx15_1_2_3_7_8_10_prime : (408241 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_7_8_10_val : factSum {1, 2, 3, 7, 8, 10} = 3674169 := by decide
theorem npx15_1_2_3_7_8_10 : ¬ IsPowerful (factSum {1, 2, 3, 7, 8, 10}) := by
  have hd : 408241 ^ 1 ∣ factSum {1, 2, 3, 7, 8, 10} ∧ ¬ 408241 ^ 2 ∣ factSum {1, 2, 3, 7, 8, 10} := by
    rw [npx15_1_2_3_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 408241) (npx15_1_2_3_7_8_10_prime) hfac

theorem npx15_1_2_3_9_prime : (61 : ℕ).Prime := by norm_num
theorem npx15_1_2_3_9_val : factSum {1, 2, 3, 9} = 362889 := by decide
theorem npx15_1_2_3_9 : ¬ IsPowerful (factSum {1, 2, 3, 9}) := by
  have hd : 61 ^ 1 ∣ factSum {1, 2, 3, 9} ∧ ¬ 61 ^ 2 ∣ factSum {1, 2, 3, 9} := by
    rw [npx15_1_2_3_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_3_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 61) (npx15_1_2_3_9_prime) hfac

theorem npx15_1_2_4_5_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_1_2_4_5_9_10_val : factSum {1, 2, 4, 5, 9, 10} = 3991827 := by decide
theorem npx15_1_2_4_5_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 5, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 9, 10} := by
    rw [npx15_1_2_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_1_2_4_5_9_10_prime) hfac

theorem npx15_1_2_4_6_7_8_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx15_1_2_4_6_7_8_9_10_val : factSum {1, 2, 4, 6, 7, 8, 9, 10} = 4037787 := by decide
theorem npx15_1_2_4_6_7_8_9_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 7, 8, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8, 9, 10} := by
    rw [npx15_1_2_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx15_1_2_4_6_7_8_9_10_prime) hfac

theorem npx15_1_2_4_6_8_10_prime : (45307 : ℕ).Prime := by norm_num
theorem npx15_1_2_4_6_8_10_val : factSum {1, 2, 4, 6, 8, 10} = 3669867 := by decide
theorem npx15_1_2_4_6_8_10 : ¬ IsPowerful (factSum {1, 2, 4, 6, 8, 10}) := by
  have hd : 45307 ^ 1 ∣ factSum {1, 2, 4, 6, 8, 10} ∧ ¬ 45307 ^ 2 ∣ factSum {1, 2, 4, 6, 8, 10} := by
    rw [npx15_1_2_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 45307) (npx15_1_2_4_6_8_10_prime) hfac

theorem npx15_1_2_4_7_8_9_prime : (15121 : ℕ).Prime := by norm_num
theorem npx15_1_2_4_7_8_9_val : factSum {1, 2, 4, 7, 8, 9} = 408267 := by decide
theorem npx15_1_2_4_7_8_9 : ¬ IsPowerful (factSum {1, 2, 4, 7, 8, 9}) := by
  have hd : 15121 ^ 1 ∣ factSum {1, 2, 4, 7, 8, 9} ∧ ¬ 15121 ^ 2 ∣ factSum {1, 2, 4, 7, 8, 9} := by
    rw [npx15_1_2_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 15121) (npx15_1_2_4_7_8_9_prime) hfac

theorem npx15_1_2_4_8_prime : (4483 : ℕ).Prime := by norm_num
theorem npx15_1_2_4_8_val : factSum {1, 2, 4, 8} = 40347 := by decide
theorem npx15_1_2_4_8 : ¬ IsPowerful (factSum {1, 2, 4, 8}) := by
  have hd : 4483 ^ 1 ∣ factSum {1, 2, 4, 8} ∧ ¬ 4483 ^ 2 ∣ factSum {1, 2, 4, 8} := by
    rw [npx15_1_2_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 4483) (npx15_1_2_4_8_prime) hfac

theorem npx15_1_2_5_6_7_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_1_2_5_6_7_10_val : factSum {1, 2, 5, 6, 7, 10} = 3634683 := by decide
theorem npx15_1_2_5_6_7_10 : ¬ IsPowerful (factSum {1, 2, 5, 6, 7, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 10} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 10} := by
    rw [npx15_1_2_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_1_2_5_6_7_10_prime) hfac

theorem npx15_1_2_5_6_8_9_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_1_2_5_6_8_9_val : factSum {1, 2, 5, 6, 8, 9} = 404043 := by decide
theorem npx15_1_2_5_6_8_9 : ¬ IsPowerful (factSum {1, 2, 5, 6, 8, 9}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 8, 9} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 8, 9} := by
    rw [npx15_1_2_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_1_2_5_6_8_9_prime) hfac

theorem npx15_1_2_5_7_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_1_2_5_7_val : factSum {1, 2, 5, 7} = 5163 := by decide
theorem npx15_1_2_5_7 : ¬ IsPowerful (factSum {1, 2, 5, 7}) := by
  have hd : 3 ^ 1 ∣ factSum {1, 2, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7} := by
    rw [npx15_1_2_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_2_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_1_2_5_7_prime) hfac

theorem npx15_1_3_4_5_7_8_9_10_prime : (233 : ℕ).Prime := by norm_num
theorem npx15_1_3_4_5_7_8_9_10_val : factSum {1, 3, 4, 5, 7, 8, 9, 10} = 4037191 := by decide
theorem npx15_1_3_4_5_7_8_9_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 7, 8, 9, 10}) := by
  have hd : 233 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8, 9, 10} ∧ ¬ 233 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8, 9, 10} := by
    rw [npx15_1_3_4_5_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_4_5_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 233) (npx15_1_3_4_5_7_8_9_10_prime) hfac

theorem npx15_1_3_4_5_8_10_prime : (137 : ℕ).Prime := by norm_num
theorem npx15_1_3_4_5_8_10_val : factSum {1, 3, 4, 5, 8, 10} = 3669271 := by decide
theorem npx15_1_3_4_5_8_10 : ¬ IsPowerful (factSum {1, 3, 4, 5, 8, 10}) := by
  have hd : 137 ^ 1 ∣ factSum {1, 3, 4, 5, 8, 10} ∧ ¬ 137 ^ 2 ∣ factSum {1, 3, 4, 5, 8, 10} := by
    rw [npx15_1_3_4_5_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_4_5_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 137) (npx15_1_3_4_5_8_10_prime) hfac

theorem npx15_1_3_4_6_7_10_prime : (3634591 : ℕ).Prime := by norm_num
theorem npx15_1_3_4_6_7_10_val : factSum {1, 3, 4, 6, 7, 10} = 3634591 := by decide
theorem npx15_1_3_4_6_7_10 : ¬ IsPowerful (factSum {1, 3, 4, 6, 7, 10}) := by
  have hd : 3634591 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 10} ∧ ¬ 3634591 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 10} := by
    rw [npx15_1_3_4_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_4_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3634591) (npx15_1_3_4_6_7_10_prime) hfac

theorem npx15_1_3_4_6_8_9_prime : (403951 : ℕ).Prime := by norm_num
theorem npx15_1_3_4_6_8_9_val : factSum {1, 3, 4, 6, 8, 9} = 403951 := by decide
theorem npx15_1_3_4_6_8_9 : ¬ IsPowerful (factSum {1, 3, 4, 6, 8, 9}) := by
  have hd : 403951 ^ 1 ∣ factSum {1, 3, 4, 6, 8, 9} ∧ ¬ 403951 ^ 2 ∣ factSum {1, 3, 4, 6, 8, 9} := by
    rw [npx15_1_3_4_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_4_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 403951) (npx15_1_3_4_6_8_9_prime) hfac

theorem npx15_1_3_4_7_prime : (11 : ℕ).Prime := by norm_num
theorem npx15_1_3_4_7_val : factSum {1, 3, 4, 7} = 5071 := by decide
theorem npx15_1_3_4_7 : ¬ IsPowerful (factSum {1, 3, 4, 7}) := by
  have hd : 11 ^ 1 ∣ factSum {1, 3, 4, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 7} := by
    rw [npx15_1_3_4_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_4_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 11) (npx15_1_3_4_7_prime) hfac

theorem npx15_1_3_5_6_prime : (7 : ℕ).Prime := by norm_num
theorem npx15_1_3_5_6_val : factSum {1, 3, 5, 6} = 847 := by decide
theorem npx15_1_3_5_6 : ¬ IsPowerful (factSum {1, 3, 5, 6}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6} := by
    rw [npx15_1_3_5_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_5_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx15_1_3_5_6_prime) hfac

theorem npx15_1_3_5_6_7_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx15_1_3_5_6_7_9_val : factSum {1, 3, 5, 6, 7, 9} = 368767 := by decide
theorem npx15_1_3_5_6_7_9 : ¬ IsPowerful (factSum {1, 3, 5, 6, 7, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 9} := by
    rw [npx15_1_3_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx15_1_3_5_6_7_9_prime) hfac

theorem npx15_1_3_8_9_10_prime : (7 : ℕ).Prime := by norm_num
theorem npx15_1_3_8_9_10_val : factSum {1, 3, 8, 9, 10} = 4032007 := by decide
theorem npx15_1_3_8_9_10 : ¬ IsPowerful (factSum {1, 3, 8, 9, 10}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 3, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 8, 9, 10} := by
    rw [npx15_1_3_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_3_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx15_1_3_8_9_10_prime) hfac

theorem npx15_1_4_7_9_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx15_1_4_7_9_10_val : factSum {1, 4, 7, 9, 10} = 3996745 := by decide
theorem npx15_1_4_7_9_10 : ¬ IsPowerful (factSum {1, 4, 7, 9, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {1, 4, 7, 9, 10} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 9, 10} := by
    rw [npx15_1_4_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_4_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx15_1_4_7_9_10_prime) hfac

theorem npx15_1_4_10_prime : (23 : ℕ).Prime := by norm_num
theorem npx15_1_4_10_val : factSum {1, 4, 10} = 3628825 := by decide
theorem npx15_1_4_10 : ¬ IsPowerful (factSum {1, 4, 10}) := by
  have hd : 23 ^ 1 ∣ factSum {1, 4, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 4, 10} := by
    rw [npx15_1_4_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_4_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 23) (npx15_1_4_10_prime) hfac

theorem npx15_1_5_6_9_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx15_1_5_6_9_10_val : factSum {1, 5, 6, 9, 10} = 3992521 := by decide
theorem npx15_1_5_6_9_10 : ¬ IsPowerful (factSum {1, 5, 6, 9, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 5, 6, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 6, 9, 10} := by
    rw [npx15_1_5_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_5_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx15_1_5_6_9_10_prime) hfac

theorem npx15_1_5_7_8_10_prime : (13 : ℕ).Prime := by norm_num
theorem npx15_1_5_7_8_10_val : factSum {1, 5, 7, 8, 10} = 3674281 := by decide
theorem npx15_1_5_7_8_10 : ¬ IsPowerful (factSum {1, 5, 7, 8, 10}) := by
  have hd : 13 ^ 1 ∣ factSum {1, 5, 7, 8, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 7, 8, 10} := by
    rw [npx15_1_5_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_5_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx15_1_5_7_8_10_prime) hfac

theorem npx15_1_5_9_prime : (17 : ℕ).Prime := by norm_num
theorem npx15_1_5_9_val : factSum {1, 5, 9} = 363001 := by decide
theorem npx15_1_5_9 : ¬ IsPowerful (factSum {1, 5, 9}) := by
  have hd : 17 ^ 1 ∣ factSum {1, 5, 9} ∧ ¬ 17 ^ 2 ∣ factSum {1, 5, 9} := by
    rw [npx15_1_5_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_5_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 17) (npx15_1_5_9_prime) hfac

theorem npx15_1_6_7_8_9_prime : (7 : ℕ).Prime := by norm_num
theorem npx15_1_6_7_8_9_val : factSum {1, 6, 7, 8, 9} = 408961 := by decide
theorem npx15_1_6_7_8_9 : ¬ IsPowerful (factSum {1, 6, 7, 8, 9}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8, 9} := by
    rw [npx15_1_6_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_6_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx15_1_6_7_8_9_prime) hfac

theorem npx15_1_6_8_prime : (7 : ℕ).Prime := by norm_num
theorem npx15_1_6_8_val : factSum {1, 6, 8} = 41041 := by decide
theorem npx15_1_6_8 : ¬ IsPowerful (factSum {1, 6, 8}) := by
  have hd : 7 ^ 1 ∣ factSum {1, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8} := by
    rw [npx15_1_6_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_1_6_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 7) (npx15_1_6_8_prime) hfac

theorem npx15_2_3_4_5_6_8_9_10_prime : (97 : ℕ).Prime := by norm_num
theorem npx15_2_3_4_5_6_8_9_10_val : factSum {2, 3, 4, 5, 6, 8, 9, 10} = 4032872 := by decide
theorem npx15_2_3_4_5_6_8_9_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 6, 8, 9, 10}) := by
  have hd : 97 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8, 9, 10} ∧ ¬ 97 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8, 9, 10} := by
    rw [npx15_2_3_4_5_6_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_4_5_6_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 97) (npx15_2_3_4_5_6_8_9_10_prime) hfac

theorem npx15_2_3_4_5_7_10_prime : (37 : ℕ).Prime := by norm_num
theorem npx15_2_3_4_5_7_10_val : factSum {2, 3, 4, 5, 7, 10} = 3633992 := by decide
theorem npx15_2_3_4_5_7_10 : ¬ IsPowerful (factSum {2, 3, 4, 5, 7, 10}) := by
  have hd : 37 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 10} ∧ ¬ 37 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 10} := by
    rw [npx15_2_3_4_5_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_4_5_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 37) (npx15_2_3_4_5_7_10_prime) hfac

theorem npx15_2_3_4_5_8_9_prime : (127 : ℕ).Prime := by norm_num
theorem npx15_2_3_4_5_8_9_val : factSum {2, 3, 4, 5, 8, 9} = 403352 := by decide
theorem npx15_2_3_4_5_8_9 : ¬ IsPowerful (factSum {2, 3, 4, 5, 8, 9}) := by
  have hd : 127 ^ 1 ∣ factSum {2, 3, 4, 5, 8, 9} ∧ ¬ 127 ^ 2 ∣ factSum {2, 3, 4, 5, 8, 9} := by
    rw [npx15_2_3_4_5_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_4_5_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 127) (npx15_2_3_4_5_8_9_prime) hfac

theorem npx15_2_3_4_6_prime : (47 : ℕ).Prime := by norm_num
theorem npx15_2_3_4_6_val : factSum {2, 3, 4, 6} = 752 := by decide
theorem npx15_2_3_4_6 : ¬ IsPowerful (factSum {2, 3, 4, 6}) := by
  have hd : 47 ^ 1 ∣ factSum {2, 3, 4, 6} ∧ ¬ 47 ^ 2 ∣ factSum {2, 3, 4, 6} := by
    rw [npx15_2_3_4_6_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_4_6_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 47) (npx15_2_3_4_6_prime) hfac

theorem npx15_2_3_4_6_7_9_prime : (41 : ℕ).Prime := by norm_num
theorem npx15_2_3_4_6_7_9_val : factSum {2, 3, 4, 6, 7, 9} = 368672 := by decide
theorem npx15_2_3_4_6_7_9 : ¬ IsPowerful (factSum {2, 3, 4, 6, 7, 9}) := by
  have hd : 41 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 9} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 9} := by
    rw [npx15_2_3_4_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_4_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 41) (npx15_2_3_4_6_7_9_prime) hfac

theorem npx15_2_3_7_9_10_prime : (499591 : ℕ).Prime := by norm_num
theorem npx15_2_3_7_9_10_val : factSum {2, 3, 7, 9, 10} = 3996728 := by decide
theorem npx15_2_3_7_9_10 : ¬ IsPowerful (factSum {2, 3, 7, 9, 10}) := by
  have hd : 499591 ^ 1 ∣ factSum {2, 3, 7, 9, 10} ∧ ¬ 499591 ^ 2 ∣ factSum {2, 3, 7, 9, 10} := by
    rw [npx15_2_3_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 499591) (npx15_2_3_7_9_10_prime) hfac

theorem npx15_2_3_10_prime : (453601 : ℕ).Prime := by norm_num
theorem npx15_2_3_10_val : factSum {2, 3, 10} = 3628808 := by decide
theorem npx15_2_3_10 : ¬ IsPowerful (factSum {2, 3, 10}) := by
  have hd : 453601 ^ 1 ∣ factSum {2, 3, 10} ∧ ¬ 453601 ^ 2 ∣ factSum {2, 3, 10} := by
    rw [npx15_2_3_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_3_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 453601) (npx15_2_3_10_prime) hfac

theorem npx15_2_4_6_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_4_6_9_10_val : factSum {2, 4, 6, 9, 10} = 3992426 := by decide
theorem npx15_2_4_6_9_10 : ¬ IsPowerful (factSum {2, 4, 6, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 6, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 9, 10} := by
    rw [npx15_2_4_6_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_4_6_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_4_6_9_10_prime) hfac

theorem npx15_2_4_7_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_4_7_8_10_val : factSum {2, 4, 7, 8, 10} = 3674186 := by decide
theorem npx15_2_4_7_8_10 : ¬ IsPowerful (factSum {2, 4, 7, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 7, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 8, 10} := by
    rw [npx15_2_4_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_4_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_4_7_8_10_prime) hfac

theorem npx15_2_4_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_4_9_val : factSum {2, 4, 9} = 362906 := by decide
theorem npx15_2_4_9 : ¬ IsPowerful (factSum {2, 4, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 4, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 9} := by
    rw [npx15_2_4_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_4_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_4_9_prime) hfac

theorem npx15_2_5_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_5_6_7_8_9_10_val : factSum {2, 5, 6, 7, 8, 9, 10} = 4037882 := by decide
theorem npx15_2_5_6_7_8_9_10 : ¬ IsPowerful (factSum {2, 5, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 8, 9, 10} := by
    rw [npx15_2_5_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_5_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_5_6_7_8_9_10_prime) hfac

theorem npx15_2_5_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_5_6_8_10_val : factSum {2, 5, 6, 8, 10} = 3669962 := by decide
theorem npx15_2_5_6_8_10 : ¬ IsPowerful (factSum {2, 5, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 8, 10} := by
    rw [npx15_2_5_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_5_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_5_6_8_10_prime) hfac

theorem npx15_2_5_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_5_7_8_9_val : factSum {2, 5, 7, 8, 9} = 408362 := by decide
theorem npx15_2_5_7_8_9 : ¬ IsPowerful (factSum {2, 5, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 8, 9} := by
    rw [npx15_2_5_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_5_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_5_7_8_9_prime) hfac

theorem npx15_2_5_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_5_8_val : factSum {2, 5, 8} = 40442 := by decide
theorem npx15_2_5_8 : ¬ IsPowerful (factSum {2, 5, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 8} := by
    rw [npx15_2_5_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_5_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_5_8_prime) hfac

theorem npx15_2_6_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_2_6_7_val : factSum {2, 6, 7} = 5762 := by decide
theorem npx15_2_6_7 : ¬ IsPowerful (factSum {2, 6, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {2, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7} := by
    rw [npx15_2_6_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_2_6_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_2_6_7_prime) hfac

theorem npx15_3_4_5_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_4_5_9_10_val : factSum {3, 4, 5, 9, 10} = 3991830 := by decide
theorem npx15_3_4_5_9_10 : ¬ IsPowerful (factSum {3, 4, 5, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 5, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 9, 10} := by
    rw [npx15_3_4_5_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_4_5_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_4_5_9_10_prime) hfac

theorem npx15_3_4_6_7_8_9_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_4_6_7_8_9_10_val : factSum {3, 4, 6, 7, 8, 9, 10} = 4037790 := by decide
theorem npx15_3_4_6_7_8_9_10 : ¬ IsPowerful (factSum {3, 4, 6, 7, 8, 9, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 8, 9, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 8, 9, 10} := by
    rw [npx15_3_4_6_7_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_4_6_7_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_4_6_7_8_9_10_prime) hfac

theorem npx15_3_4_6_8_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_4_6_8_10_val : factSum {3, 4, 6, 8, 10} = 3669870 := by decide
theorem npx15_3_4_6_8_10 : ¬ IsPowerful (factSum {3, 4, 6, 8, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 6, 8, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 8, 10} := by
    rw [npx15_3_4_6_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_4_6_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_4_6_8_10_prime) hfac

theorem npx15_3_4_7_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_4_7_8_9_val : factSum {3, 4, 7, 8, 9} = 408270 := by decide
theorem npx15_3_4_7_8_9 : ¬ IsPowerful (factSum {3, 4, 7, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 7, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 8, 9} := by
    rw [npx15_3_4_7_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_4_7_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_4_7_8_9_prime) hfac

theorem npx15_3_4_8_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_4_8_val : factSum {3, 4, 8} = 40350 := by decide
theorem npx15_3_4_8 : ¬ IsPowerful (factSum {3, 4, 8}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 4, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 8} := by
    rw [npx15_3_4_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_4_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_4_8_prime) hfac

theorem npx15_3_5_6_7_10_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_5_6_7_10_val : factSum {3, 5, 6, 7, 10} = 3634686 := by decide
theorem npx15_3_5_6_7_10 : ¬ IsPowerful (factSum {3, 5, 6, 7, 10}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 10} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 10} := by
    rw [npx15_3_5_6_7_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_5_6_7_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_5_6_7_10_prime) hfac

theorem npx15_3_5_6_8_9_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_5_6_8_9_val : factSum {3, 5, 6, 8, 9} = 404046 := by decide
theorem npx15_3_5_6_8_9 : ¬ IsPowerful (factSum {3, 5, 6, 8, 9}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 6, 8, 9} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 8, 9} := by
    rw [npx15_3_5_6_8_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_5_6_8_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_5_6_8_9_prime) hfac

theorem npx15_3_5_7_prime : (2 : ℕ).Prime := by norm_num
theorem npx15_3_5_7_val : factSum {3, 5, 7} = 5166 := by decide
theorem npx15_3_5_7 : ¬ IsPowerful (factSum {3, 5, 7}) := by
  have hd : 2 ^ 1 ∣ factSum {3, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7} := by
    rw [npx15_3_5_7_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_3_5_7_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 2) (npx15_3_5_7_prime) hfac

theorem npx15_4_5_6_7_9_prime : (13 : ℕ).Prime := by norm_num
theorem npx15_4_5_6_7_9_val : factSum {4, 5, 6, 7, 9} = 368784 := by decide
theorem npx15_4_5_6_7_9 : ¬ IsPowerful (factSum {4, 5, 6, 7, 9}) := by
  have hd : 13 ^ 1 ∣ factSum {4, 5, 6, 7, 9} ∧ ¬ 13 ^ 2 ∣ factSum {4, 5, 6, 7, 9} := by
    rw [npx15_4_5_6_7_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_4_5_6_7_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 13) (npx15_4_5_6_7_9_prime) hfac

theorem npx15_4_8_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_4_8_9_10_val : factSum {4, 8, 9, 10} = 4032024 := by decide
theorem npx15_4_8_9_10 : ¬ IsPowerful (factSum {4, 8, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {4, 8, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {4, 8, 9, 10} := by
    rw [npx15_4_8_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_4_8_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_4_8_9_10_prime) hfac

theorem npx15_5_7_9_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_5_7_9_10_val : factSum {5, 7, 9, 10} = 3996840 := by decide
theorem npx15_5_7_9_10 : ¬ IsPowerful (factSum {5, 7, 9, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 7, 9, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 9, 10} := by
    rw [npx15_5_7_9_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_5_7_9_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_5_7_9_10_prime) hfac

theorem npx15_5_10_prime : (3 : ℕ).Prime := by norm_num
theorem npx15_5_10_val : factSum {5, 10} = 3628920 := by decide
theorem npx15_5_10 : ¬ IsPowerful (factSum {5, 10}) := by
  have hd : 3 ^ 1 ∣ factSum {5, 10} ∧ ¬ 3 ^ 2 ∣ factSum {5, 10} := by
    rw [npx15_5_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_5_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 3) (npx15_5_10_prime) hfac

theorem npx15_6_7_8_10_prime : (5 : ℕ).Prime := by norm_num
theorem npx15_6_7_8_10_val : factSum {6, 7, 8, 10} = 3674880 := by decide
theorem npx15_6_7_8_10 : ¬ IsPowerful (factSum {6, 7, 8, 10}) := by
  have hd : 5 ^ 1 ∣ factSum {6, 7, 8, 10} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 8, 10} := by
    rw [npx15_6_7_8_10_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_6_7_8_10_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx15_6_7_8_10_prime) hfac

theorem npx15_6_9_prime : (101 : ℕ).Prime := by norm_num
theorem npx15_6_9_val : factSum {6, 9} = 363600 := by decide
theorem npx15_6_9 : ¬ IsPowerful (factSum {6, 9}) := by
  have hd : 101 ^ 1 ∣ factSum {6, 9} ∧ ¬ 101 ^ 2 ∣ factSum {6, 9} := by
    rw [npx15_6_9_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_6_9_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 101) (npx15_6_9_prime) hfac

theorem npx15_7_8_prime : (5 : ℕ).Prime := by norm_num
theorem npx15_7_8_val : factSum {7, 8} = 45360 := by decide
theorem npx15_7_8 : ¬ IsPowerful (factSum {7, 8}) := by
  have hd : 5 ^ 1 ∣ factSum {7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {7, 8} := by
    rw [npx15_7_8_val]; decide
  have hfac := factorization_eq_one_of_dvd_not_dvd_sq (npx15_7_8_prime) hd.1 hd.2
  exact not_powerful_of_factorization_eq_one (p := 5) (npx15_7_8_prime) hfac

/-- Shard 15: a nonempty member is either in the twenty-three or in this shard's
excluded list. Pure combinatorics, decided by the kernel. -/
theorem shard_15_split :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 15)),
      S.Nonempty → S ∈ powerfulSets10Full ∪ excluded10_15 := by
  decide

/-- Every member of `excluded10_15` fails powerfulness. -/
theorem not_powerful_of_mem_excluded10_15 :
    ∀ S ∈ excluded10_15, ¬ IsPowerful (factSum S) := by
  intro S hS
  simp only [excluded10_15, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact npx15_1_2_3_4_5
  · subst h; exact npx15_1_2_3_4_5_6_7_9_10
  · subst h; exact npx15_1_2_3_4_5_6_10
  · subst h; exact npx15_1_2_3_4_5_7_9
  · subst h; exact npx15_1_2_3_4_6_7_8
  · subst h; exact npx15_1_2_3_6_9_10
  · subst h; exact npx15_1_2_3_7_8_10
  · subst h; exact npx15_1_2_3_9
  · subst h; exact npx15_1_2_4_5_9_10
  · subst h; exact npx15_1_2_4_6_7_8_9_10
  · subst h; exact npx15_1_2_4_6_8_10
  · subst h; exact npx15_1_2_4_7_8_9
  · subst h; exact npx15_1_2_4_8
  · subst h; exact npx15_1_2_5_6_7_10
  · subst h; exact npx15_1_2_5_6_8_9
  · subst h; exact npx15_1_2_5_7
  · subst h; exact npx15_1_3_4_5_7_8_9_10
  · subst h; exact npx15_1_3_4_5_8_10
  · subst h; exact npx15_1_3_4_6_7_10
  · subst h; exact npx15_1_3_4_6_8_9
  · subst h; exact npx15_1_3_4_7
  · subst h; exact npx15_1_3_5_6
  · subst h; exact npx15_1_3_5_6_7_9
  · subst h; exact npx15_1_3_8_9_10
  · subst h; exact npx15_1_4_7_9_10
  · subst h; exact npx15_1_4_10
  · subst h; exact npx15_1_5_6_9_10
  · subst h; exact npx15_1_5_7_8_10
  · subst h; exact npx15_1_5_9
  · subst h; exact npx15_1_6_7_8_9
  · subst h; exact npx15_1_6_8
  · subst h; exact npx15_2_3_4_5_6_8_9_10
  · subst h; exact npx15_2_3_4_5_7_10
  · subst h; exact npx15_2_3_4_5_8_9
  · subst h; exact npx15_2_3_4_6
  · subst h; exact npx15_2_3_4_6_7_9
  · subst h; exact npx15_2_3_7_9_10
  · subst h; exact npx15_2_3_10
  · subst h; exact npx15_2_4_6_9_10
  · subst h; exact npx15_2_4_7_8_10
  · subst h; exact npx15_2_4_9
  · subst h; exact npx15_2_5_6_7_8_9_10
  · subst h; exact npx15_2_5_6_8_10
  · subst h; exact npx15_2_5_7_8_9
  · subst h; exact npx15_2_5_8
  · subst h; exact npx15_2_6_7
  · subst h; exact npx15_3_4_5_9_10
  · subst h; exact npx15_3_4_6_7_8_9_10
  · subst h; exact npx15_3_4_6_8_10
  · subst h; exact npx15_3_4_7_8_9
  · subst h; exact npx15_3_4_8
  · subst h; exact npx15_3_5_6_7_10
  · subst h; exact npx15_3_5_6_8_9
  · subst h; exact npx15_3_5_7
  · subst h; exact npx15_4_5_6_7_9
  · subst h; exact npx15_4_8_9_10
  · subst h; exact npx15_5_7_9_10
  · subst h; exact npx15_5_10
  · subst h; exact npx15_6_7_8_10
  · subst h; exact npx15_6_9
  · subst h; exact npx15_7_8

/-- Shard 15: powerfulness forces membership in the twenty-three. -/
theorem shard_15 :
    ∀ S ∈ ((Finset.Icc 1 10).powerset.filter
        (fun T => (T.sum fun n => n) % 16 == 15)),
      S.Nonempty → IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hcov := shard_15_split S hS hne
  rcases Finset.mem_union.mp hcov with hpos | hex
  · exact hpos
  · exact absurd hp (not_powerful_of_mem_excluded10_15 S hex)

/-! ## The closure -/

/-- **Forward direction**. -/
theorem powerful_imp_mem_powerfulSets10Full :
    ∀ S ∈ (Finset.Icc 1 10).powerset, S.Nonempty →
      IsPowerful (factSum S) → S ∈ powerfulSets10Full := by
  intro S hS hne hp
  have hlt : (S.sum fun n => n) % 16 < 16 := Nat.mod_lt _ (by decide)
  match hm : (S.sum fun n => n) % 16 with
  | 0 =>
    exact shard_0 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 1 =>
    exact shard_1 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 2 =>
    exact shard_2 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 3 =>
    exact shard_3 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 4 =>
    exact shard_4 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 5 =>
    exact shard_5 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 6 =>
    exact shard_6 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 7 =>
    exact shard_7 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 8 =>
    exact shard_8 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 9 =>
    exact shard_9 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 10 =>
    exact shard_10 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 11 =>
    exact shard_11 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 12 =>
    exact shard_12 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 13 =>
    exact shard_13 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 14 =>
    exact shard_14 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | 15 =>
    exact shard_15 S (Finset.mem_filter.mpr ⟨hS, by rw [hm]; rfl⟩) hne hp
  | (n + 16) => omega

/-- **The complete bidirectional classification at `10!`.** -/
theorem powerful_iff_mem_powerfulSets10Full (S : Finset ℕ)
    (hS : S ∈ (Finset.Icc 1 10).powerset) (hne : S.Nonempty) :
    IsPowerful (factSum S) ↔ S ∈ powerfulSets10Full :=
  ⟨powerful_imp_mem_powerfulSets10Full S hS hne,
   powerful_of_mem_powerfulSets10Full S⟩

end Erdos1108