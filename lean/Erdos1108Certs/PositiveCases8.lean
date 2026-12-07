import Mathlib
import Erdos1108Certs.Core
import Erdos1108Certs.LockedExclusions
import Erdos1108Certs.Classification8

/-!
# Erdős #1108 — the twenty positive subsets of {1, …, 8}

Erdos1108Certs.Classification8

Every subset of {1, …, 8} whose factorial sum is powerful. ValuationObstructions8 covers
the other 235 nonempty subsets with a prime-to-the-first-power witness.
-/

open Nat

namespace Erdos1108

open scoped BigOperators


theorem pw_1 : IsPowerful (factSum {1}) := powerful_one

theorem pw_2_3_val : factSum {2, 3} = 2 ^ 3 := by decide

theorem pw_2_3 : IsPowerful (factSum {2, 3}) := by
  rw [pw_2_3_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_1_2_3_val : factSum {1, 2, 3} = 3 ^ 2 := by decide

theorem pw_1_2_3 : IsPowerful (factSum {1, 2, 3}) := by
  rw [pw_1_2_3_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_1_4_val : factSum {1, 4} = 5 ^ 2 := by decide

theorem pw_1_4 : IsPowerful (factSum {1, 4}) := by
  rw [pw_1_4_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_1_2_4_val : factSum {1, 2, 4} = 3 ^ 3 := by decide

theorem pw_1_2_4 : IsPowerful (factSum {1, 2, 4}) := by
  rw [pw_1_2_4_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_2_3_4_val : factSum {2, 3, 4} = 2 ^ 5 := by decide

theorem pw_2_3_4 : IsPowerful (factSum {2, 3, 4}) := by
  rw [pw_2_3_4_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_1_5_val : factSum {1, 5} = 11 ^ 2 := by decide

theorem pw_1_5 : IsPowerful (factSum {1, 5}) := by
  rw [pw_1_5_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_2_3_5_val : factSum {2, 3, 5} = 2 ^ 7 := by decide

theorem pw_2_3_5 : IsPowerful (factSum {2, 3, 5}) := by
  rw [pw_2_3_5_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_4_5_val : factSum {4, 5} = 2 ^ 4 * 3 ^ 2 := by decide

theorem pw_4_5 : IsPowerful (factSum {4, 5}) := by
  rw [pw_4_5_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_1_2_3_6_val : factSum {1, 2, 3, 6} = 3 ^ 6 := by decide

theorem pw_1_2_3_6 : IsPowerful (factSum {1, 2, 3, 6}) := by
  rw [pw_1_2_3_6_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_1_5_6_val : factSum {1, 5, 6} = 29 ^ 2 := by decide

theorem pw_1_5_6 : IsPowerful (factSum {1, 5, 6}) := by
  rw [pw_1_5_6_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_4_5_6_val : factSum {4, 5, 6} = 2 ^ 5 * 3 ^ 3 := by decide

theorem pw_4_5_6 : IsPowerful (factSum {4, 5, 6}) := by
  rw [pw_4_5_6_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_1_7_val : factSum {1, 7} = 71 ^ 2 := by decide

theorem pw_1_7 : IsPowerful (factSum {1, 7}) := by
  rw [pw_1_7_val]
  exact powerful_of_prime_pow (by norm_num) (by norm_num)

theorem pw_4_5_7_val : factSum {4, 5, 7} = 2 ^ 6 * 3 ^ 4 := by decide

theorem pw_4_5_7 : IsPowerful (factSum {4, 5, 7}) := by
  rw [pw_4_5_7_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_2_3_8_val : factSum {2, 3, 8} = 2 ^ 3 * 71 ^ 2 := by decide

theorem pw_2_3_8 : IsPowerful (factSum {2, 3, 8}) := by
  rw [pw_2_3_8_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_1_2_4_6_8_val : factSum {1, 2, 4, 6, 8} = 3 ^ 5 * 13 ^ 2 := by decide

theorem pw_1_2_4_6_8 : IsPowerful (factSum {1, 2, 4, 6, 8}) := by
  rw [pw_1_2_4_6_8_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_1_2_3_7_8_val : factSum {1, 2, 3, 7, 8} = 3 ^ 2 * 71 ^ 2 := by decide

theorem pw_1_2_3_7_8 : IsPowerful (factSum {1, 2, 3, 7, 8}) := by
  rw [pw_1_2_3_7_8_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_1_2_4_7_8_val : factSum {1, 2, 4, 7, 8} = 3 ^ 3 * 41 ^ 2 := by decide

theorem pw_1_2_4_7_8 : IsPowerful (factSum {1, 2, 4, 7, 8}) := by
  rw [pw_1_2_4_7_8_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_2_3_5_6_7_8_val : factSum {2, 3, 5, 6, 7, 8} = 2 ^ 7 * 19 ^ 2 := by decide

theorem pw_2_3_5_6_7_8 : IsPowerful (factSum {2, 3, 5, 6, 7, 8}) := by
  rw [pw_2_3_5_6_7_8_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pw_1_4_5_6_7_8_val : factSum {1, 4, 5, 6, 7, 8} = 5 ^ 2 * 43 ^ 2 := by decide

theorem pw_1_4_5_6_7_8 : IsPowerful (factSum {1, 4, 5, 6, 7, 8}) := by
  rw [pw_1_4_5_6_7_8_val]
  exact powerful_of_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Erdos1108
