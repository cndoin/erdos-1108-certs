import Mathlib
import Erdos1108Certs.Core

/-!
# Erdős #1108 — the powerful classification at `10!`

`Erdos1108Certs.PowerfulClassification10`

Over every nonempty `S ⊆ {1, …, 10}`, exactly **23** have a powerful
factorial sum.

The `2 ^ 10 - 1` cases collapse to 463 candidates through the bounded
valuation test:

* if `p` is prime, `v_p(sum) = 1`, and `v_p(d!) ≥ 2`, then every remaining term
  `n!` (`n ≥ d`) is divisible by `p ^ 2`, so every extension keeps `v_p = 1` and
  can never be powerful — `Core.not_powerful_of_factorization_eq_one` on a subtree.

Each surviving candidate is then decided exactly. Every statement is on closed
numerals and discharged by kernel-level decision on closed terms.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

namespace N10

/-! ## Powerful witnesses -/

theorem pw_4_5_val : factSum {4, 5} = 144 := by decide
theorem pw_4_5_fac : factSum {4, 5} = 2 ^ 4 * 3 ^ 2 := by decide

theorem pw_4_5_7_val : factSum {4, 5, 7} = 5184 := by decide
theorem pw_4_5_7_fac : factSum {4, 5, 7} = 2 ^ 6 * 3 ^ 4 := by decide

theorem pw_4_5_6_val : factSum {4, 5, 6} = 864 := by decide
theorem pw_4_5_6_fac : factSum {4, 5, 6} = 2 ^ 5 * 3 ^ 3 := by decide

theorem pw_2_3_val : factSum {2, 3} = 8 := by decide
theorem pw_2_3_fac : factSum {2, 3} = 2 ^ 3 := by decide

theorem pw_2_3_8_val : factSum {2, 3, 8} = 40328 := by decide
theorem pw_2_3_8_fac : factSum {2, 3, 8} = 2 ^ 3 * 71 ^ 2 := by decide

theorem pw_2_3_5_val : factSum {2, 3, 5} = 128 := by decide
theorem pw_2_3_5_fac : factSum {2, 3, 5} = 2 ^ 7 := by decide

theorem pw_2_3_5_6_7_8_val : factSum {2, 3, 5, 6, 7, 8} = 46208 := by decide
theorem pw_2_3_5_6_7_8_fac : factSum {2, 3, 5, 6, 7, 8} = 2 ^ 7 * 19 ^ 2 := by decide

theorem pw_2_3_4_val : factSum {2, 3, 4} = 32 := by decide
theorem pw_2_3_4_fac : factSum {2, 3, 4} = 2 ^ 5 := by decide

theorem pw_1_val : factSum {1} = 1 := by decide
theorem pw_1_fac : factSum {1} = 1 := by decide

theorem pw_1_7_val : factSum {1, 7} = 5041 := by decide
theorem pw_1_7_fac : factSum {1, 7} = 71 ^ 2 := by decide

theorem pw_1_5_val : factSum {1, 5} = 121 := by decide
theorem pw_1_5_fac : factSum {1, 5} = 11 ^ 2 := by decide

theorem pw_1_5_6_val : factSum {1, 5, 6} = 841 := by decide
theorem pw_1_5_6_fac : factSum {1, 5, 6} = 29 ^ 2 := by decide

theorem pw_1_4_val : factSum {1, 4} = 25 := by decide
theorem pw_1_4_fac : factSum {1, 4} = 5 ^ 2 := by decide

theorem pw_1_4_8_9_val : factSum {1, 4, 8, 9} = 403225 := by decide
theorem pw_1_4_8_9_fac : factSum {1, 4, 8, 9} = 5 ^ 2 * 127 ^ 2 := by decide

theorem pw_1_4_5_6_7_8_val : factSum {1, 4, 5, 6, 7, 8} = 46225 := by decide
theorem pw_1_4_5_6_7_8_fac : factSum {1, 4, 5, 6, 7, 8} = 5 ^ 2 * 43 ^ 2 := by decide

theorem pw_1_2_4_val : factSum {1, 2, 4} = 27 := by decide
theorem pw_1_2_4_fac : factSum {1, 2, 4} = 3 ^ 3 := by decide

theorem pw_1_2_4_7_8_val : factSum {1, 2, 4, 7, 8} = 45387 := by decide
theorem pw_1_2_4_7_8_fac : factSum {1, 2, 4, 7, 8} = 3 ^ 3 * 41 ^ 2 := by decide

theorem pw_1_2_4_6_8_val : factSum {1, 2, 4, 6, 8} = 41067 := by decide
theorem pw_1_2_4_6_8_fac : factSum {1, 2, 4, 6, 8} = 3 ^ 5 * 13 ^ 2 := by decide

theorem pw_1_2_3_val : factSum {1, 2, 3} = 9 := by decide
theorem pw_1_2_3_fac : factSum {1, 2, 3} = 3 ^ 2 := by decide

theorem pw_1_2_3_7_8_val : factSum {1, 2, 3, 7, 8} = 45369 := by decide
theorem pw_1_2_3_7_8_fac : factSum {1, 2, 3, 7, 8} = 3 ^ 2 * 71 ^ 2 := by decide

theorem pw_1_2_3_6_val : factSum {1, 2, 3, 6} = 729 := by decide
theorem pw_1_2_3_6_fac : factSum {1, 2, 3, 6} = 3 ^ 6 := by decide

theorem pw_1_2_3_6_9_val : factSum {1, 2, 3, 6, 9} = 363609 := by decide
theorem pw_1_2_3_6_9_fac : factSum {1, 2, 3, 6, 9} = 3 ^ 4 * 67 ^ 2 := by decide

theorem pw_1_2_3_6_7_8_10_val : factSum {1, 2, 3, 6, 7, 8, 10} = 3674889 := by decide
theorem pw_1_2_3_6_7_8_10_fac : factSum {1, 2, 3, 6, 7, 8, 10} = 3 ^ 6 * 71 ^ 2 := by decide

/-! ## Non-powerful certificates -/

/-- Each records a prime that occurs to the first power only. -/

theorem npw_10_val : factSum {10} = 3628800 := by decide
theorem npw_10_dvd : 7 ^ 1 ∣ factSum {10} ∧ ¬ 7 ^ 2 ∣ factSum {10} := by
  rw [npw_10_val]
  decide

theorem npw_8_9_val : factSum {8, 9} = 403200 := by decide
theorem npw_8_9_dvd : 7 ^ 1 ∣ factSum {8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {8, 9} := by
  rw [npw_8_9_val]
  decide

theorem npw_8_9_10_val : factSum {8, 9, 10} = 4032000 := by decide
theorem npw_8_9_10_dvd : 7 ^ 1 ∣ factSum {8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {8, 9, 10} := by
  rw [npw_8_9_10_val]
  decide

theorem npw_6_9_val : factSum {6, 9} = 363600 := by decide
theorem npw_6_9_dvd : 101 ^ 1 ∣ factSum {6, 9} ∧ ¬ 101 ^ 2 ∣ factSum {6, 9} := by
  rw [npw_6_9_val]
  decide

theorem npw_6_9_10_val : factSum {6, 9, 10} = 3992400 := by decide
theorem npw_6_9_10_dvd : 1109 ^ 1 ∣ factSum {6, 9, 10} ∧ ¬ 1109 ^ 2 ∣ factSum {6, 9, 10} := by
  rw [npw_6_9_10_val]
  decide

theorem npw_4_5_10_val : factSum {4, 5, 10} = 3628944 := by decide
theorem npw_4_5_10_dvd : 11 ^ 1 ∣ factSum {4, 5, 10} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 10} := by
  rw [npw_4_5_10_val]
  decide

theorem npw_4_5_9_val : factSum {4, 5, 9} = 363024 := by decide
theorem npw_4_5_9_dvd : 2521 ^ 1 ∣ factSum {4, 5, 9} ∧ ¬ 2521 ^ 2 ∣ factSum {4, 5, 9} := by
  rw [npw_4_5_9_val]
  decide

theorem npw_4_5_9_10_val : factSum {4, 5, 9, 10} = 3991824 := by decide
theorem npw_4_5_9_10_dvd : 19 ^ 1 ∣ factSum {4, 5, 9, 10} ∧ ¬ 19 ^ 2 ∣ factSum {4, 5, 9, 10} := by
  rw [npw_4_5_9_10_val]
  decide

theorem npw_4_5_8_val : factSum {4, 5, 8} = 40464 := by decide
theorem npw_4_5_8_dvd : 281 ^ 1 ∣ factSum {4, 5, 8} ∧ ¬ 281 ^ 2 ∣ factSum {4, 5, 8} := by
  rw [npw_4_5_8_val]
  decide

theorem npw_4_5_8_10_val : factSum {4, 5, 8, 10} = 3669264 := by decide
theorem npw_4_5_8_10_dvd : 83 ^ 1 ∣ factSum {4, 5, 8, 10} ∧ ¬ 83 ^ 2 ∣ factSum {4, 5, 8, 10} := by
  rw [npw_4_5_8_10_val]
  decide

theorem npw_4_5_8_9_val : factSum {4, 5, 8, 9} = 403344 := by decide
theorem npw_4_5_8_9_dvd : 2801 ^ 1 ∣ factSum {4, 5, 8, 9} ∧ ¬ 2801 ^ 2 ∣ factSum {4, 5, 8, 9} := by
  rw [npw_4_5_8_9_val]
  decide

theorem npw_4_5_8_9_10_val : factSum {4, 5, 8, 9, 10} = 4032144 := by decide
theorem npw_4_5_8_9_10_dvd : 28001 ^ 1 ∣ factSum {4, 5, 8, 9, 10} ∧ ¬ 28001 ^ 2 ∣ factSum {4, 5, 8, 9, 10} := by
  rw [npw_4_5_8_9_10_val]
  decide

theorem npw_4_5_7_10_val : factSum {4, 5, 7, 10} = 3633984 := by decide
theorem npw_4_5_7_10_dvd : 701 ^ 1 ∣ factSum {4, 5, 7, 10} ∧ ¬ 701 ^ 2 ∣ factSum {4, 5, 7, 10} := by
  rw [npw_4_5_7_10_val]
  decide

theorem npw_4_5_7_9_val : factSum {4, 5, 7, 9} = 368064 := by decide
theorem npw_4_5_7_9_dvd : 71 ^ 1 ∣ factSum {4, 5, 7, 9} ∧ ¬ 71 ^ 2 ∣ factSum {4, 5, 7, 9} := by
  rw [npw_4_5_7_9_val]
  decide

theorem npw_4_5_7_9_10_val : factSum {4, 5, 7, 9, 10} = 3996864 := by decide
theorem npw_4_5_7_9_10_dvd : 257 ^ 1 ∣ factSum {4, 5, 7, 9, 10} ∧ ¬ 257 ^ 2 ∣ factSum {4, 5, 7, 9, 10} := by
  rw [npw_4_5_7_9_10_val]
  decide

theorem npw_4_5_7_8_val : factSum {4, 5, 7, 8} = 45504 := by decide
theorem npw_4_5_7_8_dvd : 79 ^ 1 ∣ factSum {4, 5, 7, 8} ∧ ¬ 79 ^ 2 ∣ factSum {4, 5, 7, 8} := by
  rw [npw_4_5_7_8_val]
  decide

theorem npw_4_5_7_8_10_val : factSum {4, 5, 7, 8, 10} = 3674304 := by decide
theorem npw_4_5_7_8_10_dvd : 6379 ^ 1 ∣ factSum {4, 5, 7, 8, 10} ∧ ¬ 6379 ^ 2 ∣ factSum {4, 5, 7, 8, 10} := by
  rw [npw_4_5_7_8_10_val]
  decide

theorem npw_4_5_7_8_9_val : factSum {4, 5, 7, 8, 9} = 408384 := by decide
theorem npw_4_5_7_8_9_dvd : 709 ^ 1 ∣ factSum {4, 5, 7, 8, 9} ∧ ¬ 709 ^ 2 ∣ factSum {4, 5, 7, 8, 9} := by
  rw [npw_4_5_7_8_9_val]
  decide

theorem npw_4_5_7_8_9_10_val : factSum {4, 5, 7, 8, 9, 10} = 4037184 := by decide
theorem npw_4_5_7_8_9_10_dvd : 43 ^ 1 ∣ factSum {4, 5, 7, 8, 9, 10} ∧ ¬ 43 ^ 2 ∣ factSum {4, 5, 7, 8, 9, 10} := by
  rw [npw_4_5_7_8_9_10_val]
  decide

theorem npw_4_5_6_10_val : factSum {4, 5, 6, 10} = 3629664 := by decide
theorem npw_4_5_6_10_dvd : 4201 ^ 1 ∣ factSum {4, 5, 6, 10} ∧ ¬ 4201 ^ 2 ∣ factSum {4, 5, 6, 10} := by
  rw [npw_4_5_6_10_val]
  decide

theorem npw_4_5_6_9_val : factSum {4, 5, 6, 9} = 363744 := by decide
theorem npw_4_5_6_9_dvd : 421 ^ 1 ∣ factSum {4, 5, 6, 9} ∧ ¬ 421 ^ 2 ∣ factSum {4, 5, 6, 9} := by
  rw [npw_4_5_6_9_val]
  decide

theorem npw_4_5_6_9_10_val : factSum {4, 5, 6, 9, 10} = 3992544 := by decide
theorem npw_4_5_6_9_10_dvd : 4621 ^ 1 ∣ factSum {4, 5, 6, 9, 10} ∧ ¬ 4621 ^ 2 ∣ factSum {4, 5, 6, 9, 10} := by
  rw [npw_4_5_6_9_10_val]
  decide

theorem npw_4_5_6_8_val : factSum {4, 5, 6, 8} = 41184 := by decide
theorem npw_4_5_6_8_dvd : 11 ^ 1 ∣ factSum {4, 5, 6, 8} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 6, 8} := by
  rw [npw_4_5_6_8_val]
  decide

theorem npw_4_5_6_8_10_val : factSum {4, 5, 6, 8, 10} = 3669984 := by decide
theorem npw_4_5_6_8_10_dvd : 12743 ^ 1 ∣ factSum {4, 5, 6, 8, 10} ∧ ¬ 12743 ^ 2 ∣ factSum {4, 5, 6, 8, 10} := by
  rw [npw_4_5_6_8_10_val]
  decide

theorem npw_4_5_6_8_9_val : factSum {4, 5, 6, 8, 9} = 404064 := by decide
theorem npw_4_5_6_8_9_dvd : 23 ^ 1 ∣ factSum {4, 5, 6, 8, 9} ∧ ¬ 23 ^ 2 ∣ factSum {4, 5, 6, 8, 9} := by
  rw [npw_4_5_6_8_9_val]
  decide

theorem npw_4_5_6_8_9_10_val : factSum {4, 5, 6, 8, 9, 10} = 4032864 := by decide
theorem npw_4_5_6_8_9_10_dvd : 11 ^ 1 ∣ factSum {4, 5, 6, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 6, 8, 9, 10} := by
  rw [npw_4_5_6_8_9_10_val]
  decide

theorem npw_4_5_6_7_val : factSum {4, 5, 6, 7} = 5904 := by decide
theorem npw_4_5_6_7_dvd : 41 ^ 1 ∣ factSum {4, 5, 6, 7} ∧ ¬ 41 ^ 2 ∣ factSum {4, 5, 6, 7} := by
  rw [npw_4_5_6_7_val]
  decide

theorem npw_4_5_6_7_10_val : factSum {4, 5, 6, 7, 10} = 3634704 := by decide
theorem npw_4_5_6_7_10_dvd : 43 ^ 1 ∣ factSum {4, 5, 6, 7, 10} ∧ ¬ 43 ^ 2 ∣ factSum {4, 5, 6, 7, 10} := by
  rw [npw_4_5_6_7_10_val]
  decide

theorem npw_4_5_6_7_9_val : factSum {4, 5, 6, 7, 9} = 368784 := by decide
theorem npw_4_5_6_7_9_dvd : 13 ^ 1 ∣ factSum {4, 5, 6, 7, 9} ∧ ¬ 13 ^ 2 ∣ factSum {4, 5, 6, 7, 9} := by
  rw [npw_4_5_6_7_9_val]
  decide

theorem npw_4_5_6_7_9_10_val : factSum {4, 5, 6, 7, 9, 10} = 3997584 := by decide
theorem npw_4_5_6_7_9_10_dvd : 17 ^ 1 ∣ factSum {4, 5, 6, 7, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {4, 5, 6, 7, 9, 10} := by
  rw [npw_4_5_6_7_9_10_val]
  decide

theorem npw_4_5_6_7_8_val : factSum {4, 5, 6, 7, 8} = 46224 := by decide
theorem npw_4_5_6_7_8_dvd : 107 ^ 1 ∣ factSum {4, 5, 6, 7, 8} ∧ ¬ 107 ^ 2 ∣ factSum {4, 5, 6, 7, 8} := by
  rw [npw_4_5_6_7_8_val]
  decide

theorem npw_4_5_6_7_8_10_val : factSum {4, 5, 6, 7, 8, 10} = 3675024 := by decide
theorem npw_4_5_6_7_8_10_dvd : 47 ^ 1 ∣ factSum {4, 5, 6, 7, 8, 10} ∧ ¬ 47 ^ 2 ∣ factSum {4, 5, 6, 7, 8, 10} := by
  rw [npw_4_5_6_7_8_10_val]
  decide

theorem npw_4_5_6_7_8_9_val : factSum {4, 5, 6, 7, 8, 9} = 409104 := by decide
theorem npw_4_5_6_7_8_9_dvd : 947 ^ 1 ∣ factSum {4, 5, 6, 7, 8, 9} ∧ ¬ 947 ^ 2 ∣ factSum {4, 5, 6, 7, 8, 9} := by
  rw [npw_4_5_6_7_8_9_val]
  decide

theorem npw_4_5_6_7_8_9_10_val : factSum {4, 5, 6, 7, 8, 9, 10} = 4037904 := by decide
theorem npw_4_5_6_7_8_9_10_dvd : 13 ^ 1 ∣ factSum {4, 5, 6, 7, 8, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {4, 5, 6, 7, 8, 9, 10} := by
  rw [npw_4_5_6_7_8_9_10_val]
  decide

theorem npw_2_3_10_val : factSum {2, 3, 10} = 3628808 := by decide
theorem npw_2_3_10_dvd : 453601 ^ 1 ∣ factSum {2, 3, 10} ∧ ¬ 453601 ^ 2 ∣ factSum {2, 3, 10} := by
  rw [npw_2_3_10_val]
  decide

theorem npw_2_3_9_val : factSum {2, 3, 9} = 362888 := by decide
theorem npw_2_3_9_dvd : 45361 ^ 1 ∣ factSum {2, 3, 9} ∧ ¬ 45361 ^ 2 ∣ factSum {2, 3, 9} := by
  rw [npw_2_3_9_val]
  decide

theorem npw_2_3_9_10_val : factSum {2, 3, 9, 10} = 3991688 := by decide
theorem npw_2_3_9_10_dvd : 498961 ^ 1 ∣ factSum {2, 3, 9, 10} ∧ ¬ 498961 ^ 2 ∣ factSum {2, 3, 9, 10} := by
  rw [npw_2_3_9_10_val]
  decide

theorem npw_2_3_8_10_val : factSum {2, 3, 8, 10} = 3669128 := by decide
theorem npw_2_3_8_10_dvd : 19 ^ 1 ∣ factSum {2, 3, 8, 10} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 8, 10} := by
  rw [npw_2_3_8_10_val]
  decide

theorem npw_2_3_8_9_val : factSum {2, 3, 8, 9} = 403208 := by decide
theorem npw_2_3_8_9_dvd : 13 ^ 1 ∣ factSum {2, 3, 8, 9} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 8, 9} := by
  rw [npw_2_3_8_9_val]
  decide

theorem npw_2_3_8_9_10_val : factSum {2, 3, 8, 9, 10} = 4032008 := by decide
theorem npw_2_3_8_9_10_dvd : 504001 ^ 1 ∣ factSum {2, 3, 8, 9, 10} ∧ ¬ 504001 ^ 2 ∣ factSum {2, 3, 8, 9, 10} := by
  rw [npw_2_3_8_9_10_val]
  decide

theorem npw_2_3_7_val : factSum {2, 3, 7} = 5048 := by decide
theorem npw_2_3_7_dvd : 631 ^ 1 ∣ factSum {2, 3, 7} ∧ ¬ 631 ^ 2 ∣ factSum {2, 3, 7} := by
  rw [npw_2_3_7_val]
  decide

theorem npw_2_3_7_10_val : factSum {2, 3, 7, 10} = 3633848 := by decide
theorem npw_2_3_7_10_dvd : 454231 ^ 1 ∣ factSum {2, 3, 7, 10} ∧ ¬ 454231 ^ 2 ∣ factSum {2, 3, 7, 10} := by
  rw [npw_2_3_7_10_val]
  decide

theorem npw_2_3_7_9_val : factSum {2, 3, 7, 9} = 367928 := by decide
theorem npw_2_3_7_9_dvd : 11 ^ 1 ∣ factSum {2, 3, 7, 9} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 7, 9} := by
  rw [npw_2_3_7_9_val]
  decide

theorem npw_2_3_7_9_10_val : factSum {2, 3, 7, 9, 10} = 3996728 := by decide
theorem npw_2_3_7_9_10_dvd : 499591 ^ 1 ∣ factSum {2, 3, 7, 9, 10} ∧ ¬ 499591 ^ 2 ∣ factSum {2, 3, 7, 9, 10} := by
  rw [npw_2_3_7_9_10_val]
  decide

theorem npw_2_3_7_8_val : factSum {2, 3, 7, 8} = 45368 := by decide
theorem npw_2_3_7_8_dvd : 53 ^ 1 ∣ factSum {2, 3, 7, 8} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 7, 8} := by
  rw [npw_2_3_7_8_val]
  decide

theorem npw_2_3_7_8_10_val : factSum {2, 3, 7, 8, 10} = 3674168 := by decide
theorem npw_2_3_7_8_10_dvd : 459271 ^ 1 ∣ factSum {2, 3, 7, 8, 10} ∧ ¬ 459271 ^ 2 ∣ factSum {2, 3, 7, 8, 10} := by
  rw [npw_2_3_7_8_10_val]
  decide

theorem npw_2_3_7_8_9_val : factSum {2, 3, 7, 8, 9} = 408248 := by decide
theorem npw_2_3_7_8_9_dvd : 51031 ^ 1 ∣ factSum {2, 3, 7, 8, 9} ∧ ¬ 51031 ^ 2 ∣ factSum {2, 3, 7, 8, 9} := by
  rw [npw_2_3_7_8_9_val]
  decide

theorem npw_2_3_7_8_9_10_val : factSum {2, 3, 7, 8, 9, 10} = 4037048 := by decide
theorem npw_2_3_7_8_9_10_dvd : 504631 ^ 1 ∣ factSum {2, 3, 7, 8, 9, 10} ∧ ¬ 504631 ^ 2 ∣ factSum {2, 3, 7, 8, 9, 10} := by
  rw [npw_2_3_7_8_9_10_val]
  decide

theorem npw_2_3_6_val : factSum {2, 3, 6} = 728 := by decide
theorem npw_2_3_6_dvd : 7 ^ 1 ∣ factSum {2, 3, 6} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6} := by
  rw [npw_2_3_6_val]
  decide

theorem npw_2_3_6_10_val : factSum {2, 3, 6, 10} = 3629528 := by decide
theorem npw_2_3_6_10_dvd : 47 ^ 1 ∣ factSum {2, 3, 6, 10} ∧ ¬ 47 ^ 2 ∣ factSum {2, 3, 6, 10} := by
  rw [npw_2_3_6_10_val]
  decide

theorem npw_2_3_6_9_val : factSum {2, 3, 6, 9} = 363608 := by decide
theorem npw_2_3_6_9_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 9} := by
  rw [npw_2_3_6_9_val]
  decide

theorem npw_2_3_6_9_10_val : factSum {2, 3, 6, 9, 10} = 3992408 := by decide
theorem npw_2_3_6_9_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 9, 10} := by
  rw [npw_2_3_6_9_10_val]
  decide

theorem npw_2_3_6_8_val : factSum {2, 3, 6, 8} = 41048 := by decide
theorem npw_2_3_6_8_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8} := by
  rw [npw_2_3_6_8_val]
  decide

theorem npw_2_3_6_8_10_val : factSum {2, 3, 6, 8, 10} = 3669848 := by decide
theorem npw_2_3_6_8_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8, 10} := by
  rw [npw_2_3_6_8_10_val]
  decide

theorem npw_2_3_6_8_9_val : factSum {2, 3, 6, 8, 9} = 403928 := by decide
theorem npw_2_3_6_8_9_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8, 9} := by
  rw [npw_2_3_6_8_9_val]
  decide

theorem npw_2_3_6_8_9_10_val : factSum {2, 3, 6, 8, 9, 10} = 4032728 := by decide
theorem npw_2_3_6_8_9_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8, 9, 10} := by
  rw [npw_2_3_6_8_9_10_val]
  decide

theorem npw_2_3_6_7_val : factSum {2, 3, 6, 7} = 5768 := by decide
theorem npw_2_3_6_7_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7} := by
  rw [npw_2_3_6_7_val]
  decide

theorem npw_2_3_6_7_10_val : factSum {2, 3, 6, 7, 10} = 3634568 := by decide
theorem npw_2_3_6_7_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 10} := by
  rw [npw_2_3_6_7_10_val]
  decide

theorem npw_2_3_6_7_9_val : factSum {2, 3, 6, 7, 9} = 368648 := by decide
theorem npw_2_3_6_7_9_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 9} := by
  rw [npw_2_3_6_7_9_val]
  decide

theorem npw_2_3_6_7_9_10_val : factSum {2, 3, 6, 7, 9, 10} = 3997448 := by decide
theorem npw_2_3_6_7_9_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 9, 10} := by
  rw [npw_2_3_6_7_9_10_val]
  decide

theorem npw_2_3_6_7_8_val : factSum {2, 3, 6, 7, 8} = 46088 := by decide
theorem npw_2_3_6_7_8_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8} := by
  rw [npw_2_3_6_7_8_val]
  decide

theorem npw_2_3_6_7_8_10_val : factSum {2, 3, 6, 7, 8, 10} = 3674888 := by decide
theorem npw_2_3_6_7_8_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8, 10} := by
  rw [npw_2_3_6_7_8_10_val]
  decide

theorem npw_2_3_6_7_8_9_val : factSum {2, 3, 6, 7, 8, 9} = 408968 := by decide
theorem npw_2_3_6_7_8_9_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8, 9} := by
  rw [npw_2_3_6_7_8_9_val]
  decide

theorem npw_2_3_6_7_8_9_10_val : factSum {2, 3, 6, 7, 8, 9, 10} = 4037768 := by decide
theorem npw_2_3_6_7_8_9_10_dvd : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8, 9, 10} := by
  rw [npw_2_3_6_7_8_9_10_val]
  decide

theorem npw_2_3_5_10_val : factSum {2, 3, 5, 10} = 3628928 := by decide
theorem npw_2_3_5_10_dvd : 28351 ^ 1 ∣ factSum {2, 3, 5, 10} ∧ ¬ 28351 ^ 2 ∣ factSum {2, 3, 5, 10} := by
  rw [npw_2_3_5_10_val]
  decide

theorem npw_2_3_5_9_val : factSum {2, 3, 5, 9} = 363008 := by decide
theorem npw_2_3_5_9_dvd : 709 ^ 1 ∣ factSum {2, 3, 5, 9} ∧ ¬ 709 ^ 2 ∣ factSum {2, 3, 5, 9} := by
  rw [npw_2_3_5_9_val]
  decide

theorem npw_2_3_5_9_10_val : factSum {2, 3, 5, 9, 10} = 3991808 := by decide
theorem npw_2_3_5_9_10_dvd : 31 ^ 1 ∣ factSum {2, 3, 5, 9, 10} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 9, 10} := by
  rw [npw_2_3_5_9_10_val]
  decide

theorem npw_2_3_5_8_val : factSum {2, 3, 5, 8} = 40448 := by decide
theorem npw_2_3_5_8_dvd : 79 ^ 1 ∣ factSum {2, 3, 5, 8} ∧ ¬ 79 ^ 2 ∣ factSum {2, 3, 5, 8} := by
  rw [npw_2_3_5_8_val]
  decide

theorem npw_2_3_5_8_10_val : factSum {2, 3, 5, 8, 10} = 3669248 := by decide
theorem npw_2_3_5_8_10_dvd : 11 ^ 1 ∣ factSum {2, 3, 5, 8, 10} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 5, 8, 10} := by
  rw [npw_2_3_5_8_10_val]
  decide

theorem npw_2_3_5_8_9_val : factSum {2, 3, 5, 8, 9} = 403328 := by decide
theorem npw_2_3_5_8_9_dvd : 23 ^ 1 ∣ factSum {2, 3, 5, 8, 9} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 8, 9} := by
  rw [npw_2_3_5_8_9_val]
  decide

theorem npw_2_3_5_8_9_10_val : factSum {2, 3, 5, 8, 9, 10} = 4032128 := by decide
theorem npw_2_3_5_8_9_10_dvd : 109 ^ 1 ∣ factSum {2, 3, 5, 8, 9, 10} ∧ ¬ 109 ^ 2 ∣ factSum {2, 3, 5, 8, 9, 10} := by
  rw [npw_2_3_5_8_9_10_val]
  decide

theorem npw_2_3_5_7_val : factSum {2, 3, 5, 7} = 5168 := by decide
theorem npw_2_3_5_7_dvd : 17 ^ 1 ∣ factSum {2, 3, 5, 7} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 5, 7} := by
  rw [npw_2_3_5_7_val]
  decide

theorem npw_2_3_5_7_10_val : factSum {2, 3, 5, 7, 10} = 3633968 := by decide
theorem npw_2_3_5_7_10_dvd : 13 ^ 1 ∣ factSum {2, 3, 5, 7, 10} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 5, 7, 10} := by
  rw [npw_2_3_5_7_10_val]
  decide

theorem npw_2_3_5_7_9_val : factSum {2, 3, 5, 7, 9} = 368048 := by decide
theorem npw_2_3_5_7_9_dvd : 23003 ^ 1 ∣ factSum {2, 3, 5, 7, 9} ∧ ¬ 23003 ^ 2 ∣ factSum {2, 3, 5, 7, 9} := by
  rw [npw_2_3_5_7_9_val]
  decide

theorem npw_2_3_5_7_9_10_val : factSum {2, 3, 5, 7, 9, 10} = 3996848 := by decide
theorem npw_2_3_5_7_9_10_dvd : 23 ^ 1 ∣ factSum {2, 3, 5, 7, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 7, 9, 10} := by
  rw [npw_2_3_5_7_9_10_val]
  decide

theorem npw_2_3_5_7_8_val : factSum {2, 3, 5, 7, 8} = 45488 := by decide
theorem npw_2_3_5_7_8_dvd : 2843 ^ 1 ∣ factSum {2, 3, 5, 7, 8} ∧ ¬ 2843 ^ 2 ∣ factSum {2, 3, 5, 7, 8} := by
  rw [npw_2_3_5_7_8_val]
  decide

theorem npw_2_3_5_7_8_10_val : factSum {2, 3, 5, 7, 8, 10} = 3674288 := by decide
theorem npw_2_3_5_7_8_10_dvd : 131 ^ 1 ∣ factSum {2, 3, 5, 7, 8, 10} ∧ ¬ 131 ^ 2 ∣ factSum {2, 3, 5, 7, 8, 10} := by
  rw [npw_2_3_5_7_8_10_val]
  decide

theorem npw_2_3_5_7_8_9_val : factSum {2, 3, 5, 7, 8, 9} = 408368 := by decide
theorem npw_2_3_5_7_8_9_dvd : 25523 ^ 1 ∣ factSum {2, 3, 5, 7, 8, 9} ∧ ¬ 25523 ^ 2 ∣ factSum {2, 3, 5, 7, 8, 9} := by
  rw [npw_2_3_5_7_8_9_val]
  decide

theorem npw_2_3_5_7_8_9_10_val : factSum {2, 3, 5, 7, 8, 9, 10} = 4037168 := by decide
theorem npw_2_3_5_7_8_9_10_dvd : 252323 ^ 1 ∣ factSum {2, 3, 5, 7, 8, 9, 10} ∧ ¬ 252323 ^ 2 ∣ factSum {2, 3, 5, 7, 8, 9, 10} := by
  rw [npw_2_3_5_7_8_9_10_val]
  decide

theorem npw_2_3_5_6_val : factSum {2, 3, 5, 6} = 848 := by decide
theorem npw_2_3_5_6_dvd : 53 ^ 1 ∣ factSum {2, 3, 5, 6} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 5, 6} := by
  rw [npw_2_3_5_6_val]
  decide

theorem npw_2_3_5_6_10_val : factSum {2, 3, 5, 6, 10} = 3629648 := by decide
theorem npw_2_3_5_6_10_dvd : 11 ^ 1 ∣ factSum {2, 3, 5, 6, 10} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 5, 6, 10} := by
  rw [npw_2_3_5_6_10_val]
  decide

theorem npw_2_3_5_6_9_val : factSum {2, 3, 5, 6, 9} = 363728 := by decide
theorem npw_2_3_5_6_9_dvd : 127 ^ 1 ∣ factSum {2, 3, 5, 6, 9} ∧ ¬ 127 ^ 2 ∣ factSum {2, 3, 5, 6, 9} := by
  rw [npw_2_3_5_6_9_val]
  decide

theorem npw_2_3_5_6_9_10_val : factSum {2, 3, 5, 6, 9, 10} = 3992528 := by decide
theorem npw_2_3_5_6_9_10_dvd : 249533 ^ 1 ∣ factSum {2, 3, 5, 6, 9, 10} ∧ ¬ 249533 ^ 2 ∣ factSum {2, 3, 5, 6, 9, 10} := by
  rw [npw_2_3_5_6_9_10_val]
  decide

theorem npw_2_3_5_6_8_val : factSum {2, 3, 5, 6, 8} = 41168 := by decide
theorem npw_2_3_5_6_8_dvd : 31 ^ 1 ∣ factSum {2, 3, 5, 6, 8} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 6, 8} := by
  rw [npw_2_3_5_6_8_val]
  decide

theorem npw_2_3_5_6_8_10_val : factSum {2, 3, 5, 6, 8, 10} = 3669968 := by decide
theorem npw_2_3_5_6_8_10_dvd : 229373 ^ 1 ∣ factSum {2, 3, 5, 6, 8, 10} ∧ ¬ 229373 ^ 2 ∣ factSum {2, 3, 5, 6, 8, 10} := by
  rw [npw_2_3_5_6_8_10_val]
  decide

theorem npw_2_3_5_6_8_9_val : factSum {2, 3, 5, 6, 8, 9} = 404048 := by decide
theorem npw_2_3_5_6_8_9_dvd : 25253 ^ 1 ∣ factSum {2, 3, 5, 6, 8, 9} ∧ ¬ 25253 ^ 2 ∣ factSum {2, 3, 5, 6, 8, 9} := by
  rw [npw_2_3_5_6_8_9_val]
  decide

theorem npw_2_3_5_6_8_9_10_val : factSum {2, 3, 5, 6, 8, 9, 10} = 4032848 := by decide
theorem npw_2_3_5_6_8_9_10_dvd : 269 ^ 1 ∣ factSum {2, 3, 5, 6, 8, 9, 10} ∧ ¬ 269 ^ 2 ∣ factSum {2, 3, 5, 6, 8, 9, 10} := by
  rw [npw_2_3_5_6_8_9_10_val]
  decide

theorem npw_2_3_5_6_7_val : factSum {2, 3, 5, 6, 7} = 5888 := by decide
theorem npw_2_3_5_6_7_dvd : 23 ^ 1 ∣ factSum {2, 3, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 6, 7} := by
  rw [npw_2_3_5_6_7_val]
  decide

theorem npw_2_3_5_6_7_10_val : factSum {2, 3, 5, 6, 7, 10} = 3634688 := by decide
theorem npw_2_3_5_6_7_10_dvd : 31 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 10} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 10} := by
  rw [npw_2_3_5_6_7_10_val]
  decide

theorem npw_2_3_5_6_7_9_val : factSum {2, 3, 5, 6, 7, 9} = 368768 := by decide
theorem npw_2_3_5_6_7_9_dvd : 43 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 9} ∧ ¬ 43 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 9} := by
  rw [npw_2_3_5_6_7_9_val]
  decide

theorem npw_2_3_5_6_7_9_10_val : factSum {2, 3, 5, 6, 7, 9, 10} = 3997568 := by decide
theorem npw_2_3_5_6_7_9_10_dvd : 31231 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 9, 10} ∧ ¬ 31231 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 9, 10} := by
  rw [npw_2_3_5_6_7_9_10_val]
  decide

theorem npw_2_3_5_6_7_8_10_val : factSum {2, 3, 5, 6, 7, 8, 10} = 3675008 := by decide
theorem npw_2_3_5_6_7_8_10_dvd : 28711 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 8, 10} ∧ ¬ 28711 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 8, 10} := by
  rw [npw_2_3_5_6_7_8_10_val]
  decide

theorem npw_2_3_5_6_7_8_9_val : factSum {2, 3, 5, 6, 7, 8, 9} = 409088 := by decide
theorem npw_2_3_5_6_7_8_9_dvd : 17 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 8, 9} := by
  rw [npw_2_3_5_6_7_8_9_val]
  decide

theorem npw_2_3_5_6_7_8_9_10_val : factSum {2, 3, 5, 6, 7, 8, 9, 10} = 4037888 := by decide
theorem npw_2_3_5_6_7_8_9_10_dvd : 15773 ^ 1 ∣ factSum {2, 3, 5, 6, 7, 8, 9, 10} ∧ ¬ 15773 ^ 2 ∣ factSum {2, 3, 5, 6, 7, 8, 9, 10} := by
  rw [npw_2_3_5_6_7_8_9_10_val]
  decide

theorem npw_2_3_4_10_val : factSum {2, 3, 4, 10} = 3628832 := by decide
theorem npw_2_3_4_10_dvd : 151 ^ 1 ∣ factSum {2, 3, 4, 10} ∧ ¬ 151 ^ 2 ∣ factSum {2, 3, 4, 10} := by
  rw [npw_2_3_4_10_val]
  decide

theorem npw_2_3_4_9_val : factSum {2, 3, 4, 9} = 362912 := by decide
theorem npw_2_3_4_9_dvd : 11 ^ 1 ∣ factSum {2, 3, 4, 9} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 9} := by
  rw [npw_2_3_4_9_val]
  decide

theorem npw_2_3_4_9_10_val : factSum {2, 3, 4, 9, 10} = 3991712 := by decide
theorem npw_2_3_4_9_10_dvd : 79 ^ 1 ∣ factSum {2, 3, 4, 9, 10} ∧ ¬ 79 ^ 2 ∣ factSum {2, 3, 4, 9, 10} := by
  rw [npw_2_3_4_9_10_val]
  decide

theorem npw_2_3_4_8_val : factSum {2, 3, 4, 8} = 40352 := by decide
theorem npw_2_3_4_8_dvd : 13 ^ 1 ∣ factSum {2, 3, 4, 8} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 8} := by
  rw [npw_2_3_4_8_val]
  decide

theorem npw_2_3_4_8_10_val : factSum {2, 3, 4, 8, 10} = 3669152 := by decide
theorem npw_2_3_4_8_10_dvd : 114661 ^ 1 ∣ factSum {2, 3, 4, 8, 10} ∧ ¬ 114661 ^ 2 ∣ factSum {2, 3, 4, 8, 10} := by
  rw [npw_2_3_4_8_10_val]
  decide

theorem npw_2_3_4_8_9_val : factSum {2, 3, 4, 8, 9} = 403232 := by decide
theorem npw_2_3_4_8_9_dvd : 12601 ^ 1 ∣ factSum {2, 3, 4, 8, 9} ∧ ¬ 12601 ^ 2 ∣ factSum {2, 3, 4, 8, 9} := by
  rw [npw_2_3_4_8_9_val]
  decide

theorem npw_2_3_4_8_9_10_val : factSum {2, 3, 4, 8, 9, 10} = 4032032 := by decide
theorem npw_2_3_4_8_9_10_dvd : 126001 ^ 1 ∣ factSum {2, 3, 4, 8, 9, 10} ∧ ¬ 126001 ^ 2 ∣ factSum {2, 3, 4, 8, 9, 10} := by
  rw [npw_2_3_4_8_9_10_val]
  decide

theorem npw_2_3_4_7_val : factSum {2, 3, 4, 7} = 5072 := by decide
theorem npw_2_3_4_7_dvd : 317 ^ 1 ∣ factSum {2, 3, 4, 7} ∧ ¬ 317 ^ 2 ∣ factSum {2, 3, 4, 7} := by
  rw [npw_2_3_4_7_val]
  decide

theorem npw_2_3_4_7_10_val : factSum {2, 3, 4, 7, 10} = 3633872 := by decide
theorem npw_2_3_4_7_10_dvd : 1877 ^ 1 ∣ factSum {2, 3, 4, 7, 10} ∧ ¬ 1877 ^ 2 ∣ factSum {2, 3, 4, 7, 10} := by
  rw [npw_2_3_4_7_10_val]
  decide

theorem npw_2_3_4_7_9_val : factSum {2, 3, 4, 7, 9} = 367952 := by decide
theorem npw_2_3_4_7_9_dvd : 13 ^ 1 ∣ factSum {2, 3, 4, 7, 9} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 7, 9} := by
  rw [npw_2_3_4_7_9_val]
  decide

theorem npw_2_3_4_7_9_10_val : factSum {2, 3, 4, 7, 9, 10} = 3996752 := by decide
theorem npw_2_3_4_7_9_10_dvd : 249797 ^ 1 ∣ factSum {2, 3, 4, 7, 9, 10} ∧ ¬ 249797 ^ 2 ∣ factSum {2, 3, 4, 7, 9, 10} := by
  rw [npw_2_3_4_7_9_10_val]
  decide

theorem npw_2_3_4_7_8_val : factSum {2, 3, 4, 7, 8} = 45392 := by decide
theorem npw_2_3_4_7_8_dvd : 2837 ^ 1 ∣ factSum {2, 3, 4, 7, 8} ∧ ¬ 2837 ^ 2 ∣ factSum {2, 3, 4, 7, 8} := by
  rw [npw_2_3_4_7_8_val]
  decide

theorem npw_2_3_4_7_8_10_val : factSum {2, 3, 4, 7, 8, 10} = 3674192 := by decide
theorem npw_2_3_4_7_8_10_dvd : 229637 ^ 1 ∣ factSum {2, 3, 4, 7, 8, 10} ∧ ¬ 229637 ^ 2 ∣ factSum {2, 3, 4, 7, 8, 10} := by
  rw [npw_2_3_4_7_8_10_val]
  decide

theorem npw_2_3_4_7_8_9_val : factSum {2, 3, 4, 7, 8, 9} = 408272 := by decide
theorem npw_2_3_4_7_8_9_dvd : 17 ^ 1 ∣ factSum {2, 3, 4, 7, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 7, 8, 9} := by
  rw [npw_2_3_4_7_8_9_val]
  decide

theorem npw_2_3_4_7_8_9_10_val : factSum {2, 3, 4, 7, 8, 9, 10} = 4037072 := by decide
theorem npw_2_3_4_7_8_9_10_dvd : 1493 ^ 1 ∣ factSum {2, 3, 4, 7, 8, 9, 10} ∧ ¬ 1493 ^ 2 ∣ factSum {2, 3, 4, 7, 8, 9, 10} := by
  rw [npw_2_3_4_7_8_9_10_val]
  decide

theorem npw_2_3_4_6_val : factSum {2, 3, 4, 6} = 752 := by decide
theorem npw_2_3_4_6_dvd : 47 ^ 1 ∣ factSum {2, 3, 4, 6} ∧ ¬ 47 ^ 2 ∣ factSum {2, 3, 4, 6} := by
  rw [npw_2_3_4_6_val]
  decide

theorem npw_2_3_4_6_10_val : factSum {2, 3, 4, 6, 10} = 3629552 := by decide
theorem npw_2_3_4_6_10_dvd : 37 ^ 1 ∣ factSum {2, 3, 4, 6, 10} ∧ ¬ 37 ^ 2 ∣ factSum {2, 3, 4, 6, 10} := by
  rw [npw_2_3_4_6_10_val]
  decide

theorem npw_2_3_4_6_9_val : factSum {2, 3, 4, 6, 9} = 363632 := by decide
theorem npw_2_3_4_6_9_dvd : 22727 ^ 1 ∣ factSum {2, 3, 4, 6, 9} ∧ ¬ 22727 ^ 2 ∣ factSum {2, 3, 4, 6, 9} := by
  rw [npw_2_3_4_6_9_val]
  decide

theorem npw_2_3_4_6_9_10_val : factSum {2, 3, 4, 6, 9, 10} = 3992432 := by decide
theorem npw_2_3_4_6_9_10_dvd : 19 ^ 1 ∣ factSum {2, 3, 4, 6, 9, 10} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 6, 9, 10} := by
  rw [npw_2_3_4_6_9_10_val]
  decide

theorem npw_2_3_4_6_8_val : factSum {2, 3, 4, 6, 8} = 41072 := by decide
theorem npw_2_3_4_6_8_dvd : 17 ^ 1 ∣ factSum {2, 3, 4, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 6, 8} := by
  rw [npw_2_3_4_6_8_val]
  decide

theorem npw_2_3_4_6_8_10_val : factSum {2, 3, 4, 6, 8, 10} = 3669872 := by decide
theorem npw_2_3_4_6_8_10_dvd : 347 ^ 1 ∣ factSum {2, 3, 4, 6, 8, 10} ∧ ¬ 347 ^ 2 ∣ factSum {2, 3, 4, 6, 8, 10} := by
  rw [npw_2_3_4_6_8_10_val]
  decide

theorem npw_2_3_4_6_8_9_val : factSum {2, 3, 4, 6, 8, 9} = 403952 := by decide
theorem npw_2_3_4_6_8_9_dvd : 25247 ^ 1 ∣ factSum {2, 3, 4, 6, 8, 9} ∧ ¬ 25247 ^ 2 ∣ factSum {2, 3, 4, 6, 8, 9} := by
  rw [npw_2_3_4_6_8_9_val]
  decide

theorem npw_2_3_4_6_8_9_10_val : factSum {2, 3, 4, 6, 8, 9, 10} = 4032752 := by decide
theorem npw_2_3_4_6_8_9_10_dvd : 307 ^ 1 ∣ factSum {2, 3, 4, 6, 8, 9, 10} ∧ ¬ 307 ^ 2 ∣ factSum {2, 3, 4, 6, 8, 9, 10} := by
  rw [npw_2_3_4_6_8_9_10_val]
  decide

theorem npw_2_3_4_6_7_val : factSum {2, 3, 4, 6, 7} = 5792 := by decide
theorem npw_2_3_4_6_7_dvd : 181 ^ 1 ∣ factSum {2, 3, 4, 6, 7} ∧ ¬ 181 ^ 2 ∣ factSum {2, 3, 4, 6, 7} := by
  rw [npw_2_3_4_6_7_val]
  decide

theorem npw_2_3_4_6_7_10_val : factSum {2, 3, 4, 6, 7, 10} = 3634592 := by decide
theorem npw_2_3_4_6_7_10_dvd : 13 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 10} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 10} := by
  rw [npw_2_3_4_6_7_10_val]
  decide

theorem npw_2_3_4_6_7_9_val : factSum {2, 3, 4, 6, 7, 9} = 368672 := by decide
theorem npw_2_3_4_6_7_9_dvd : 41 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 9} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 9} := by
  rw [npw_2_3_4_6_7_9_val]
  decide

theorem npw_2_3_4_6_7_9_10_val : factSum {2, 3, 4, 6, 7, 9, 10} = 3997472 := by decide
theorem npw_2_3_4_6_7_9_10_dvd : 53 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 9, 10} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 9, 10} := by
  rw [npw_2_3_4_6_7_9_10_val]
  decide

theorem npw_2_3_4_6_7_8_val : factSum {2, 3, 4, 6, 7, 8} = 46112 := by decide
theorem npw_2_3_4_6_7_8_dvd : 11 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8} := by
  rw [npw_2_3_4_6_7_8_val]
  decide

theorem npw_2_3_4_6_7_8_10_val : factSum {2, 3, 4, 6, 7, 8, 10} = 3674912 := by decide
theorem npw_2_3_4_6_7_8_10_dvd : 41 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8, 10} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8, 10} := by
  rw [npw_2_3_4_6_7_8_10_val]
  decide

theorem npw_2_3_4_6_7_8_9_val : factSum {2, 3, 4, 6, 7, 8, 9} = 408992 := by decide
theorem npw_2_3_4_6_7_8_9_dvd : 12781 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8, 9} ∧ ¬ 12781 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8, 9} := by
  rw [npw_2_3_4_6_7_8_9_val]
  decide

theorem npw_2_3_4_6_7_8_9_10_val : factSum {2, 3, 4, 6, 7, 8, 9, 10} = 4037792 := by decide
theorem npw_2_3_4_6_7_8_9_10_dvd : 11 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8, 9, 10} := by
  rw [npw_2_3_4_6_7_8_9_10_val]
  decide

theorem npw_2_3_4_5_val : factSum {2, 3, 4, 5} = 152 := by decide
theorem npw_2_3_4_5_dvd : 19 ^ 1 ∣ factSum {2, 3, 4, 5} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5} := by
  rw [npw_2_3_4_5_val]
  decide

theorem npw_2_3_4_5_10_val : factSum {2, 3, 4, 5, 10} = 3628952 := by decide
theorem npw_2_3_4_5_10_dvd : 71 ^ 1 ∣ factSum {2, 3, 4, 5, 10} ∧ ¬ 71 ^ 2 ∣ factSum {2, 3, 4, 5, 10} := by
  rw [npw_2_3_4_5_10_val]
  decide

theorem npw_2_3_4_5_9_val : factSum {2, 3, 4, 5, 9} = 363032 := by decide
theorem npw_2_3_4_5_9_dvd : 23 ^ 1 ∣ factSum {2, 3, 4, 5, 9} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 4, 5, 9} := by
  rw [npw_2_3_4_5_9_val]
  decide

theorem npw_2_3_4_5_9_10_val : factSum {2, 3, 4, 5, 9, 10} = 3991832 := by decide
theorem npw_2_3_4_5_9_10_dvd : 13 ^ 1 ∣ factSum {2, 3, 4, 5, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 5, 9, 10} := by
  rw [npw_2_3_4_5_9_10_val]
  decide

theorem npw_2_3_4_5_8_val : factSum {2, 3, 4, 5, 8} = 40472 := by decide
theorem npw_2_3_4_5_8_dvd : 5059 ^ 1 ∣ factSum {2, 3, 4, 5, 8} ∧ ¬ 5059 ^ 2 ∣ factSum {2, 3, 4, 5, 8} := by
  rw [npw_2_3_4_5_8_val]
  decide

theorem npw_2_3_4_5_8_10_val : factSum {2, 3, 4, 5, 8, 10} = 3669272 := by decide
theorem npw_2_3_4_5_8_10_dvd : 61 ^ 1 ∣ factSum {2, 3, 4, 5, 8, 10} ∧ ¬ 61 ^ 2 ∣ factSum {2, 3, 4, 5, 8, 10} := by
  rw [npw_2_3_4_5_8_10_val]
  decide

theorem npw_2_3_4_5_8_9_val : factSum {2, 3, 4, 5, 8, 9} = 403352 := by decide
theorem npw_2_3_4_5_8_9_dvd : 127 ^ 1 ∣ factSum {2, 3, 4, 5, 8, 9} ∧ ¬ 127 ^ 2 ∣ factSum {2, 3, 4, 5, 8, 9} := by
  rw [npw_2_3_4_5_8_9_val]
  decide

theorem npw_2_3_4_5_8_9_10_val : factSum {2, 3, 4, 5, 8, 9, 10} = 4032152 := by decide
theorem npw_2_3_4_5_8_9_10_dvd : 701 ^ 1 ∣ factSum {2, 3, 4, 5, 8, 9, 10} ∧ ¬ 701 ^ 2 ∣ factSum {2, 3, 4, 5, 8, 9, 10} := by
  rw [npw_2_3_4_5_8_9_10_val]
  decide

theorem npw_2_3_4_5_7_val : factSum {2, 3, 4, 5, 7} = 5192 := by decide
theorem npw_2_3_4_5_7_dvd : 11 ^ 1 ∣ factSum {2, 3, 4, 5, 7} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 5, 7} := by
  rw [npw_2_3_4_5_7_val]
  decide

theorem npw_2_3_4_5_7_10_val : factSum {2, 3, 4, 5, 7, 10} = 3633992 := by decide
theorem npw_2_3_4_5_7_10_dvd : 37 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 10} ∧ ¬ 37 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 10} := by
  rw [npw_2_3_4_5_7_10_val]
  decide

theorem npw_2_3_4_5_7_9_val : factSum {2, 3, 4, 5, 7, 9} = 368072 := by decide
theorem npw_2_3_4_5_7_9_dvd : 139 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 9} ∧ ¬ 139 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 9} := by
  rw [npw_2_3_4_5_7_9_val]
  decide

theorem npw_2_3_4_5_7_9_10_val : factSum {2, 3, 4, 5, 7, 9, 10} = 3996872 := by decide
theorem npw_2_3_4_5_7_9_10_dvd : 4129 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 9, 10} ∧ ¬ 4129 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 9, 10} := by
  rw [npw_2_3_4_5_7_9_10_val]
  decide

theorem npw_2_3_4_5_7_8_val : factSum {2, 3, 4, 5, 7, 8} = 45512 := by decide
theorem npw_2_3_4_5_7_8_dvd : 5689 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8} ∧ ¬ 5689 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8} := by
  rw [npw_2_3_4_5_7_8_val]
  decide

theorem npw_2_3_4_5_7_8_10_val : factSum {2, 3, 4, 5, 7, 8, 10} = 3674312 := by decide
theorem npw_2_3_4_5_7_8_10_dvd : 17 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8, 10} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8, 10} := by
  rw [npw_2_3_4_5_7_8_10_val]
  decide

theorem npw_2_3_4_5_7_8_9_val : factSum {2, 3, 4, 5, 7, 8, 9} = 408392 := by decide
theorem npw_2_3_4_5_7_8_9_dvd : 71 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8, 9} ∧ ¬ 71 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8, 9} := by
  rw [npw_2_3_4_5_7_8_9_val]
  decide

theorem npw_2_3_4_5_7_8_9_10_val : factSum {2, 3, 4, 5, 7, 8, 9, 10} = 4037192 := by decide
theorem npw_2_3_4_5_7_8_9_10_dvd : 31 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8, 9, 10} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8, 9, 10} := by
  rw [npw_2_3_4_5_7_8_9_10_val]
  decide

theorem npw_2_3_4_5_6_val : factSum {2, 3, 4, 5, 6} = 872 := by decide
theorem npw_2_3_4_5_6_dvd : 109 ^ 1 ∣ factSum {2, 3, 4, 5, 6} ∧ ¬ 109 ^ 2 ∣ factSum {2, 3, 4, 5, 6} := by
  rw [npw_2_3_4_5_6_val]
  decide

theorem npw_2_3_4_5_6_10_val : factSum {2, 3, 4, 5, 6, 10} = 3629672 := by decide
theorem npw_2_3_4_5_6_10_dvd : 453709 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 10} ∧ ¬ 453709 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 10} := by
  rw [npw_2_3_4_5_6_10_val]
  decide

theorem npw_2_3_4_5_6_9_val : factSum {2, 3, 4, 5, 6, 9} = 363752 := by decide
theorem npw_2_3_4_5_6_9_dvd : 41 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 9} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 9} := by
  rw [npw_2_3_4_5_6_9_val]
  decide

theorem npw_2_3_4_5_6_9_10_val : factSum {2, 3, 4, 5, 6, 9, 10} = 3992552 := by decide
theorem npw_2_3_4_5_6_9_10_dvd : 17 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 9, 10} := by
  rw [npw_2_3_4_5_6_9_10_val]
  decide

theorem npw_2_3_4_5_6_8_val : factSum {2, 3, 4, 5, 6, 8} = 41192 := by decide
theorem npw_2_3_4_5_6_8_dvd : 19 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8} := by
  rw [npw_2_3_4_5_6_8_val]
  decide

theorem npw_2_3_4_5_6_8_10_val : factSum {2, 3, 4, 5, 6, 8, 10} = 3669992 := by decide
theorem npw_2_3_4_5_6_8_10_dvd : 41 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8, 10} ∧ ¬ 41 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8, 10} := by
  rw [npw_2_3_4_5_6_8_10_val]
  decide

theorem npw_2_3_4_5_6_8_9_val : factSum {2, 3, 4, 5, 6, 8, 9} = 404072 := by decide
theorem npw_2_3_4_5_6_8_9_dvd : 53 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8, 9} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8, 9} := by
  rw [npw_2_3_4_5_6_8_9_val]
  decide

theorem npw_2_3_4_5_6_8_9_10_val : factSum {2, 3, 4, 5, 6, 8, 9, 10} = 4032872 := by decide
theorem npw_2_3_4_5_6_8_9_10_dvd : 97 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8, 9, 10} ∧ ¬ 97 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8, 9, 10} := by
  rw [npw_2_3_4_5_6_8_9_10_val]
  decide

theorem npw_2_3_4_5_6_7_val : factSum {2, 3, 4, 5, 6, 7} = 5912 := by decide
theorem npw_2_3_4_5_6_7_dvd : 739 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7} ∧ ¬ 739 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7} := by
  rw [npw_2_3_4_5_6_7_val]
  decide

theorem npw_2_3_4_5_6_7_10_val : factSum {2, 3, 4, 5, 6, 7, 10} = 3634712 := by decide
theorem npw_2_3_4_5_6_7_10_dvd : 239 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 10} ∧ ¬ 239 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 10} := by
  rw [npw_2_3_4_5_6_7_10_val]
  decide

theorem npw_2_3_4_5_6_7_9_val : factSum {2, 3, 4, 5, 6, 7, 9} = 368792 := by decide
theorem npw_2_3_4_5_6_7_9_dvd : 46099 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 9} ∧ ¬ 46099 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 9} := by
  rw [npw_2_3_4_5_6_7_9_val]
  decide

theorem npw_2_3_4_5_6_7_9_10_val : factSum {2, 3, 4, 5, 6, 7, 9, 10} = 3997592 := by decide
theorem npw_2_3_4_5_6_7_9_10_dvd : 29 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 9, 10} ∧ ¬ 29 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 9, 10} := by
  rw [npw_2_3_4_5_6_7_9_10_val]
  decide

theorem npw_2_3_4_5_6_7_8_val : factSum {2, 3, 4, 5, 6, 7, 8} = 46232 := by decide
theorem npw_2_3_4_5_6_7_8_dvd : 5779 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8} ∧ ¬ 5779 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8} := by
  rw [npw_2_3_4_5_6_7_8_val]
  decide

theorem npw_2_3_4_5_6_7_8_10_val : factSum {2, 3, 4, 5, 6, 7, 8, 10} = 3675032 := by decide
theorem npw_2_3_4_5_6_7_8_10_dvd : 23 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 10} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 10} := by
  rw [npw_2_3_4_5_6_7_8_10_val]
  decide

theorem npw_2_3_4_5_6_7_8_9_val : factSum {2, 3, 4, 5, 6, 7, 8, 9} = 409112 := by decide
theorem npw_2_3_4_5_6_7_8_9_dvd : 11 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9} := by
  rw [npw_2_3_4_5_6_7_8_9_val]
  decide

theorem npw_2_3_4_5_6_7_8_9_10_val : factSum {2, 3, 4, 5, 6, 7, 8, 9, 10} = 4037912 := by decide
theorem npw_2_3_4_5_6_7_8_9_10_dvd : 71 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  rw [npw_2_3_4_5_6_7_8_9_10_val]
  decide

theorem npw_1_10_val : factSum {1, 10} = 3628801 := by decide
theorem npw_1_10_dvd : 11 ^ 1 ∣ factSum {1, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 10} := by
  rw [npw_1_10_val]
  decide

theorem npw_1_9_val : factSum {1, 9} = 362881 := by decide
theorem npw_1_9_dvd : 19 ^ 1 ∣ factSum {1, 9} ∧ ¬ 19 ^ 2 ∣ factSum {1, 9} := by
  rw [npw_1_9_val]
  decide

theorem npw_1_9_10_val : factSum {1, 9, 10} = 3991681 := by decide
theorem npw_1_9_10_dvd : 3991681 ^ 1 ∣ factSum {1, 9, 10} ∧ ¬ 3991681 ^ 2 ∣ factSum {1, 9, 10} := by
  rw [npw_1_9_10_val]
  decide

theorem npw_1_8_val : factSum {1, 8} = 40321 := by decide
theorem npw_1_8_dvd : 61 ^ 1 ∣ factSum {1, 8} ∧ ¬ 61 ^ 2 ∣ factSum {1, 8} := by
  rw [npw_1_8_val]
  decide

theorem npw_1_8_10_val : factSum {1, 8, 10} = 3669121 := by decide
theorem npw_1_8_10_dvd : 23 ^ 1 ∣ factSum {1, 8, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 8, 10} := by
  rw [npw_1_8_10_val]
  decide

theorem npw_1_8_9_val : factSum {1, 8, 9} = 403201 := by decide
theorem npw_1_8_9_dvd : 191 ^ 1 ∣ factSum {1, 8, 9} ∧ ¬ 191 ^ 2 ∣ factSum {1, 8, 9} := by
  rw [npw_1_8_9_val]
  decide

theorem npw_1_8_9_10_val : factSum {1, 8, 9, 10} = 4032001 := by decide
theorem npw_1_8_9_10_dvd : 37 ^ 1 ∣ factSum {1, 8, 9, 10} ∧ ¬ 37 ^ 2 ∣ factSum {1, 8, 9, 10} := by
  rw [npw_1_8_9_10_val]
  decide

theorem npw_1_7_10_val : factSum {1, 7, 10} = 3633841 := by decide
theorem npw_1_7_10_dvd : 1087 ^ 1 ∣ factSum {1, 7, 10} ∧ ¬ 1087 ^ 2 ∣ factSum {1, 7, 10} := by
  rw [npw_1_7_10_val]
  decide

theorem npw_1_7_9_val : factSum {1, 7, 9} = 367921 := by decide
theorem npw_1_7_9_dvd : 97 ^ 1 ∣ factSum {1, 7, 9} ∧ ¬ 97 ^ 2 ∣ factSum {1, 7, 9} := by
  rw [npw_1_7_9_val]
  decide

theorem npw_1_7_9_10_val : factSum {1, 7, 9, 10} = 3996721 := by decide
theorem npw_1_7_9_10_dvd : 41 ^ 1 ∣ factSum {1, 7, 9, 10} ∧ ¬ 41 ^ 2 ∣ factSum {1, 7, 9, 10} := by
  rw [npw_1_7_9_10_val]
  decide

theorem npw_1_7_8_val : factSum {1, 7, 8} = 45361 := by decide
theorem npw_1_7_8_dvd : 45361 ^ 1 ∣ factSum {1, 7, 8} ∧ ¬ 45361 ^ 2 ∣ factSum {1, 7, 8} := by
  rw [npw_1_7_8_val]
  decide

theorem npw_1_7_8_10_val : factSum {1, 7, 8, 10} = 3674161 := by decide
theorem npw_1_7_8_10_dvd : 83 ^ 1 ∣ factSum {1, 7, 8, 10} ∧ ¬ 83 ^ 2 ∣ factSum {1, 7, 8, 10} := by
  rw [npw_1_7_8_10_val]
  decide

theorem npw_1_7_8_9_val : factSum {1, 7, 8, 9} = 408241 := by decide
theorem npw_1_7_8_9_dvd : 408241 ^ 1 ∣ factSum {1, 7, 8, 9} ∧ ¬ 408241 ^ 2 ∣ factSum {1, 7, 8, 9} := by
  rw [npw_1_7_8_9_val]
  decide

theorem npw_1_7_8_9_10_val : factSum {1, 7, 8, 9, 10} = 4037041 := by decide
theorem npw_1_7_8_9_10_dvd : 61 ^ 1 ∣ factSum {1, 7, 8, 9, 10} ∧ ¬ 61 ^ 2 ∣ factSum {1, 7, 8, 9, 10} := by
  rw [npw_1_7_8_9_10_val]
  decide

theorem npw_1_6_val : factSum {1, 6} = 721 := by decide
theorem npw_1_6_dvd : 7 ^ 1 ∣ factSum {1, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6} := by
  rw [npw_1_6_val]
  decide

theorem npw_1_6_10_val : factSum {1, 6, 10} = 3629521 := by decide
theorem npw_1_6_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 10} := by
  rw [npw_1_6_10_val]
  decide

theorem npw_1_6_9_val : factSum {1, 6, 9} = 363601 := by decide
theorem npw_1_6_9_dvd : 7 ^ 1 ∣ factSum {1, 6, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 9} := by
  rw [npw_1_6_9_val]
  decide

theorem npw_1_6_9_10_val : factSum {1, 6, 9, 10} = 3992401 := by decide
theorem npw_1_6_9_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 9, 10} := by
  rw [npw_1_6_9_10_val]
  decide

theorem npw_1_6_8_val : factSum {1, 6, 8} = 41041 := by decide
theorem npw_1_6_8_dvd : 7 ^ 1 ∣ factSum {1, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8} := by
  rw [npw_1_6_8_val]
  decide

theorem npw_1_6_8_10_val : factSum {1, 6, 8, 10} = 3669841 := by decide
theorem npw_1_6_8_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8, 10} := by
  rw [npw_1_6_8_10_val]
  decide

theorem npw_1_6_8_9_val : factSum {1, 6, 8, 9} = 403921 := by decide
theorem npw_1_6_8_9_dvd : 7 ^ 1 ∣ factSum {1, 6, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8, 9} := by
  rw [npw_1_6_8_9_val]
  decide

theorem npw_1_6_8_9_10_val : factSum {1, 6, 8, 9, 10} = 4032721 := by decide
theorem npw_1_6_8_9_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8, 9, 10} := by
  rw [npw_1_6_8_9_10_val]
  decide

theorem npw_1_6_7_val : factSum {1, 6, 7} = 5761 := by decide
theorem npw_1_6_7_dvd : 7 ^ 1 ∣ factSum {1, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7} := by
  rw [npw_1_6_7_val]
  decide

theorem npw_1_6_7_10_val : factSum {1, 6, 7, 10} = 3634561 := by decide
theorem npw_1_6_7_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 10} := by
  rw [npw_1_6_7_10_val]
  decide

theorem npw_1_6_7_9_val : factSum {1, 6, 7, 9} = 368641 := by decide
theorem npw_1_6_7_9_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 9} := by
  rw [npw_1_6_7_9_val]
  decide

theorem npw_1_6_7_9_10_val : factSum {1, 6, 7, 9, 10} = 3997441 := by decide
theorem npw_1_6_7_9_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 9, 10} := by
  rw [npw_1_6_7_9_10_val]
  decide

theorem npw_1_6_7_8_val : factSum {1, 6, 7, 8} = 46081 := by decide
theorem npw_1_6_7_8_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8} := by
  rw [npw_1_6_7_8_val]
  decide

theorem npw_1_6_7_8_10_val : factSum {1, 6, 7, 8, 10} = 3674881 := by decide
theorem npw_1_6_7_8_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8, 10} := by
  rw [npw_1_6_7_8_10_val]
  decide

theorem npw_1_6_7_8_9_val : factSum {1, 6, 7, 8, 9} = 408961 := by decide
theorem npw_1_6_7_8_9_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8, 9} := by
  rw [npw_1_6_7_8_9_val]
  decide

theorem npw_1_6_7_8_9_10_val : factSum {1, 6, 7, 8, 9, 10} = 4037761 := by decide
theorem npw_1_6_7_8_9_10_dvd : 7 ^ 1 ∣ factSum {1, 6, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8, 9, 10} := by
  rw [npw_1_6_7_8_9_10_val]
  decide

theorem npw_1_5_10_val : factSum {1, 5, 10} = 3628921 := by decide
theorem npw_1_5_10_dvd : 67 ^ 1 ∣ factSum {1, 5, 10} ∧ ¬ 67 ^ 2 ∣ factSum {1, 5, 10} := by
  rw [npw_1_5_10_val]
  decide

theorem npw_1_5_9_val : factSum {1, 5, 9} = 363001 := by decide
theorem npw_1_5_9_dvd : 17 ^ 1 ∣ factSum {1, 5, 9} ∧ ¬ 17 ^ 2 ∣ factSum {1, 5, 9} := by
  rw [npw_1_5_9_val]
  decide

theorem npw_1_5_9_10_val : factSum {1, 5, 9, 10} = 3991801 := by decide
theorem npw_1_5_9_10_dvd : 11 ^ 1 ∣ factSum {1, 5, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 5, 9, 10} := by
  rw [npw_1_5_9_10_val]
  decide

theorem npw_1_5_8_val : factSum {1, 5, 8} = 40441 := by decide
theorem npw_1_5_8_dvd : 37 ^ 1 ∣ factSum {1, 5, 8} ∧ ¬ 37 ^ 2 ∣ factSum {1, 5, 8} := by
  rw [npw_1_5_8_val]
  decide

theorem npw_1_5_8_10_val : factSum {1, 5, 8, 10} = 3669241 := by decide
theorem npw_1_5_8_10_dvd : 3669241 ^ 1 ∣ factSum {1, 5, 8, 10} ∧ ¬ 3669241 ^ 2 ∣ factSum {1, 5, 8, 10} := by
  rw [npw_1_5_8_10_val]
  decide

theorem npw_1_5_8_9_val : factSum {1, 5, 8, 9} = 403321 := by decide
theorem npw_1_5_8_9_dvd : 151 ^ 1 ∣ factSum {1, 5, 8, 9} ∧ ¬ 151 ^ 2 ∣ factSum {1, 5, 8, 9} := by
  rw [npw_1_5_8_9_val]
  decide

theorem npw_1_5_8_9_10_val : factSum {1, 5, 8, 9, 10} = 4032121 := by decide
theorem npw_1_5_8_9_10_dvd : 1163 ^ 1 ∣ factSum {1, 5, 8, 9, 10} ∧ ¬ 1163 ^ 2 ∣ factSum {1, 5, 8, 9, 10} := by
  rw [npw_1_5_8_9_10_val]
  decide

theorem npw_1_5_7_val : factSum {1, 5, 7} = 5161 := by decide
theorem npw_1_5_7_dvd : 13 ^ 1 ∣ factSum {1, 5, 7} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 7} := by
  rw [npw_1_5_7_val]
  decide

theorem npw_1_5_7_10_val : factSum {1, 5, 7, 10} = 3633961 := by decide
theorem npw_1_5_7_10_dvd : 149 ^ 1 ∣ factSum {1, 5, 7, 10} ∧ ¬ 149 ^ 2 ∣ factSum {1, 5, 7, 10} := by
  rw [npw_1_5_7_10_val]
  decide

theorem npw_1_5_7_9_val : factSum {1, 5, 7, 9} = 368041 := by decide
theorem npw_1_5_7_9_dvd : 113 ^ 1 ∣ factSum {1, 5, 7, 9} ∧ ¬ 113 ^ 2 ∣ factSum {1, 5, 7, 9} := by
  rw [npw_1_5_7_9_val]
  decide

theorem npw_1_5_7_9_10_val : factSum {1, 5, 7, 9, 10} = 3996841 := by decide
theorem npw_1_5_7_9_10_dvd : 419 ^ 1 ∣ factSum {1, 5, 7, 9, 10} ∧ ¬ 419 ^ 2 ∣ factSum {1, 5, 7, 9, 10} := by
  rw [npw_1_5_7_9_10_val]
  decide

theorem npw_1_5_7_8_val : factSum {1, 5, 7, 8} = 45481 := by decide
theorem npw_1_5_7_8_dvd : 45481 ^ 1 ∣ factSum {1, 5, 7, 8} ∧ ¬ 45481 ^ 2 ∣ factSum {1, 5, 7, 8} := by
  rw [npw_1_5_7_8_val]
  decide

theorem npw_1_5_7_8_10_val : factSum {1, 5, 7, 8, 10} = 3674281 := by decide
theorem npw_1_5_7_8_10_dvd : 13 ^ 1 ∣ factSum {1, 5, 7, 8, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 7, 8, 10} := by
  rw [npw_1_5_7_8_10_val]
  decide

theorem npw_1_5_7_8_9_val : factSum {1, 5, 7, 8, 9} = 408361 := by decide
theorem npw_1_5_7_8_9_dvd : 408361 ^ 1 ∣ factSum {1, 5, 7, 8, 9} ∧ ¬ 408361 ^ 2 ∣ factSum {1, 5, 7, 8, 9} := by
  rw [npw_1_5_7_8_9_val]
  decide

theorem npw_1_5_7_8_9_10_val : factSum {1, 5, 7, 8, 9, 10} = 4037161 := by decide
theorem npw_1_5_7_8_9_10_dvd : 4201 ^ 1 ∣ factSum {1, 5, 7, 8, 9, 10} ∧ ¬ 4201 ^ 2 ∣ factSum {1, 5, 7, 8, 9, 10} := by
  rw [npw_1_5_7_8_9_10_val]
  decide

theorem npw_1_5_6_10_val : factSum {1, 5, 6, 10} = 3629641 := by decide
theorem npw_1_5_6_10_dvd : 821 ^ 1 ∣ factSum {1, 5, 6, 10} ∧ ¬ 821 ^ 2 ∣ factSum {1, 5, 6, 10} := by
  rw [npw_1_5_6_10_val]
  decide

theorem npw_1_5_6_9_val : factSum {1, 5, 6, 9} = 363721 := by decide
theorem npw_1_5_6_9_dvd : 557 ^ 1 ∣ factSum {1, 5, 6, 9} ∧ ¬ 557 ^ 2 ∣ factSum {1, 5, 6, 9} := by
  rw [npw_1_5_6_9_val]
  decide

theorem npw_1_5_6_9_10_val : factSum {1, 5, 6, 9, 10} = 3992521 := by decide
theorem npw_1_5_6_9_10_dvd : 13 ^ 1 ∣ factSum {1, 5, 6, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 6, 9, 10} := by
  rw [npw_1_5_6_9_10_val]
  decide

theorem npw_1_5_6_8_val : factSum {1, 5, 6, 8} = 41161 := by decide
theorem npw_1_5_6_8_dvd : 41161 ^ 1 ∣ factSum {1, 5, 6, 8} ∧ ¬ 41161 ^ 2 ∣ factSum {1, 5, 6, 8} := by
  rw [npw_1_5_6_8_val]
  decide

theorem npw_1_5_6_8_10_val : factSum {1, 5, 6, 8, 10} = 3669961 := by decide
theorem npw_1_5_6_8_10_dvd : 3669961 ^ 1 ∣ factSum {1, 5, 6, 8, 10} ∧ ¬ 3669961 ^ 2 ∣ factSum {1, 5, 6, 8, 10} := by
  rw [npw_1_5_6_8_10_val]
  decide

theorem npw_1_5_6_8_9_val : factSum {1, 5, 6, 8, 9} = 404041 := by decide
theorem npw_1_5_6_8_9_dvd : 11 ^ 1 ∣ factSum {1, 5, 6, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 5, 6, 8, 9} := by
  rw [npw_1_5_6_8_9_val]
  decide

theorem npw_1_5_6_8_9_10_val : factSum {1, 5, 6, 8, 9, 10} = 4032841 := by decide
theorem npw_1_5_6_8_9_10_dvd : 43 ^ 1 ∣ factSum {1, 5, 6, 8, 9, 10} ∧ ¬ 43 ^ 2 ∣ factSum {1, 5, 6, 8, 9, 10} := by
  rw [npw_1_5_6_8_9_10_val]
  decide

theorem npw_1_5_6_7_val : factSum {1, 5, 6, 7} = 5881 := by decide
theorem npw_1_5_6_7_dvd : 5881 ^ 1 ∣ factSum {1, 5, 6, 7} ∧ ¬ 5881 ^ 2 ∣ factSum {1, 5, 6, 7} := by
  rw [npw_1_5_6_7_val]
  decide

theorem npw_1_5_6_7_10_val : factSum {1, 5, 6, 7, 10} = 3634681 := by decide
theorem npw_1_5_6_7_10_dvd : 19 ^ 1 ∣ factSum {1, 5, 6, 7, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 5, 6, 7, 10} := by
  rw [npw_1_5_6_7_10_val]
  decide

theorem npw_1_5_6_7_9_val : factSum {1, 5, 6, 7, 9} = 368761 := by decide
theorem npw_1_5_6_7_9_dvd : 499 ^ 1 ∣ factSum {1, 5, 6, 7, 9} ∧ ¬ 499 ^ 2 ∣ factSum {1, 5, 6, 7, 9} := by
  rw [npw_1_5_6_7_9_val]
  decide

theorem npw_1_5_6_7_9_10_val : factSum {1, 5, 6, 7, 9, 10} = 3997561 := by decide
theorem npw_1_5_6_7_9_10_dvd : 23 ^ 1 ∣ factSum {1, 5, 6, 7, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 5, 6, 7, 9, 10} := by
  rw [npw_1_5_6_7_9_10_val]
  decide

theorem npw_1_5_6_7_8_val : factSum {1, 5, 6, 7, 8} = 46201 := by decide
theorem npw_1_5_6_7_8_dvd : 47 ^ 1 ∣ factSum {1, 5, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 5, 6, 7, 8} := by
  rw [npw_1_5_6_7_8_val]
  decide

theorem npw_1_5_6_7_8_10_val : factSum {1, 5, 6, 7, 8, 10} = 3675001 := by decide
theorem npw_1_5_6_7_8_10_dvd : 11 ^ 1 ∣ factSum {1, 5, 6, 7, 8, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 5, 6, 7, 8, 10} := by
  rw [npw_1_5_6_7_8_10_val]
  decide

theorem npw_1_5_6_7_8_9_val : factSum {1, 5, 6, 7, 8, 9} = 409081 := by decide
theorem npw_1_5_6_7_8_9_dvd : 409081 ^ 1 ∣ factSum {1, 5, 6, 7, 8, 9} ∧ ¬ 409081 ^ 2 ∣ factSum {1, 5, 6, 7, 8, 9} := by
  rw [npw_1_5_6_7_8_9_val]
  decide

theorem npw_1_5_6_7_8_9_10_val : factSum {1, 5, 6, 7, 8, 9, 10} = 4037881 := by decide
theorem npw_1_5_6_7_8_9_10_dvd : 4037881 ^ 1 ∣ factSum {1, 5, 6, 7, 8, 9, 10} ∧ ¬ 4037881 ^ 2 ∣ factSum {1, 5, 6, 7, 8, 9, 10} := by
  rw [npw_1_5_6_7_8_9_10_val]
  decide

theorem npw_1_4_10_val : factSum {1, 4, 10} = 3628825 := by decide
theorem npw_1_4_10_dvd : 23 ^ 1 ∣ factSum {1, 4, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 4, 10} := by
  rw [npw_1_4_10_val]
  decide

theorem npw_1_4_8_9_10_val : factSum {1, 4, 8, 9, 10} = 4032025 := by decide
theorem npw_1_4_8_9_10_dvd : 161281 ^ 1 ∣ factSum {1, 4, 8, 9, 10} ∧ ¬ 161281 ^ 2 ∣ factSum {1, 4, 8, 9, 10} := by
  rw [npw_1_4_8_9_10_val]
  decide

theorem npw_1_4_6_9_val : factSum {1, 4, 6, 9} = 363625 := by decide
theorem npw_1_4_6_9_dvd : 2909 ^ 1 ∣ factSum {1, 4, 6, 9} ∧ ¬ 2909 ^ 2 ∣ factSum {1, 4, 6, 9} := by
  rw [npw_1_4_6_9_val]
  decide

theorem npw_1_4_6_9_10_val : factSum {1, 4, 6, 9, 10} = 3992425 := by decide
theorem npw_1_4_6_9_10_dvd : 159697 ^ 1 ∣ factSum {1, 4, 6, 9, 10} ∧ ¬ 159697 ^ 2 ∣ factSum {1, 4, 6, 9, 10} := by
  rw [npw_1_4_6_9_10_val]
  decide

theorem npw_1_4_5_9_val : factSum {1, 4, 5, 9} = 363025 := by decide
theorem npw_1_4_5_9_dvd : 13 ^ 1 ∣ factSum {1, 4, 5, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 4, 5, 9} := by
  rw [npw_1_4_5_9_val]
  decide

theorem npw_1_4_5_9_10_val : factSum {1, 4, 5, 9, 10} = 3991825 := by decide
theorem npw_1_4_5_9_10_dvd : 159673 ^ 1 ∣ factSum {1, 4, 5, 9, 10} ∧ ¬ 159673 ^ 2 ∣ factSum {1, 4, 5, 9, 10} := by
  rw [npw_1_4_5_9_10_val]
  decide

theorem npw_1_4_5_6_7_8_10_val : factSum {1, 4, 5, 6, 7, 8, 10} = 3675025 := by decide
theorem npw_1_4_5_6_7_8_10_dvd : 29 ^ 1 ∣ factSum {1, 4, 5, 6, 7, 8, 10} ∧ ¬ 29 ^ 2 ∣ factSum {1, 4, 5, 6, 7, 8, 10} := by
  rw [npw_1_4_5_6_7_8_10_val]
  decide

theorem npw_1_3_val : factSum {1, 3} = 7 := by decide
theorem npw_1_3_dvd : 7 ^ 1 ∣ factSum {1, 3} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3} := by
  rw [npw_1_3_val]
  decide

theorem npw_1_3_10_val : factSum {1, 3, 10} = 3628807 := by decide
theorem npw_1_3_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 10} := by
  rw [npw_1_3_10_val]
  decide

theorem npw_1_3_9_val : factSum {1, 3, 9} = 362887 := by decide
theorem npw_1_3_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 9} := by
  rw [npw_1_3_9_val]
  decide

theorem npw_1_3_9_10_val : factSum {1, 3, 9, 10} = 3991687 := by decide
theorem npw_1_3_9_10_dvd : 81463 ^ 1 ∣ factSum {1, 3, 9, 10} ∧ ¬ 81463 ^ 2 ∣ factSum {1, 3, 9, 10} := by
  rw [npw_1_3_9_10_val]
  decide

theorem npw_1_3_8_val : factSum {1, 3, 8} = 40327 := by decide
theorem npw_1_3_8_dvd : 823 ^ 1 ∣ factSum {1, 3, 8} ∧ ¬ 823 ^ 2 ∣ factSum {1, 3, 8} := by
  rw [npw_1_3_8_val]
  decide

theorem npw_1_3_8_10_val : factSum {1, 3, 8, 10} = 3669127 := by decide
theorem npw_1_3_8_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 8, 10} := by
  rw [npw_1_3_8_10_val]
  decide

theorem npw_1_3_8_9_val : factSum {1, 3, 8, 9} = 403207 := by decide
theorem npw_1_3_8_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 8, 9} := by
  rw [npw_1_3_8_9_val]
  decide

theorem npw_1_3_8_9_10_val : factSum {1, 3, 8, 9, 10} = 4032007 := by decide
theorem npw_1_3_8_9_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 8, 9, 10} := by
  rw [npw_1_3_8_9_10_val]
  decide

theorem npw_1_3_7_val : factSum {1, 3, 7} = 5047 := by decide
theorem npw_1_3_7_dvd : 103 ^ 1 ∣ factSum {1, 3, 7} ∧ ¬ 103 ^ 2 ∣ factSum {1, 3, 7} := by
  rw [npw_1_3_7_val]
  decide

theorem npw_1_3_7_10_val : factSum {1, 3, 7, 10} = 3633847 := by decide
theorem npw_1_3_7_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 10} := by
  rw [npw_1_3_7_10_val]
  decide

theorem npw_1_3_7_9_val : factSum {1, 3, 7, 9} = 367927 := by decide
theorem npw_1_3_7_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 9} := by
  rw [npw_1_3_7_9_val]
  decide

theorem npw_1_3_7_9_10_val : factSum {1, 3, 7, 9, 10} = 3996727 := by decide
theorem npw_1_3_7_9_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 7, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 9, 10} := by
  rw [npw_1_3_7_9_10_val]
  decide

theorem npw_1_3_7_8_val : factSum {1, 3, 7, 8} = 45367 := by decide
theorem npw_1_3_7_8_dvd : 7 ^ 1 ∣ factSum {1, 3, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8} := by
  rw [npw_1_3_7_8_val]
  decide

theorem npw_1_3_7_8_10_val : factSum {1, 3, 7, 8, 10} = 3674167 := by decide
theorem npw_1_3_7_8_10_dvd : 167 ^ 1 ∣ factSum {1, 3, 7, 8, 10} ∧ ¬ 167 ^ 2 ∣ factSum {1, 3, 7, 8, 10} := by
  rw [npw_1_3_7_8_10_val]
  decide

theorem npw_1_3_7_8_9_val : factSum {1, 3, 7, 8, 9} = 408247 := by decide
theorem npw_1_3_7_8_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8, 9} := by
  rw [npw_1_3_7_8_9_val]
  decide

theorem npw_1_3_7_8_9_10_val : factSum {1, 3, 7, 8, 9, 10} = 4037047 := by decide
theorem npw_1_3_7_8_9_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8, 9, 10} := by
  rw [npw_1_3_7_8_9_10_val]
  decide

theorem npw_1_3_6_val : factSum {1, 3, 6} = 727 := by decide
theorem npw_1_3_6_dvd : 727 ^ 1 ∣ factSum {1, 3, 6} ∧ ¬ 727 ^ 2 ∣ factSum {1, 3, 6} := by
  rw [npw_1_3_6_val]
  decide

theorem npw_1_3_6_10_val : factSum {1, 3, 6, 10} = 3629527 := by decide
theorem npw_1_3_6_10_dvd : 11 ^ 1 ∣ factSum {1, 3, 6, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 6, 10} := by
  rw [npw_1_3_6_10_val]
  decide

theorem npw_1_3_6_9_val : factSum {1, 3, 6, 9} = 363607 := by decide
theorem npw_1_3_6_9_dvd : 23 ^ 1 ∣ factSum {1, 3, 6, 9} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 6, 9} := by
  rw [npw_1_3_6_9_val]
  decide

theorem npw_1_3_6_9_10_val : factSum {1, 3, 6, 9, 10} = 3992407 := by decide
theorem npw_1_3_6_9_10_dvd : 3992407 ^ 1 ∣ factSum {1, 3, 6, 9, 10} ∧ ¬ 3992407 ^ 2 ∣ factSum {1, 3, 6, 9, 10} := by
  rw [npw_1_3_6_9_10_val]
  decide

theorem npw_1_3_6_8_val : factSum {1, 3, 6, 8} = 41047 := by decide
theorem npw_1_3_6_8_dvd : 41047 ^ 1 ∣ factSum {1, 3, 6, 8} ∧ ¬ 41047 ^ 2 ∣ factSum {1, 3, 6, 8} := by
  rw [npw_1_3_6_8_val]
  decide

theorem npw_1_3_6_8_10_val : factSum {1, 3, 6, 8, 10} = 3669847 := by decide
theorem npw_1_3_6_8_10_dvd : 3669847 ^ 1 ∣ factSum {1, 3, 6, 8, 10} ∧ ¬ 3669847 ^ 2 ∣ factSum {1, 3, 6, 8, 10} := by
  rw [npw_1_3_6_8_10_val]
  decide

theorem npw_1_3_6_8_9_val : factSum {1, 3, 6, 8, 9} = 403927 := by decide
theorem npw_1_3_6_8_9_dvd : 79 ^ 1 ∣ factSum {1, 3, 6, 8, 9} ∧ ¬ 79 ^ 2 ∣ factSum {1, 3, 6, 8, 9} := by
  rw [npw_1_3_6_8_9_val]
  decide

theorem npw_1_3_6_8_9_10_val : factSum {1, 3, 6, 8, 9, 10} = 4032727 := by decide
theorem npw_1_3_6_8_9_10_dvd : 4032727 ^ 1 ∣ factSum {1, 3, 6, 8, 9, 10} ∧ ¬ 4032727 ^ 2 ∣ factSum {1, 3, 6, 8, 9, 10} := by
  rw [npw_1_3_6_8_9_10_val]
  decide

theorem npw_1_3_6_7_val : factSum {1, 3, 6, 7} = 5767 := by decide
theorem npw_1_3_6_7_dvd : 73 ^ 1 ∣ factSum {1, 3, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 3, 6, 7} := by
  rw [npw_1_3_6_7_val]
  decide

theorem npw_1_3_6_7_10_val : factSum {1, 3, 6, 7, 10} = 3634567 := by decide
theorem npw_1_3_6_7_10_dvd : 19 ^ 1 ∣ factSum {1, 3, 6, 7, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 6, 7, 10} := by
  rw [npw_1_3_6_7_10_val]
  decide

theorem npw_1_3_6_7_9_val : factSum {1, 3, 6, 7, 9} = 368647 := by decide
theorem npw_1_3_6_7_9_dvd : 368647 ^ 1 ∣ factSum {1, 3, 6, 7, 9} ∧ ¬ 368647 ^ 2 ∣ factSum {1, 3, 6, 7, 9} := by
  rw [npw_1_3_6_7_9_val]
  decide

theorem npw_1_3_6_7_9_10_val : factSum {1, 3, 6, 7, 9, 10} = 3997447 := by decide
theorem npw_1_3_6_7_9_10_dvd : 29 ^ 1 ∣ factSum {1, 3, 6, 7, 9, 10} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 6, 7, 9, 10} := by
  rw [npw_1_3_6_7_9_10_val]
  decide

theorem npw_1_3_6_7_8_val : factSum {1, 3, 6, 7, 8} = 46087 := by decide
theorem npw_1_3_6_7_8_dvd : 17 ^ 1 ∣ factSum {1, 3, 6, 7, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 6, 7, 8} := by
  rw [npw_1_3_6_7_8_val]
  decide

theorem npw_1_3_6_7_8_10_val : factSum {1, 3, 6, 7, 8, 10} = 3674887 := by decide
theorem npw_1_3_6_7_8_10_dvd : 151 ^ 1 ∣ factSum {1, 3, 6, 7, 8, 10} ∧ ¬ 151 ^ 2 ∣ factSum {1, 3, 6, 7, 8, 10} := by
  rw [npw_1_3_6_7_8_10_val]
  decide

theorem npw_1_3_6_7_8_9_val : factSum {1, 3, 6, 7, 8, 9} = 408967 := by decide
theorem npw_1_3_6_7_8_9_dvd : 13 ^ 1 ∣ factSum {1, 3, 6, 7, 8, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 6, 7, 8, 9} := by
  rw [npw_1_3_6_7_8_9_val]
  decide

theorem npw_1_3_6_7_8_9_10_val : factSum {1, 3, 6, 7, 8, 9, 10} = 4037767 := by decide
theorem npw_1_3_6_7_8_9_10_dvd : 4037767 ^ 1 ∣ factSum {1, 3, 6, 7, 8, 9, 10} ∧ ¬ 4037767 ^ 2 ∣ factSum {1, 3, 6, 7, 8, 9, 10} := by
  rw [npw_1_3_6_7_8_9_10_val]
  decide

theorem npw_1_3_5_val : factSum {1, 3, 5} = 127 := by decide
theorem npw_1_3_5_dvd : 127 ^ 1 ∣ factSum {1, 3, 5} ∧ ¬ 127 ^ 2 ∣ factSum {1, 3, 5} := by
  rw [npw_1_3_5_val]
  decide

theorem npw_1_3_5_10_val : factSum {1, 3, 5, 10} = 3628927 := by decide
theorem npw_1_3_5_10_dvd : 3628927 ^ 1 ∣ factSum {1, 3, 5, 10} ∧ ¬ 3628927 ^ 2 ∣ factSum {1, 3, 5, 10} := by
  rw [npw_1_3_5_10_val]
  decide

theorem npw_1_3_5_9_val : factSum {1, 3, 5, 9} = 363007 := by decide
theorem npw_1_3_5_9_dvd : 37 ^ 1 ∣ factSum {1, 3, 5, 9} ∧ ¬ 37 ^ 2 ∣ factSum {1, 3, 5, 9} := by
  rw [npw_1_3_5_9_val]
  decide

theorem npw_1_3_5_9_10_val : factSum {1, 3, 5, 9, 10} = 3991807 := by decide
theorem npw_1_3_5_9_10_dvd : 3991807 ^ 1 ∣ factSum {1, 3, 5, 9, 10} ∧ ¬ 3991807 ^ 2 ∣ factSum {1, 3, 5, 9, 10} := by
  rw [npw_1_3_5_9_10_val]
  decide

theorem npw_1_3_5_8_val : factSum {1, 3, 5, 8} = 40447 := by decide
theorem npw_1_3_5_8_dvd : 11 ^ 1 ∣ factSum {1, 3, 5, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 5, 8} := by
  rw [npw_1_3_5_8_val]
  decide

theorem npw_1_3_5_8_10_val : factSum {1, 3, 5, 8, 10} = 3669247 := by decide
theorem npw_1_3_5_8_10_dvd : 157 ^ 1 ∣ factSum {1, 3, 5, 8, 10} ∧ ¬ 157 ^ 2 ∣ factSum {1, 3, 5, 8, 10} := by
  rw [npw_1_3_5_8_10_val]
  decide

theorem npw_1_3_5_8_9_val : factSum {1, 3, 5, 8, 9} = 403327 := by decide
theorem npw_1_3_5_8_9_dvd : 403327 ^ 1 ∣ factSum {1, 3, 5, 8, 9} ∧ ¬ 403327 ^ 2 ∣ factSum {1, 3, 5, 8, 9} := by
  rw [npw_1_3_5_8_9_val]
  decide

theorem npw_1_3_5_8_9_10_val : factSum {1, 3, 5, 8, 9, 10} = 4032127 := by decide
theorem npw_1_3_5_8_9_10_dvd : 11 ^ 1 ∣ factSum {1, 3, 5, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 5, 8, 9, 10} := by
  rw [npw_1_3_5_8_9_10_val]
  decide

theorem npw_1_3_5_7_val : factSum {1, 3, 5, 7} = 5167 := by decide
theorem npw_1_3_5_7_dvd : 5167 ^ 1 ∣ factSum {1, 3, 5, 7} ∧ ¬ 5167 ^ 2 ∣ factSum {1, 3, 5, 7} := by
  rw [npw_1_3_5_7_val]
  decide

theorem npw_1_3_5_7_10_val : factSum {1, 3, 5, 7, 10} = 3633967 := by decide
theorem npw_1_3_5_7_10_dvd : 113 ^ 1 ∣ factSum {1, 3, 5, 7, 10} ∧ ¬ 113 ^ 2 ∣ factSum {1, 3, 5, 7, 10} := by
  rw [npw_1_3_5_7_10_val]
  decide

theorem npw_1_3_5_7_9_val : factSum {1, 3, 5, 7, 9} = 368047 := by decide
theorem npw_1_3_5_7_9_dvd : 368047 ^ 1 ∣ factSum {1, 3, 5, 7, 9} ∧ ¬ 368047 ^ 2 ∣ factSum {1, 3, 5, 7, 9} := by
  rw [npw_1_3_5_7_9_val]
  decide

theorem npw_1_3_5_7_9_10_val : factSum {1, 3, 5, 7, 9, 10} = 3996847 := by decide
theorem npw_1_3_5_7_9_10_dvd : 79 ^ 1 ∣ factSum {1, 3, 5, 7, 9, 10} ∧ ¬ 79 ^ 2 ∣ factSum {1, 3, 5, 7, 9, 10} := by
  rw [npw_1_3_5_7_9_10_val]
  decide

theorem npw_1_3_5_7_8_val : factSum {1, 3, 5, 7, 8} = 45487 := by decide
theorem npw_1_3_5_7_8_dvd : 13 ^ 1 ∣ factSum {1, 3, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 5, 7, 8} := by
  rw [npw_1_3_5_7_8_val]
  decide

theorem npw_1_3_5_7_8_10_val : factSum {1, 3, 5, 7, 8, 10} = 3674287 := by decide
theorem npw_1_3_5_7_8_10_dvd : 3674287 ^ 1 ∣ factSum {1, 3, 5, 7, 8, 10} ∧ ¬ 3674287 ^ 2 ∣ factSum {1, 3, 5, 7, 8, 10} := by
  rw [npw_1_3_5_7_8_10_val]
  decide

theorem npw_1_3_5_7_8_9_val : factSum {1, 3, 5, 7, 8, 9} = 408367 := by decide
theorem npw_1_3_5_7_8_9_dvd : 19 ^ 1 ∣ factSum {1, 3, 5, 7, 8, 9} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 5, 7, 8, 9} := by
  rw [npw_1_3_5_7_8_9_val]
  decide

theorem npw_1_3_5_7_8_9_10_val : factSum {1, 3, 5, 7, 8, 9, 10} = 4037167 := by decide
theorem npw_1_3_5_7_8_9_10_dvd : 23 ^ 1 ∣ factSum {1, 3, 5, 7, 8, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 5, 7, 8, 9, 10} := by
  rw [npw_1_3_5_7_8_9_10_val]
  decide

theorem npw_1_3_5_6_val : factSum {1, 3, 5, 6} = 847 := by decide
theorem npw_1_3_5_6_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6} := by
  rw [npw_1_3_5_6_val]
  decide

theorem npw_1_3_5_6_10_val : factSum {1, 3, 5, 6, 10} = 3629647 := by decide
theorem npw_1_3_5_6_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 10} := by
  rw [npw_1_3_5_6_10_val]
  decide

theorem npw_1_3_5_6_9_val : factSum {1, 3, 5, 6, 9} = 363727 := by decide
theorem npw_1_3_5_6_9_dvd : 13 ^ 1 ∣ factSum {1, 3, 5, 6, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 5, 6, 9} := by
  rw [npw_1_3_5_6_9_val]
  decide

theorem npw_1_3_5_6_9_10_val : factSum {1, 3, 5, 6, 9, 10} = 3992527 := by decide
theorem npw_1_3_5_6_9_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 9, 10} := by
  rw [npw_1_3_5_6_9_10_val]
  decide

theorem npw_1_3_5_6_8_val : factSum {1, 3, 5, 6, 8} = 41167 := by decide
theorem npw_1_3_5_6_8_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8} := by
  rw [npw_1_3_5_6_8_val]
  decide

theorem npw_1_3_5_6_8_10_val : factSum {1, 3, 5, 6, 8, 10} = 3669967 := by decide
theorem npw_1_3_5_6_8_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8, 10} := by
  rw [npw_1_3_5_6_8_10_val]
  decide

theorem npw_1_3_5_6_8_9_val : factSum {1, 3, 5, 6, 8, 9} = 404047 := by decide
theorem npw_1_3_5_6_8_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8, 9} := by
  rw [npw_1_3_5_6_8_9_val]
  decide

theorem npw_1_3_5_6_8_9_10_val : factSum {1, 3, 5, 6, 8, 9, 10} = 4032847 := by decide
theorem npw_1_3_5_6_8_9_10_dvd : 487 ^ 1 ∣ factSum {1, 3, 5, 6, 8, 9, 10} ∧ ¬ 487 ^ 2 ∣ factSum {1, 3, 5, 6, 8, 9, 10} := by
  rw [npw_1_3_5_6_8_9_10_val]
  decide

theorem npw_1_3_5_6_7_val : factSum {1, 3, 5, 6, 7} = 5887 := by decide
theorem npw_1_3_5_6_7_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7} := by
  rw [npw_1_3_5_6_7_val]
  decide

theorem npw_1_3_5_6_7_10_val : factSum {1, 3, 5, 6, 7, 10} = 3634687 := by decide
theorem npw_1_3_5_6_7_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 10} := by
  rw [npw_1_3_5_6_7_10_val]
  decide

theorem npw_1_3_5_6_7_9_val : factSum {1, 3, 5, 6, 7, 9} = 368767 := by decide
theorem npw_1_3_5_6_7_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 9} := by
  rw [npw_1_3_5_6_7_9_val]
  decide

theorem npw_1_3_5_6_7_9_10_val : factSum {1, 3, 5, 6, 7, 9, 10} = 3997567 := by decide
theorem npw_1_3_5_6_7_9_10_dvd : 17 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 9, 10} := by
  rw [npw_1_3_5_6_7_9_10_val]
  decide

theorem npw_1_3_5_6_7_8_val : factSum {1, 3, 5, 6, 7, 8} = 46207 := by decide
theorem npw_1_3_5_6_7_8_dvd : 23 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8} := by
  rw [npw_1_3_5_6_7_8_val]
  decide

theorem npw_1_3_5_6_7_8_10_val : factSum {1, 3, 5, 6, 7, 8, 10} = 3675007 := by decide
theorem npw_1_3_5_6_7_8_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8, 10} := by
  rw [npw_1_3_5_6_7_8_10_val]
  decide

theorem npw_1_3_5_6_7_8_9_val : factSum {1, 3, 5, 6, 7, 8, 9} = 409087 := by decide
theorem npw_1_3_5_6_7_8_9_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8, 9} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8, 9} := by
  rw [npw_1_3_5_6_7_8_9_val]
  decide

theorem npw_1_3_5_6_7_8_9_10_val : factSum {1, 3, 5, 6, 7, 8, 9, 10} = 4037887 := by decide
theorem npw_1_3_5_6_7_8_9_10_dvd : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8, 9, 10} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8, 9, 10} := by
  rw [npw_1_3_5_6_7_8_9_10_val]
  decide

theorem npw_1_3_4_val : factSum {1, 3, 4} = 31 := by decide
theorem npw_1_3_4_dvd : 31 ^ 1 ∣ factSum {1, 3, 4} ∧ ¬ 31 ^ 2 ∣ factSum {1, 3, 4} := by
  rw [npw_1_3_4_val]
  decide

theorem npw_1_3_4_10_val : factSum {1, 3, 4, 10} = 3628831 := by decide
theorem npw_1_3_4_10_dvd : 131 ^ 1 ∣ factSum {1, 3, 4, 10} ∧ ¬ 131 ^ 2 ∣ factSum {1, 3, 4, 10} := by
  rw [npw_1_3_4_10_val]
  decide

theorem npw_1_3_4_9_val : factSum {1, 3, 4, 9} = 362911 := by decide
theorem npw_1_3_4_9_dvd : 362911 ^ 1 ∣ factSum {1, 3, 4, 9} ∧ ¬ 362911 ^ 2 ∣ factSum {1, 3, 4, 9} := by
  rw [npw_1_3_4_9_val]
  decide

theorem npw_1_3_4_9_10_val : factSum {1, 3, 4, 9, 10} = 3991711 := by decide
theorem npw_1_3_4_9_10_dvd : 3991711 ^ 1 ∣ factSum {1, 3, 4, 9, 10} ∧ ¬ 3991711 ^ 2 ∣ factSum {1, 3, 4, 9, 10} := by
  rw [npw_1_3_4_9_10_val]
  decide

theorem npw_1_3_4_8_val : factSum {1, 3, 4, 8} = 40351 := by decide
theorem npw_1_3_4_8_dvd : 40351 ^ 1 ∣ factSum {1, 3, 4, 8} ∧ ¬ 40351 ^ 2 ∣ factSum {1, 3, 4, 8} := by
  rw [npw_1_3_4_8_val]
  decide

theorem npw_1_3_4_8_10_val : factSum {1, 3, 4, 8, 10} = 3669151 := by decide
theorem npw_1_3_4_8_10_dvd : 59 ^ 1 ∣ factSum {1, 3, 4, 8, 10} ∧ ¬ 59 ^ 2 ∣ factSum {1, 3, 4, 8, 10} := by
  rw [npw_1_3_4_8_10_val]
  decide

theorem npw_1_3_4_8_9_val : factSum {1, 3, 4, 8, 9} = 403231 := by decide
theorem npw_1_3_4_8_9_dvd : 269 ^ 1 ∣ factSum {1, 3, 4, 8, 9} ∧ ¬ 269 ^ 2 ∣ factSum {1, 3, 4, 8, 9} := by
  rw [npw_1_3_4_8_9_val]
  decide

theorem npw_1_3_4_8_9_10_val : factSum {1, 3, 4, 8, 9, 10} = 4032031 := by decide
theorem npw_1_3_4_8_9_10_dvd : 4032031 ^ 1 ∣ factSum {1, 3, 4, 8, 9, 10} ∧ ¬ 4032031 ^ 2 ∣ factSum {1, 3, 4, 8, 9, 10} := by
  rw [npw_1_3_4_8_9_10_val]
  decide

theorem npw_1_3_4_7_val : factSum {1, 3, 4, 7} = 5071 := by decide
theorem npw_1_3_4_7_dvd : 11 ^ 1 ∣ factSum {1, 3, 4, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 7} := by
  rw [npw_1_3_4_7_val]
  decide

theorem npw_1_3_4_7_10_val : factSum {1, 3, 4, 7, 10} = 3633871 := by decide
theorem npw_1_3_4_7_10_dvd : 41 ^ 1 ∣ factSum {1, 3, 4, 7, 10} ∧ ¬ 41 ^ 2 ∣ factSum {1, 3, 4, 7, 10} := by
  rw [npw_1_3_4_7_10_val]
  decide

theorem npw_1_3_4_7_9_val : factSum {1, 3, 4, 7, 9} = 367951 := by decide
theorem npw_1_3_4_7_9_dvd : 199 ^ 1 ∣ factSum {1, 3, 4, 7, 9} ∧ ¬ 199 ^ 2 ∣ factSum {1, 3, 4, 7, 9} := by
  rw [npw_1_3_4_7_9_val]
  decide

theorem npw_1_3_4_7_9_10_val : factSum {1, 3, 4, 7, 9, 10} = 3996751 := by decide
theorem npw_1_3_4_7_9_10_dvd : 17 ^ 1 ∣ factSum {1, 3, 4, 7, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 7, 9, 10} := by
  rw [npw_1_3_4_7_9_10_val]
  decide

theorem npw_1_3_4_7_8_val : factSum {1, 3, 4, 7, 8} = 45391 := by decide
theorem npw_1_3_4_7_8_dvd : 19 ^ 1 ∣ factSum {1, 3, 4, 7, 8} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 4, 7, 8} := by
  rw [npw_1_3_4_7_8_val]
  decide

theorem npw_1_3_4_7_8_10_val : factSum {1, 3, 4, 7, 8, 10} = 3674191 := by decide
theorem npw_1_3_4_7_8_10_dvd : 149 ^ 1 ∣ factSum {1, 3, 4, 7, 8, 10} ∧ ¬ 149 ^ 2 ∣ factSum {1, 3, 4, 7, 8, 10} := by
  rw [npw_1_3_4_7_8_10_val]
  decide

theorem npw_1_3_4_7_8_9_val : factSum {1, 3, 4, 7, 8, 9} = 408271 := by decide
theorem npw_1_3_4_7_8_9_dvd : 408271 ^ 1 ∣ factSum {1, 3, 4, 7, 8, 9} ∧ ¬ 408271 ^ 2 ∣ factSum {1, 3, 4, 7, 8, 9} := by
  rw [npw_1_3_4_7_8_9_val]
  decide

theorem npw_1_3_4_7_8_9_10_val : factSum {1, 3, 4, 7, 8, 9, 10} = 4037071 := by decide
theorem npw_1_3_4_7_8_9_10_dvd : 101 ^ 1 ∣ factSum {1, 3, 4, 7, 8, 9, 10} ∧ ¬ 101 ^ 2 ∣ factSum {1, 3, 4, 7, 8, 9, 10} := by
  rw [npw_1_3_4_7_8_9_10_val]
  decide

theorem npw_1_3_4_6_val : factSum {1, 3, 4, 6} = 751 := by decide
theorem npw_1_3_4_6_dvd : 751 ^ 1 ∣ factSum {1, 3, 4, 6} ∧ ¬ 751 ^ 2 ∣ factSum {1, 3, 4, 6} := by
  rw [npw_1_3_4_6_val]
  decide

theorem npw_1_3_4_6_10_val : factSum {1, 3, 4, 6, 10} = 3629551 := by decide
theorem npw_1_3_4_6_10_dvd : 19 ^ 1 ∣ factSum {1, 3, 4, 6, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 4, 6, 10} := by
  rw [npw_1_3_4_6_10_val]
  decide

theorem npw_1_3_4_6_9_val : factSum {1, 3, 4, 6, 9} = 363631 := by decide
theorem npw_1_3_4_6_9_dvd : 29 ^ 1 ∣ factSum {1, 3, 4, 6, 9} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 4, 6, 9} := by
  rw [npw_1_3_4_6_9_val]
  decide

theorem npw_1_3_4_6_9_10_val : factSum {1, 3, 4, 6, 9, 10} = 3992431 := by decide
theorem npw_1_3_4_6_9_10_dvd : 1913 ^ 1 ∣ factSum {1, 3, 4, 6, 9, 10} ∧ ¬ 1913 ^ 2 ∣ factSum {1, 3, 4, 6, 9, 10} := by
  rw [npw_1_3_4_6_9_10_val]
  decide

theorem npw_1_3_4_6_8_val : factSum {1, 3, 4, 6, 8} = 41071 := by decide
theorem npw_1_3_4_6_8_dvd : 67 ^ 1 ∣ factSum {1, 3, 4, 6, 8} ∧ ¬ 67 ^ 2 ∣ factSum {1, 3, 4, 6, 8} := by
  rw [npw_1_3_4_6_8_val]
  decide

theorem npw_1_3_4_6_8_10_val : factSum {1, 3, 4, 6, 8, 10} = 3669871 := by decide
theorem npw_1_3_4_6_8_10_dvd : 251 ^ 1 ∣ factSum {1, 3, 4, 6, 8, 10} ∧ ¬ 251 ^ 2 ∣ factSum {1, 3, 4, 6, 8, 10} := by
  rw [npw_1_3_4_6_8_10_val]
  decide

theorem npw_1_3_4_6_8_9_val : factSum {1, 3, 4, 6, 8, 9} = 403951 := by decide
theorem npw_1_3_4_6_8_9_dvd : 403951 ^ 1 ∣ factSum {1, 3, 4, 6, 8, 9} ∧ ¬ 403951 ^ 2 ∣ factSum {1, 3, 4, 6, 8, 9} := by
  rw [npw_1_3_4_6_8_9_val]
  decide

theorem npw_1_3_4_6_8_9_10_val : factSum {1, 3, 4, 6, 8, 9, 10} = 4032751 := by decide
theorem npw_1_3_4_6_8_9_10_dvd : 23 ^ 1 ∣ factSum {1, 3, 4, 6, 8, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 6, 8, 9, 10} := by
  rw [npw_1_3_4_6_8_9_10_val]
  decide

theorem npw_1_3_4_6_7_val : factSum {1, 3, 4, 6, 7} = 5791 := by decide
theorem npw_1_3_4_6_7_dvd : 5791 ^ 1 ∣ factSum {1, 3, 4, 6, 7} ∧ ¬ 5791 ^ 2 ∣ factSum {1, 3, 4, 6, 7} := by
  rw [npw_1_3_4_6_7_val]
  decide

theorem npw_1_3_4_6_7_10_val : factSum {1, 3, 4, 6, 7, 10} = 3634591 := by decide
theorem npw_1_3_4_6_7_10_dvd : 3634591 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 10} ∧ ¬ 3634591 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 10} := by
  rw [npw_1_3_4_6_7_10_val]
  decide

theorem npw_1_3_4_6_7_9_val : factSum {1, 3, 4, 6, 7, 9} = 368671 := by decide
theorem npw_1_3_4_6_7_9_dvd : 317 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 9} ∧ ¬ 317 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 9} := by
  rw [npw_1_3_4_6_7_9_val]
  decide

theorem npw_1_3_4_6_7_9_10_val : factSum {1, 3, 4, 6, 7, 9, 10} = 3997471 := by decide
theorem npw_1_3_4_6_7_9_10_dvd : 3997471 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 9, 10} ∧ ¬ 3997471 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 9, 10} := by
  rw [npw_1_3_4_6_7_9_10_val]
  decide

theorem npw_1_3_4_6_7_8_val : factSum {1, 3, 4, 6, 7, 8} = 46111 := by decide
theorem npw_1_3_4_6_7_8_dvd : 13 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8} := by
  rw [npw_1_3_4_6_7_8_val]
  decide

theorem npw_1_3_4_6_7_8_10_val : factSum {1, 3, 4, 6, 7, 8, 10} = 3674911 := by decide
theorem npw_1_3_4_6_7_8_10_dvd : 3674911 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8, 10} ∧ ¬ 3674911 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8, 10} := by
  rw [npw_1_3_4_6_7_8_10_val]
  decide

theorem npw_1_3_4_6_7_8_9_val : factSum {1, 3, 4, 6, 7, 8, 9} = 408991 := by decide
theorem npw_1_3_4_6_7_8_9_dvd : 11 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8, 9} := by
  rw [npw_1_3_4_6_7_8_9_val]
  decide

theorem npw_1_3_4_6_7_8_9_10_val : factSum {1, 3, 4, 6, 7, 8, 9, 10} = 4037791 := by decide
theorem npw_1_3_4_6_7_8_9_10_dvd : 1091 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8, 9, 10} ∧ ¬ 1091 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8, 9, 10} := by
  rw [npw_1_3_4_6_7_8_9_10_val]
  decide

theorem npw_1_3_4_5_val : factSum {1, 3, 4, 5} = 151 := by decide
theorem npw_1_3_4_5_dvd : 151 ^ 1 ∣ factSum {1, 3, 4, 5} ∧ ¬ 151 ^ 2 ∣ factSum {1, 3, 4, 5} := by
  rw [npw_1_3_4_5_val]
  decide

theorem npw_1_3_4_5_10_val : factSum {1, 3, 4, 5, 10} = 3628951 := by decide
theorem npw_1_3_4_5_10_dvd : 41 ^ 1 ∣ factSum {1, 3, 4, 5, 10} ∧ ¬ 41 ^ 2 ∣ factSum {1, 3, 4, 5, 10} := by
  rw [npw_1_3_4_5_10_val]
  decide

theorem npw_1_3_4_5_9_val : factSum {1, 3, 4, 5, 9} = 363031 := by decide
theorem npw_1_3_4_5_9_dvd : 89 ^ 1 ∣ factSum {1, 3, 4, 5, 9} ∧ ¬ 89 ^ 2 ∣ factSum {1, 3, 4, 5, 9} := by
  rw [npw_1_3_4_5_9_val]
  decide

theorem npw_1_3_4_5_9_10_val : factSum {1, 3, 4, 5, 9, 10} = 3991831 := by decide
theorem npw_1_3_4_5_9_10_dvd : 3991831 ^ 1 ∣ factSum {1, 3, 4, 5, 9, 10} ∧ ¬ 3991831 ^ 2 ∣ factSum {1, 3, 4, 5, 9, 10} := by
  rw [npw_1_3_4_5_9_10_val]
  decide

theorem npw_1_3_4_5_8_val : factSum {1, 3, 4, 5, 8} = 40471 := by decide
theorem npw_1_3_4_5_8_dvd : 40471 ^ 1 ∣ factSum {1, 3, 4, 5, 8} ∧ ¬ 40471 ^ 2 ∣ factSum {1, 3, 4, 5, 8} := by
  rw [npw_1_3_4_5_8_val]
  decide

theorem npw_1_3_4_5_8_10_val : factSum {1, 3, 4, 5, 8, 10} = 3669271 := by decide
theorem npw_1_3_4_5_8_10_dvd : 137 ^ 1 ∣ factSum {1, 3, 4, 5, 8, 10} ∧ ¬ 137 ^ 2 ∣ factSum {1, 3, 4, 5, 8, 10} := by
  rw [npw_1_3_4_5_8_10_val]
  decide

theorem npw_1_3_4_5_8_9_val : factSum {1, 3, 4, 5, 8, 9} = 403351 := by decide
theorem npw_1_3_4_5_8_9_dvd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 8, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 8, 9} := by
  rw [npw_1_3_4_5_8_9_val]
  decide

theorem npw_1_3_4_5_8_9_10_val : factSum {1, 3, 4, 5, 8, 9, 10} = 4032151 := by decide
theorem npw_1_3_4_5_8_9_10_dvd : 4032151 ^ 1 ∣ factSum {1, 3, 4, 5, 8, 9, 10} ∧ ¬ 4032151 ^ 2 ∣ factSum {1, 3, 4, 5, 8, 9, 10} := by
  rw [npw_1_3_4_5_8_9_10_val]
  decide

theorem npw_1_3_4_5_7_val : factSum {1, 3, 4, 5, 7} = 5191 := by decide
theorem npw_1_3_4_5_7_dvd : 29 ^ 1 ∣ factSum {1, 3, 4, 5, 7} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 4, 5, 7} := by
  rw [npw_1_3_4_5_7_val]
  decide

theorem npw_1_3_4_5_7_10_val : factSum {1, 3, 4, 5, 7, 10} = 3633991 := by decide
theorem npw_1_3_4_5_7_10_dvd : 3633991 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 10} ∧ ¬ 3633991 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 10} := by
  rw [npw_1_3_4_5_7_10_val]
  decide

theorem npw_1_3_4_5_7_9_val : factSum {1, 3, 4, 5, 7, 9} = 368071 := by decide
theorem npw_1_3_4_5_7_9_dvd : 11 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 9} := by
  rw [npw_1_3_4_5_7_9_val]
  decide

theorem npw_1_3_4_5_7_9_10_val : factSum {1, 3, 4, 5, 7, 9, 10} = 3996871 := by decide
theorem npw_1_3_4_5_7_9_10_dvd : 23 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 9, 10} := by
  rw [npw_1_3_4_5_7_9_10_val]
  decide

theorem npw_1_3_4_5_7_8_val : factSum {1, 3, 4, 5, 7, 8} = 45511 := by decide
theorem npw_1_3_4_5_7_8_dvd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8} := by
  rw [npw_1_3_4_5_7_8_val]
  decide

theorem npw_1_3_4_5_7_8_10_val : factSum {1, 3, 4, 5, 7, 8, 10} = 3674311 := by decide
theorem npw_1_3_4_5_7_8_10_dvd : 337 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8, 10} ∧ ¬ 337 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8, 10} := by
  rw [npw_1_3_4_5_7_8_10_val]
  decide

theorem npw_1_3_4_5_7_8_9_val : factSum {1, 3, 4, 5, 7, 8, 9} = 408391 := by decide
theorem npw_1_3_4_5_7_8_9_dvd : 17 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8, 9} := by
  rw [npw_1_3_4_5_7_8_9_val]
  decide

theorem npw_1_3_4_5_7_8_9_10_val : factSum {1, 3, 4, 5, 7, 8, 9, 10} = 4037191 := by decide
theorem npw_1_3_4_5_7_8_9_10_dvd : 233 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8, 9, 10} ∧ ¬ 233 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8, 9, 10} := by
  rw [npw_1_3_4_5_7_8_9_10_val]
  decide

theorem npw_1_3_4_5_6_val : factSum {1, 3, 4, 5, 6} = 871 := by decide
theorem npw_1_3_4_5_6_dvd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6} := by
  rw [npw_1_3_4_5_6_val]
  decide

theorem npw_1_3_4_5_6_10_val : factSum {1, 3, 4, 5, 6, 10} = 3629671 := by decide
theorem npw_1_3_4_5_6_10_dvd : 3629671 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 10} ∧ ¬ 3629671 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 10} := by
  rw [npw_1_3_4_5_6_10_val]
  decide

theorem npw_1_3_4_5_6_9_val : factSum {1, 3, 4, 5, 6, 9} = 363751 := by decide
theorem npw_1_3_4_5_6_9_dvd : 363751 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 9} ∧ ¬ 363751 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 9} := by
  rw [npw_1_3_4_5_6_9_val]
  decide

theorem npw_1_3_4_5_6_9_10_val : factSum {1, 3, 4, 5, 6, 9, 10} = 3992551 := by decide
theorem npw_1_3_4_5_6_9_10_dvd : 1087 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 9, 10} ∧ ¬ 1087 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 9, 10} := by
  rw [npw_1_3_4_5_6_9_10_val]
  decide

theorem npw_1_3_4_5_6_8_val : factSum {1, 3, 4, 5, 6, 8} = 41191 := by decide
theorem npw_1_3_4_5_6_8_dvd : 17 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8} := by
  rw [npw_1_3_4_5_6_8_val]
  decide

theorem npw_1_3_4_5_6_8_10_val : factSum {1, 3, 4, 5, 6, 8, 10} = 3669991 := by decide
theorem npw_1_3_4_5_6_8_10_dvd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8, 10} := by
  rw [npw_1_3_4_5_6_8_10_val]
  decide

theorem npw_1_3_4_5_6_8_9_val : factSum {1, 3, 4, 5, 6, 8, 9} = 404071 := by decide
theorem npw_1_3_4_5_6_8_9_dvd : 43 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8, 9} ∧ ¬ 43 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8, 9} := by
  rw [npw_1_3_4_5_6_8_9_val]
  decide

theorem npw_1_3_4_5_6_8_9_10_val : factSum {1, 3, 4, 5, 6, 8, 9, 10} = 4032871 := by decide
theorem npw_1_3_4_5_6_8_9_10_dvd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8, 9, 10} := by
  rw [npw_1_3_4_5_6_8_9_10_val]
  decide

theorem npw_1_3_4_5_6_7_val : factSum {1, 3, 4, 5, 6, 7} = 5911 := by decide
theorem npw_1_3_4_5_6_7_dvd : 23 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7} := by
  rw [npw_1_3_4_5_6_7_val]
  decide

theorem npw_1_3_4_5_6_7_10_val : factSum {1, 3, 4, 5, 6, 7, 10} = 3634711 := by decide
theorem npw_1_3_4_5_6_7_10_dvd : 79 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 10} ∧ ¬ 79 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 10} := by
  rw [npw_1_3_4_5_6_7_10_val]
  decide

theorem npw_1_3_4_5_6_7_9_val : factSum {1, 3, 4, 5, 6, 7, 9} = 368791 := by decide
theorem npw_1_3_4_5_6_7_9_dvd : 368791 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 9} ∧ ¬ 368791 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 9} := by
  rw [npw_1_3_4_5_6_7_9_val]
  decide

theorem npw_1_3_4_5_6_7_9_10_val : factSum {1, 3, 4, 5, 6, 7, 9, 10} = 3997591 := by decide
theorem npw_1_3_4_5_6_7_9_10_dvd : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 9, 10} := by
  rw [npw_1_3_4_5_6_7_9_10_val]
  decide

theorem npw_1_3_4_5_6_7_8_val : factSum {1, 3, 4, 5, 6, 7, 8} = 46231 := by decide
theorem npw_1_3_4_5_6_7_8_dvd : 83 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8} ∧ ¬ 83 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8} := by
  rw [npw_1_3_4_5_6_7_8_val]
  decide

theorem npw_1_3_4_5_6_7_8_10_val : factSum {1, 3, 4, 5, 6, 7, 8, 10} = 3675031 := by decide
theorem npw_1_3_4_5_6_7_8_10_dvd : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 10} := by
  rw [npw_1_3_4_5_6_7_8_10_val]
  decide

theorem npw_1_3_4_5_6_7_8_9_val : factSum {1, 3, 4, 5, 6, 7, 8, 9} = 409111 := by decide
theorem npw_1_3_4_5_6_7_8_9_dvd : 569 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9} ∧ ¬ 569 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9} := by
  rw [npw_1_3_4_5_6_7_8_9_val]
  decide

theorem npw_1_3_4_5_6_7_8_9_10_val : factSum {1, 3, 4, 5, 6, 7, 8, 9, 10} = 4037911 := by decide
theorem npw_1_3_4_5_6_7_8_9_10_dvd : 47 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 47 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8, 9, 10} := by
  rw [npw_1_3_4_5_6_7_8_9_10_val]
  decide

theorem npw_1_2_4_10_val : factSum {1, 2, 4, 10} = 3628827 := by decide
theorem npw_1_2_4_10_dvd : 134401 ^ 1 ∣ factSum {1, 2, 4, 10} ∧ ¬ 134401 ^ 2 ∣ factSum {1, 2, 4, 10} := by
  rw [npw_1_2_4_10_val]
  decide

theorem npw_1_2_4_9_val : factSum {1, 2, 4, 9} = 362907 := by decide
theorem npw_1_2_4_9_dvd : 13441 ^ 1 ∣ factSum {1, 2, 4, 9} ∧ ¬ 13441 ^ 2 ∣ factSum {1, 2, 4, 9} := by
  rw [npw_1_2_4_9_val]
  decide

theorem npw_1_2_4_9_10_val : factSum {1, 2, 4, 9, 10} = 3991707 := by decide
theorem npw_1_2_4_9_10_dvd : 163 ^ 1 ∣ factSum {1, 2, 4, 9, 10} ∧ ¬ 163 ^ 2 ∣ factSum {1, 2, 4, 9, 10} := by
  rw [npw_1_2_4_9_10_val]
  decide

theorem npw_1_2_4_8_val : factSum {1, 2, 4, 8} = 40347 := by decide
theorem npw_1_2_4_8_dvd : 4483 ^ 1 ∣ factSum {1, 2, 4, 8} ∧ ¬ 4483 ^ 2 ∣ factSum {1, 2, 4, 8} := by
  rw [npw_1_2_4_8_val]
  decide

theorem npw_1_2_4_8_10_val : factSum {1, 2, 4, 8, 10} = 3669147 := by decide
theorem npw_1_2_4_8_10_dvd : 19 ^ 1 ∣ factSum {1, 2, 4, 8, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 2, 4, 8, 10} := by
  rw [npw_1_2_4_8_10_val]
  decide

theorem npw_1_2_4_8_9_val : factSum {1, 2, 4, 8, 9} = 403227 := by decide
theorem npw_1_2_4_8_9_dvd : 11 ^ 1 ∣ factSum {1, 2, 4, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 8, 9} := by
  rw [npw_1_2_4_8_9_val]
  decide

theorem npw_1_2_4_8_9_10_val : factSum {1, 2, 4, 8, 9, 10} = 4032027 := by decide
theorem npw_1_2_4_8_9_10_dvd : 448003 ^ 1 ∣ factSum {1, 2, 4, 8, 9, 10} ∧ ¬ 448003 ^ 2 ∣ factSum {1, 2, 4, 8, 9, 10} := by
  rw [npw_1_2_4_8_9_10_val]
  decide

theorem npw_1_2_4_7_val : factSum {1, 2, 4, 7} = 5067 := by decide
theorem npw_1_2_4_7_dvd : 563 ^ 1 ∣ factSum {1, 2, 4, 7} ∧ ¬ 563 ^ 2 ∣ factSum {1, 2, 4, 7} := by
  rw [npw_1_2_4_7_val]
  decide

theorem npw_1_2_4_7_10_val : factSum {1, 2, 4, 7, 10} = 3633867 := by decide
theorem npw_1_2_4_7_10_dvd : 73 ^ 1 ∣ factSum {1, 2, 4, 7, 10} ∧ ¬ 73 ^ 2 ∣ factSum {1, 2, 4, 7, 10} := by
  rw [npw_1_2_4_7_10_val]
  decide

theorem npw_1_2_4_7_9_val : factSum {1, 2, 4, 7, 9} = 367947 := by decide
theorem npw_1_2_4_7_9_dvd : 40883 ^ 1 ∣ factSum {1, 2, 4, 7, 9} ∧ ¬ 40883 ^ 2 ∣ factSum {1, 2, 4, 7, 9} := by
  rw [npw_1_2_4_7_9_val]
  decide

theorem npw_1_2_4_7_9_10_val : factSum {1, 2, 4, 7, 9, 10} = 3996747 := by decide
theorem npw_1_2_4_7_9_10_dvd : 359 ^ 1 ∣ factSum {1, 2, 4, 7, 9, 10} ∧ ¬ 359 ^ 2 ∣ factSum {1, 2, 4, 7, 9, 10} := by
  rw [npw_1_2_4_7_9_10_val]
  decide

theorem npw_1_2_4_7_8_10_val : factSum {1, 2, 4, 7, 8, 10} = 3674187 := by decide
theorem npw_1_2_4_7_8_10_dvd : 11 ^ 1 ∣ factSum {1, 2, 4, 7, 8, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 7, 8, 10} := by
  rw [npw_1_2_4_7_8_10_val]
  decide

theorem npw_1_2_4_7_8_9_val : factSum {1, 2, 4, 7, 8, 9} = 408267 := by decide
theorem npw_1_2_4_7_8_9_dvd : 15121 ^ 1 ∣ factSum {1, 2, 4, 7, 8, 9} ∧ ¬ 15121 ^ 2 ∣ factSum {1, 2, 4, 7, 8, 9} := by
  rw [npw_1_2_4_7_8_9_val]
  decide

theorem npw_1_2_4_7_8_9_10_val : factSum {1, 2, 4, 7, 8, 9, 10} = 4037067 := by decide
theorem npw_1_2_4_7_8_9_10_dvd : 149521 ^ 1 ∣ factSum {1, 2, 4, 7, 8, 9, 10} ∧ ¬ 149521 ^ 2 ∣ factSum {1, 2, 4, 7, 8, 9, 10} := by
  rw [npw_1_2_4_7_8_9_10_val]
  decide

theorem npw_1_2_4_6_val : factSum {1, 2, 4, 6} = 747 := by decide
theorem npw_1_2_4_6_dvd : 83 ^ 1 ∣ factSum {1, 2, 4, 6} ∧ ¬ 83 ^ 2 ∣ factSum {1, 2, 4, 6} := by
  rw [npw_1_2_4_6_val]
  decide

theorem npw_1_2_4_6_10_val : factSum {1, 2, 4, 6, 10} = 3629547 := by decide
theorem npw_1_2_4_6_10_dvd : 107 ^ 1 ∣ factSum {1, 2, 4, 6, 10} ∧ ¬ 107 ^ 2 ∣ factSum {1, 2, 4, 6, 10} := by
  rw [npw_1_2_4_6_10_val]
  decide

theorem npw_1_2_4_6_9_val : factSum {1, 2, 4, 6, 9} = 363627 := by decide
theorem npw_1_2_4_6_9_dvd : 11 ^ 1 ∣ factSum {1, 2, 4, 6, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 6, 9} := by
  rw [npw_1_2_4_6_9_val]
  decide

theorem npw_1_2_4_6_9_10_val : factSum {1, 2, 4, 6, 9, 10} = 3992427 := by decide
theorem npw_1_2_4_6_9_10_dvd : 443603 ^ 1 ∣ factSum {1, 2, 4, 6, 9, 10} ∧ ¬ 443603 ^ 2 ∣ factSum {1, 2, 4, 6, 9, 10} := by
  rw [npw_1_2_4_6_9_10_val]
  decide

theorem npw_1_2_4_6_8_10_val : factSum {1, 2, 4, 6, 8, 10} = 3669867 := by decide
theorem npw_1_2_4_6_8_10_dvd : 45307 ^ 1 ∣ factSum {1, 2, 4, 6, 8, 10} ∧ ¬ 45307 ^ 2 ∣ factSum {1, 2, 4, 6, 8, 10} := by
  rw [npw_1_2_4_6_8_10_val]
  decide

theorem npw_1_2_4_6_8_9_val : factSum {1, 2, 4, 6, 8, 9} = 403947 := by decide
theorem npw_1_2_4_6_8_9_dvd : 4987 ^ 1 ∣ factSum {1, 2, 4, 6, 8, 9} ∧ ¬ 4987 ^ 2 ∣ factSum {1, 2, 4, 6, 8, 9} := by
  rw [npw_1_2_4_6_8_9_val]
  decide

theorem npw_1_2_4_6_8_9_10_val : factSum {1, 2, 4, 6, 8, 9, 10} = 4032747 := by decide
theorem npw_1_2_4_6_8_9_10_dvd : 49787 ^ 1 ∣ factSum {1, 2, 4, 6, 8, 9, 10} ∧ ¬ 49787 ^ 2 ∣ factSum {1, 2, 4, 6, 8, 9, 10} := by
  rw [npw_1_2_4_6_8_9_10_val]
  decide

theorem npw_1_2_4_6_7_val : factSum {1, 2, 4, 6, 7} = 5787 := by decide
theorem npw_1_2_4_6_7_dvd : 643 ^ 1 ∣ factSum {1, 2, 4, 6, 7} ∧ ¬ 643 ^ 2 ∣ factSum {1, 2, 4, 6, 7} := by
  rw [npw_1_2_4_6_7_val]
  decide

theorem npw_1_2_4_6_7_10_val : factSum {1, 2, 4, 6, 7, 10} = 3634587 := by decide
theorem npw_1_2_4_6_7_10_dvd : 11 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 10} := by
  rw [npw_1_2_4_6_7_10_val]
  decide

theorem npw_1_2_4_6_7_9_val : factSum {1, 2, 4, 6, 7, 9} = 368667 := by decide
theorem npw_1_2_4_6_7_9_dvd : 13 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 9} := by
  rw [npw_1_2_4_6_7_9_val]
  decide

theorem npw_1_2_4_6_7_9_10_val : factSum {1, 2, 4, 6, 7, 9, 10} = 3997467 := by decide
theorem npw_1_2_4_6_7_9_10_dvd : 19 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 9, 10} ∧ ¬ 19 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 9, 10} := by
  rw [npw_1_2_4_6_7_9_10_val]
  decide

theorem npw_1_2_4_6_7_8_val : factSum {1, 2, 4, 6, 7, 8} = 46107 := by decide
theorem npw_1_2_4_6_7_8_dvd : 47 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8} := by
  rw [npw_1_2_4_6_7_8_val]
  decide

theorem npw_1_2_4_6_7_8_10_val : factSum {1, 2, 4, 6, 7, 8, 10} = 3674907 := by decide
theorem npw_1_2_4_6_7_8_10_dvd : 17 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8, 10} := by
  rw [npw_1_2_4_6_7_8_10_val]
  decide

theorem npw_1_2_4_6_7_8_9_val : factSum {1, 2, 4, 6, 7, 8, 9} = 408987 := by decide
theorem npw_1_2_4_6_7_8_9_dvd : 29 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8, 9} ∧ ¬ 29 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8, 9} := by
  rw [npw_1_2_4_6_7_8_9_val]
  decide

theorem npw_1_2_4_6_7_8_9_10_val : factSum {1, 2, 4, 6, 7, 8, 9, 10} = 4037787 := by decide
theorem npw_1_2_4_6_7_8_9_10_dvd : 13 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8, 9, 10} := by
  rw [npw_1_2_4_6_7_8_9_10_val]
  decide

theorem npw_1_2_3_10_val : factSum {1, 2, 3, 10} = 3628809 := by decide
theorem npw_1_2_3_10_dvd : 191 ^ 1 ∣ factSum {1, 2, 3, 10} ∧ ¬ 191 ^ 2 ∣ factSum {1, 2, 3, 10} := by
  rw [npw_1_2_3_10_val]
  decide

theorem npw_1_2_3_9_val : factSum {1, 2, 3, 9} = 362889 := by decide
theorem npw_1_2_3_9_dvd : 61 ^ 1 ∣ factSum {1, 2, 3, 9} ∧ ¬ 61 ^ 2 ∣ factSum {1, 2, 3, 9} := by
  rw [npw_1_2_3_9_val]
  decide

theorem npw_1_2_3_9_10_val : factSum {1, 2, 3, 9, 10} = 3991689 := by decide
theorem npw_1_2_3_9_10_dvd : 13 ^ 1 ∣ factSum {1, 2, 3, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 9, 10} := by
  rw [npw_1_2_3_9_10_val]
  decide

theorem npw_1_2_3_8_val : factSum {1, 2, 3, 8} = 40329 := by decide
theorem npw_1_2_3_8_dvd : 4481 ^ 1 ∣ factSum {1, 2, 3, 8} ∧ ¬ 4481 ^ 2 ∣ factSum {1, 2, 3, 8} := by
  rw [npw_1_2_3_8_val]
  decide

theorem npw_1_2_3_8_10_val : factSum {1, 2, 3, 8, 10} = 3669129 := by decide
theorem npw_1_2_3_8_10_dvd : 31 ^ 1 ∣ factSum {1, 2, 3, 8, 10} ∧ ¬ 31 ^ 2 ∣ factSum {1, 2, 3, 8, 10} := by
  rw [npw_1_2_3_8_10_val]
  decide

theorem npw_1_2_3_8_9_val : factSum {1, 2, 3, 8, 9} = 403209 := by decide
theorem npw_1_2_3_8_9_dvd : 71 ^ 1 ∣ factSum {1, 2, 3, 8, 9} ∧ ¬ 71 ^ 2 ∣ factSum {1, 2, 3, 8, 9} := by
  rw [npw_1_2_3_8_9_val]
  decide

theorem npw_1_2_3_8_9_10_val : factSum {1, 2, 3, 8, 9, 10} = 4032009 := by decide
theorem npw_1_2_3_8_9_10_dvd : 17 ^ 1 ∣ factSum {1, 2, 3, 8, 9, 10} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 8, 9, 10} := by
  rw [npw_1_2_3_8_9_10_val]
  decide

theorem npw_1_2_3_7_val : factSum {1, 2, 3, 7} = 5049 := by decide
theorem npw_1_2_3_7_dvd : 11 ^ 1 ∣ factSum {1, 2, 3, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 7} := by
  rw [npw_1_2_3_7_val]
  decide

theorem npw_1_2_3_7_10_val : factSum {1, 2, 3, 7, 10} = 3633849 := by decide
theorem npw_1_2_3_7_10_dvd : 134587 ^ 1 ∣ factSum {1, 2, 3, 7, 10} ∧ ¬ 134587 ^ 2 ∣ factSum {1, 2, 3, 7, 10} := by
  rw [npw_1_2_3_7_10_val]
  decide

theorem npw_1_2_3_7_9_val : factSum {1, 2, 3, 7, 9} = 367929 := by decide
theorem npw_1_2_3_7_9_dvd : 13627 ^ 1 ∣ factSum {1, 2, 3, 7, 9} ∧ ¬ 13627 ^ 2 ∣ factSum {1, 2, 3, 7, 9} := by
  rw [npw_1_2_3_7_9_val]
  decide

theorem npw_1_2_3_7_9_10_val : factSum {1, 2, 3, 7, 9, 10} = 3996729 := by decide
theorem npw_1_2_3_7_9_10_dvd : 11 ^ 1 ∣ factSum {1, 2, 3, 7, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 7, 9, 10} := by
  rw [npw_1_2_3_7_9_10_val]
  decide

theorem npw_1_2_3_7_8_10_val : factSum {1, 2, 3, 7, 8, 10} = 3674169 := by decide
theorem npw_1_2_3_7_8_10_dvd : 408241 ^ 1 ∣ factSum {1, 2, 3, 7, 8, 10} ∧ ¬ 408241 ^ 2 ∣ factSum {1, 2, 3, 7, 8, 10} := by
  rw [npw_1_2_3_7_8_10_val]
  decide

theorem npw_1_2_3_7_8_9_val : factSum {1, 2, 3, 7, 8, 9} = 408249 := by decide
theorem npw_1_2_3_7_8_9_dvd : 45361 ^ 1 ∣ factSum {1, 2, 3, 7, 8, 9} ∧ ¬ 45361 ^ 2 ∣ factSum {1, 2, 3, 7, 8, 9} := by
  rw [npw_1_2_3_7_8_9_val]
  decide

theorem npw_1_2_3_7_8_9_10_val : factSum {1, 2, 3, 7, 8, 9, 10} = 4037049 := by decide
theorem npw_1_2_3_7_8_9_10_dvd : 448561 ^ 1 ∣ factSum {1, 2, 3, 7, 8, 9, 10} ∧ ¬ 448561 ^ 2 ∣ factSum {1, 2, 3, 7, 8, 9, 10} := by
  rw [npw_1_2_3_7_8_9_10_val]
  decide

theorem npw_1_2_3_6_10_val : factSum {1, 2, 3, 6, 10} = 3629529 := by decide
theorem npw_1_2_3_6_10_dvd : 44809 ^ 1 ∣ factSum {1, 2, 3, 6, 10} ∧ ¬ 44809 ^ 2 ∣ factSum {1, 2, 3, 6, 10} := by
  rw [npw_1_2_3_6_10_val]
  decide

theorem npw_1_2_3_6_9_10_val : factSum {1, 2, 3, 6, 9, 10} = 3992409 := by decide
theorem npw_1_2_3_6_9_10_dvd : 23 ^ 1 ∣ factSum {1, 2, 3, 6, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 6, 9, 10} := by
  rw [npw_1_2_3_6_9_10_val]
  decide

theorem npw_1_2_3_6_8_val : factSum {1, 2, 3, 6, 8} = 41049 := by decide
theorem npw_1_2_3_6_8_dvd : 4561 ^ 1 ∣ factSum {1, 2, 3, 6, 8} ∧ ¬ 4561 ^ 2 ∣ factSum {1, 2, 3, 6, 8} := by
  rw [npw_1_2_3_6_8_val]
  decide

theorem npw_1_2_3_6_8_10_val : factSum {1, 2, 3, 6, 8, 10} = 3669849 := by decide
theorem npw_1_2_3_6_8_10_dvd : 173 ^ 1 ∣ factSum {1, 2, 3, 6, 8, 10} ∧ ¬ 173 ^ 2 ∣ factSum {1, 2, 3, 6, 8, 10} := by
  rw [npw_1_2_3_6_8_10_val]
  decide

theorem npw_1_2_3_6_8_9_val : factSum {1, 2, 3, 6, 8, 9} = 403929 := by decide
theorem npw_1_2_3_6_8_9_dvd : 37 ^ 1 ∣ factSum {1, 2, 3, 6, 8, 9} ∧ ¬ 37 ^ 2 ∣ factSum {1, 2, 3, 6, 8, 9} := by
  rw [npw_1_2_3_6_8_9_val]
  decide

theorem npw_1_2_3_6_8_9_10_val : factSum {1, 2, 3, 6, 8, 9, 10} = 4032729 := by decide
theorem npw_1_2_3_6_8_9_10_dvd : 71 ^ 1 ∣ factSum {1, 2, 3, 6, 8, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 2, 3, 6, 8, 9, 10} := by
  rw [npw_1_2_3_6_8_9_10_val]
  decide

theorem npw_1_2_3_6_7_val : factSum {1, 2, 3, 6, 7} = 5769 := by decide
theorem npw_1_2_3_6_7_dvd : 641 ^ 1 ∣ factSum {1, 2, 3, 6, 7} ∧ ¬ 641 ^ 2 ∣ factSum {1, 2, 3, 6, 7} := by
  rw [npw_1_2_3_6_7_val]
  decide

theorem npw_1_2_3_6_7_10_val : factSum {1, 2, 3, 6, 7, 10} = 3634569 := by decide
theorem npw_1_2_3_6_7_10_dvd : 283 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 10} ∧ ¬ 283 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 10} := by
  rw [npw_1_2_3_6_7_10_val]
  decide

theorem npw_1_2_3_6_7_9_val : factSum {1, 2, 3, 6, 7, 9} = 368649 := by decide
theorem npw_1_2_3_6_7_9_dvd : 40961 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 9} ∧ ¬ 40961 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 9} := by
  rw [npw_1_2_3_6_7_9_val]
  decide

theorem npw_1_2_3_6_7_9_10_val : factSum {1, 2, 3, 6, 7, 9, 10} = 3997449 := by decide
theorem npw_1_2_3_6_7_9_10_dvd : 541 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 9, 10} ∧ ¬ 541 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 9, 10} := by
  rw [npw_1_2_3_6_7_9_10_val]
  decide

theorem npw_1_2_3_6_7_8_val : factSum {1, 2, 3, 6, 7, 8} = 46089 := by decide
theorem npw_1_2_3_6_7_8_dvd : 569 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8} ∧ ¬ 569 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8} := by
  rw [npw_1_2_3_6_7_8_val]
  decide

theorem npw_1_2_3_6_7_8_9_val : factSum {1, 2, 3, 6, 7, 8, 9} = 408969 := by decide
theorem npw_1_2_3_6_7_8_9_dvd : 11 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8, 9} := by
  rw [npw_1_2_3_6_7_8_9_val]
  decide

theorem npw_1_2_3_6_7_8_9_10_val : factSum {1, 2, 3, 6, 7, 8, 9, 10} = 4037769 := by decide
theorem npw_1_2_3_6_7_8_9_10_dvd : 79 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8, 9, 10} ∧ ¬ 79 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8, 9, 10} := by
  rw [npw_1_2_3_6_7_8_9_10_val]
  decide

theorem npw_1_2_3_4_5_val : factSum {1, 2, 3, 4, 5} = 153 := by decide
theorem npw_1_2_3_4_5_dvd : 17 ^ 1 ∣ factSum {1, 2, 3, 4, 5} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 4, 5} := by
  rw [npw_1_2_3_4_5_val]
  decide

theorem npw_1_2_3_4_5_10_val : factSum {1, 2, 3, 4, 5, 10} = 3628953 := by decide
theorem npw_1_2_3_4_5_10_dvd : 31 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 10} ∧ ¬ 31 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 10} := by
  rw [npw_1_2_3_4_5_10_val]
  decide

theorem npw_1_2_3_4_5_9_val : factSum {1, 2, 3, 4, 5, 9} = 363033 := by decide
theorem npw_1_2_3_4_5_9_dvd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 9} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 9} := by
  rw [npw_1_2_3_4_5_9_val]
  decide

theorem npw_1_2_3_4_5_9_10_val : factSum {1, 2, 3, 4, 5, 9, 10} = 3991833 := by decide
theorem npw_1_2_3_4_5_9_10_dvd : 71 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 9, 10} ∧ ¬ 71 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 9, 10} := by
  rw [npw_1_2_3_4_5_9_10_val]
  decide

theorem npw_1_2_3_4_5_8_val : factSum {1, 2, 3, 4, 5, 8} = 40473 := by decide
theorem npw_1_2_3_4_5_8_dvd : 1499 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8} ∧ ¬ 1499 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8} := by
  rw [npw_1_2_3_4_5_8_val]
  decide

theorem npw_1_2_3_4_5_8_10_val : factSum {1, 2, 3, 4, 5, 8, 10} = 3669273 := by decide
theorem npw_1_2_3_4_5_8_10_dvd : 135899 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8, 10} ∧ ¬ 135899 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8, 10} := by
  rw [npw_1_2_3_4_5_8_10_val]
  decide

theorem npw_1_2_3_4_5_8_9_val : factSum {1, 2, 3, 4, 5, 8, 9} = 403353 := by decide
theorem npw_1_2_3_4_5_8_9_dvd : 14939 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8, 9} ∧ ¬ 14939 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8, 9} := by
  rw [npw_1_2_3_4_5_8_9_val]
  decide

theorem npw_1_2_3_4_5_8_9_10_val : factSum {1, 2, 3, 4, 5, 8, 9, 10} = 4032153 := by decide
theorem npw_1_2_3_4_5_8_9_10_dvd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8, 9, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8, 9, 10} := by
  rw [npw_1_2_3_4_5_8_9_10_val]
  decide

theorem npw_1_2_3_4_5_7_val : factSum {1, 2, 3, 4, 5, 7} = 5193 := by decide
theorem npw_1_2_3_4_5_7_dvd : 577 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7} ∧ ¬ 577 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7} := by
  rw [npw_1_2_3_4_5_7_val]
  decide

theorem npw_1_2_3_4_5_7_10_val : factSum {1, 2, 3, 4, 5, 7, 10} = 3633993 := by decide
theorem npw_1_2_3_4_5_7_10_dvd : 47 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 10} ∧ ¬ 47 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 10} := by
  rw [npw_1_2_3_4_5_7_10_val]
  decide

theorem npw_1_2_3_4_5_7_9_val : factSum {1, 2, 3, 4, 5, 7, 9} = 368073 := by decide
theorem npw_1_2_3_4_5_7_9_dvd : 40897 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 9} ∧ ¬ 40897 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 9} := by
  rw [npw_1_2_3_4_5_7_9_val]
  decide

theorem npw_1_2_3_4_5_7_9_10_val : factSum {1, 2, 3, 4, 5, 7, 9, 10} = 3996873 := by decide
theorem npw_1_2_3_4_5_7_9_10_dvd : 101 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 9, 10} ∧ ¬ 101 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 9, 10} := by
  rw [npw_1_2_3_4_5_7_9_10_val]
  decide

theorem npw_1_2_3_4_5_7_8_val : factSum {1, 2, 3, 4, 5, 7, 8} = 45513 := by decide
theorem npw_1_2_3_4_5_7_8_dvd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8} := by
  rw [npw_1_2_3_4_5_7_8_val]
  decide

theorem npw_1_2_3_4_5_7_8_10_val : factSum {1, 2, 3, 4, 5, 7, 8, 10} = 3674313 := by decide
theorem npw_1_2_3_4_5_7_8_10_dvd : 631 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 10} ∧ ¬ 631 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 10} := by
  rw [npw_1_2_3_4_5_7_8_10_val]
  decide

theorem npw_1_2_3_4_5_7_8_9_val : factSum {1, 2, 3, 4, 5, 7, 8, 9} = 408393 := by decide
theorem npw_1_2_3_4_5_7_8_9_dvd : 45377 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9} ∧ ¬ 45377 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9} := by
  rw [npw_1_2_3_4_5_7_8_9_val]
  decide

theorem npw_1_2_3_4_5_7_8_9_10_val : factSum {1, 2, 3, 4, 5, 7, 8, 9, 10} = 4037193 := by decide
theorem npw_1_2_3_4_5_7_8_9_10_dvd : 59 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9, 10} ∧ ¬ 59 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8, 9, 10} := by
  rw [npw_1_2_3_4_5_7_8_9_10_val]
  decide

theorem npw_1_2_3_4_5_6_val : factSum {1, 2, 3, 4, 5, 6} = 873 := by decide
theorem npw_1_2_3_4_5_6_dvd : 97 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6} ∧ ¬ 97 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6} := by
  rw [npw_1_2_3_4_5_6_val]
  decide

theorem npw_1_2_3_4_5_6_10_val : factSum {1, 2, 3, 4, 5, 6, 10} = 3629673 := by decide
theorem npw_1_2_3_4_5_6_10_dvd : 43 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 10} ∧ ¬ 43 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 10} := by
  rw [npw_1_2_3_4_5_6_10_val]
  decide

theorem npw_1_2_3_4_5_6_9_val : factSum {1, 2, 3, 4, 5, 6, 9} = 363753 := by decide
theorem npw_1_2_3_4_5_6_9_dvd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 9} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 9} := by
  rw [npw_1_2_3_4_5_6_9_val]
  decide

theorem npw_1_2_3_4_5_6_9_10_val : factSum {1, 2, 3, 4, 5, 6, 9, 10} = 3992553 := by decide
theorem npw_1_2_3_4_5_6_9_10_dvd : 547 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 9, 10} ∧ ¬ 547 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 9, 10} := by
  rw [npw_1_2_3_4_5_6_9_10_val]
  decide

theorem npw_1_2_3_4_5_6_8_val : factSum {1, 2, 3, 4, 5, 6, 8} = 41193 := by decide
theorem npw_1_2_3_4_5_6_8_dvd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8} := by
  rw [npw_1_2_3_4_5_6_8_val]
  decide

theorem npw_1_2_3_4_5_6_8_10_val : factSum {1, 2, 3, 4, 5, 6, 8, 10} = 3669993 := by decide
theorem npw_1_2_3_4_5_6_8_10_dvd : 37 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 10} ∧ ¬ 37 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 10} := by
  rw [npw_1_2_3_4_5_6_8_10_val]
  decide

theorem npw_1_2_3_4_5_6_8_9_val : factSum {1, 2, 3, 4, 5, 6, 8, 9} = 404073 := by decide
theorem npw_1_2_3_4_5_6_8_9_dvd : 17 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9} := by
  rw [npw_1_2_3_4_5_6_8_9_val]
  decide

theorem npw_1_2_3_4_5_6_8_9_10_val : factSum {1, 2, 3, 4, 5, 6, 8, 9, 10} = 4032873 := by decide
theorem npw_1_2_3_4_5_6_8_9_10_dvd : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9, 10} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8, 9, 10} := by
  rw [npw_1_2_3_4_5_6_8_9_10_val]
  decide

theorem npw_1_2_3_4_5_6_7_val : factSum {1, 2, 3, 4, 5, 6, 7} = 5913 := by decide
theorem npw_1_2_3_4_5_6_7_dvd : 73 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7} := by
  rw [npw_1_2_3_4_5_6_7_val]
  decide

theorem npw_1_2_3_4_5_6_7_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 10} = 3634713 := by decide
theorem npw_1_2_3_4_5_6_7_10_dvd : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 10} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 10} := by
  rw [npw_1_2_3_4_5_6_7_10_val]
  decide

theorem npw_1_2_3_4_5_6_7_9_val : factSum {1, 2, 3, 4, 5, 6, 7, 9} = 368793 := by decide
theorem npw_1_2_3_4_5_6_7_9_dvd : 29 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9} ∧ ¬ 29 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9} := by
  rw [npw_1_2_3_4_5_6_7_9_val]
  decide

theorem npw_1_2_3_4_5_6_7_9_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 9, 10} = 3997593 := by decide
theorem npw_1_2_3_4_5_6_7_9_10_dvd : 16451 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9, 10} ∧ ¬ 16451 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 9, 10} := by
  rw [npw_1_2_3_4_5_6_7_9_10_val]
  decide

theorem npw_1_2_3_4_5_6_7_8_val : factSum {1, 2, 3, 4, 5, 6, 7, 8} = 46233 := by decide
theorem npw_1_2_3_4_5_6_7_8_dvd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} := by
  rw [npw_1_2_3_4_5_6_7_8_val]
  decide

theorem npw_1_2_3_4_5_6_7_8_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 8, 10} = 3675033 := by decide
theorem npw_1_2_3_4_5_6_7_8_10_dvd : 408337 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 10} ∧ ¬ 408337 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 10} := by
  rw [npw_1_2_3_4_5_6_7_8_10_val]
  decide

theorem npw_1_2_3_4_5_6_7_8_9_val : factSum {1, 2, 3, 4, 5, 6, 7, 8, 9} = 409113 := by decide
theorem npw_1_2_3_4_5_6_7_8_9_dvd : 131 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9} ∧ ¬ 131 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9} := by
  rw [npw_1_2_3_4_5_6_7_8_9_val]
  decide

theorem npw_1_2_3_4_5_6_7_8_9_10_val : factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} = 4037913 := by decide
theorem npw_1_2_3_4_5_6_7_8_9_10_dvd : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  rw [npw_1_2_3_4_5_6_7_8_9_10_val]
  decide

end N10

end Erdos1108