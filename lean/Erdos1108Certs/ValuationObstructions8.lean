import Mathlib
import Erdos1108Certs.Core

/-!
# Erdos #1108 -- valuation obstruction for every nonpositive subset of {1,...,8}

Erdos1108Certs.ValuationObstructions8

Together with Classification8 this closes the classification at 8!: twenty subsets have a
powerful or perfect-power factorial sum, and each of the other 235 carries a prime to the first
power only, which forbids both powerfulness and every k-th power at once.

Each entry records the exact sum, an exact divisibility by the obstructing prime, and the failure
of the next power -- the elementary form of _p = 1, all discharged by decide on closed
numerals.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

theorem ex_2 : factSum {2} = 2 := by decide

theorem ex_2_v : 2 ^ 1 ∣ factSum {2} ∧ ¬ 2 ^ 2 ∣ factSum {2} := by
  rw [ex_2]
  decide

theorem ex_1_2 : factSum {1, 2} = 3 := by decide

theorem ex_1_2_v : 3 ^ 1 ∣ factSum {1, 2} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2} := by
  rw [ex_1_2]
  decide

theorem ex_3 : factSum {3} = 6 := by decide

theorem ex_3_v : 2 ^ 1 ∣ factSum {3} ∧ ¬ 2 ^ 2 ∣ factSum {3} := by
  rw [ex_3]
  decide

theorem ex_1_3 : factSum {1, 3} = 7 := by decide

theorem ex_1_3_v : 7 ^ 1 ∣ factSum {1, 3} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3} := by
  rw [ex_1_3]
  decide

theorem ex_4 : factSum {4} = 24 := by decide

theorem ex_4_v : 3 ^ 1 ∣ factSum {4} ∧ ¬ 3 ^ 2 ∣ factSum {4} := by
  rw [ex_4]
  decide

theorem ex_2_4 : factSum {2, 4} = 26 := by decide

theorem ex_2_4_v : 2 ^ 1 ∣ factSum {2, 4} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4} := by
  rw [ex_2_4]
  decide

theorem ex_3_4 : factSum {3, 4} = 30 := by decide

theorem ex_3_4_v : 2 ^ 1 ∣ factSum {3, 4} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4} := by
  rw [ex_3_4]
  decide

theorem ex_1_3_4 : factSum {1, 3, 4} = 31 := by decide

theorem ex_1_3_4_v : 31 ^ 1 ∣ factSum {1, 3, 4} ∧ ¬ 31 ^ 2 ∣ factSum {1, 3, 4} := by
  rw [ex_1_3_4]
  decide

theorem ex_1_2_3_4 : factSum {1, 2, 3, 4} = 33 := by decide

theorem ex_1_2_3_4_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4} := by
  rw [ex_1_2_3_4]
  decide

theorem ex_5 : factSum {5} = 120 := by decide

theorem ex_5_v : 3 ^ 1 ∣ factSum {5} ∧ ¬ 3 ^ 2 ∣ factSum {5} := by
  rw [ex_5]
  decide

theorem ex_2_5 : factSum {2, 5} = 122 := by decide

theorem ex_2_5_v : 2 ^ 1 ∣ factSum {2, 5} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5} := by
  rw [ex_2_5]
  decide

theorem ex_1_2_5 : factSum {1, 2, 5} = 123 := by decide

theorem ex_1_2_5_v : 3 ^ 1 ∣ factSum {1, 2, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5} := by
  rw [ex_1_2_5]
  decide

theorem ex_3_5 : factSum {3, 5} = 126 := by decide

theorem ex_3_5_v : 2 ^ 1 ∣ factSum {3, 5} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5} := by
  rw [ex_3_5]
  decide

theorem ex_1_3_5 : factSum {1, 3, 5} = 127 := by decide

theorem ex_1_3_5_v : 127 ^ 1 ∣ factSum {1, 3, 5} ∧ ¬ 127 ^ 2 ∣ factSum {1, 3, 5} := by
  rw [ex_1_3_5]
  decide

theorem ex_1_2_3_5 : factSum {1, 2, 3, 5} = 129 := by decide

theorem ex_1_2_3_5_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5} := by
  rw [ex_1_2_3_5]
  decide

theorem ex_1_4_5 : factSum {1, 4, 5} = 145 := by decide

theorem ex_1_4_5_v : 5 ^ 1 ∣ factSum {1, 4, 5} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5} := by
  rw [ex_1_4_5]
  decide

theorem ex_2_4_5 : factSum {2, 4, 5} = 146 := by decide

theorem ex_2_4_5_v : 2 ^ 1 ∣ factSum {2, 4, 5} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5} := by
  rw [ex_2_4_5]
  decide

theorem ex_1_2_4_5 : factSum {1, 2, 4, 5} = 147 := by decide

theorem ex_1_2_4_5_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5} := by
  rw [ex_1_2_4_5]
  decide

theorem ex_3_4_5 : factSum {3, 4, 5} = 150 := by decide

theorem ex_3_4_5_v : 2 ^ 1 ∣ factSum {3, 4, 5} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5} := by
  rw [ex_3_4_5]
  decide

theorem ex_1_3_4_5 : factSum {1, 3, 4, 5} = 151 := by decide

theorem ex_1_3_4_5_v : 151 ^ 1 ∣ factSum {1, 3, 4, 5} ∧ ¬ 151 ^ 2 ∣ factSum {1, 3, 4, 5} := by
  rw [ex_1_3_4_5]
  decide

theorem ex_2_3_4_5 : factSum {2, 3, 4, 5} = 152 := by decide

theorem ex_2_3_4_5_v : 19 ^ 1 ∣ factSum {2, 3, 4, 5} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5} := by
  rw [ex_2_3_4_5]
  decide

theorem ex_1_2_3_4_5 : factSum {1, 2, 3, 4, 5} = 153 := by decide

theorem ex_1_2_3_4_5_v : 17 ^ 1 ∣ factSum {1, 2, 3, 4, 5} ∧ ¬ 17 ^ 2 ∣ factSum {1, 2, 3, 4, 5} := by
  rw [ex_1_2_3_4_5]
  decide

theorem ex_6 : factSum {6} = 720 := by decide

theorem ex_6_v : 5 ^ 1 ∣ factSum {6} ∧ ¬ 5 ^ 2 ∣ factSum {6} := by
  rw [ex_6]
  decide

theorem ex_1_6 : factSum {1, 6} = 721 := by decide

theorem ex_1_6_v : 7 ^ 1 ∣ factSum {1, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6} := by
  rw [ex_1_6]
  decide

theorem ex_2_6 : factSum {2, 6} = 722 := by decide

theorem ex_2_6_v : 2 ^ 1 ∣ factSum {2, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6} := by
  rw [ex_2_6]
  decide

theorem ex_1_2_6 : factSum {1, 2, 6} = 723 := by decide

theorem ex_1_2_6_v : 3 ^ 1 ∣ factSum {1, 2, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6} := by
  rw [ex_1_2_6]
  decide

theorem ex_3_6 : factSum {3, 6} = 726 := by decide

theorem ex_3_6_v : 2 ^ 1 ∣ factSum {3, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6} := by
  rw [ex_3_6]
  decide

theorem ex_1_3_6 : factSum {1, 3, 6} = 727 := by decide

theorem ex_1_3_6_v : 727 ^ 1 ∣ factSum {1, 3, 6} ∧ ¬ 727 ^ 2 ∣ factSum {1, 3, 6} := by
  rw [ex_1_3_6]
  decide

theorem ex_2_3_6 : factSum {2, 3, 6} = 728 := by decide

theorem ex_2_3_6_v : 7 ^ 1 ∣ factSum {2, 3, 6} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6} := by
  rw [ex_2_3_6]
  decide

theorem ex_4_6 : factSum {4, 6} = 744 := by decide

theorem ex_4_6_v : 3 ^ 1 ∣ factSum {4, 6} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6} := by
  rw [ex_4_6]
  decide

theorem ex_1_4_6 : factSum {1, 4, 6} = 745 := by decide

theorem ex_1_4_6_v : 5 ^ 1 ∣ factSum {1, 4, 6} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6} := by
  rw [ex_1_4_6]
  decide

theorem ex_2_4_6 : factSum {2, 4, 6} = 746 := by decide

theorem ex_2_4_6_v : 2 ^ 1 ∣ factSum {2, 4, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6} := by
  rw [ex_2_4_6]
  decide

theorem ex_1_2_4_6 : factSum {1, 2, 4, 6} = 747 := by decide

theorem ex_1_2_4_6_v : 83 ^ 1 ∣ factSum {1, 2, 4, 6} ∧ ¬ 83 ^ 2 ∣ factSum {1, 2, 4, 6} := by
  rw [ex_1_2_4_6]
  decide

theorem ex_3_4_6 : factSum {3, 4, 6} = 750 := by decide

theorem ex_3_4_6_v : 2 ^ 1 ∣ factSum {3, 4, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6} := by
  rw [ex_3_4_6]
  decide

theorem ex_1_3_4_6 : factSum {1, 3, 4, 6} = 751 := by decide

theorem ex_1_3_4_6_v : 751 ^ 1 ∣ factSum {1, 3, 4, 6} ∧ ¬ 751 ^ 2 ∣ factSum {1, 3, 4, 6} := by
  rw [ex_1_3_4_6]
  decide

theorem ex_2_3_4_6 : factSum {2, 3, 4, 6} = 752 := by decide

theorem ex_2_3_4_6_v : 47 ^ 1 ∣ factSum {2, 3, 4, 6} ∧ ¬ 47 ^ 2 ∣ factSum {2, 3, 4, 6} := by
  rw [ex_2_3_4_6]
  decide

theorem ex_1_2_3_4_6 : factSum {1, 2, 3, 4, 6} = 753 := by decide

theorem ex_1_2_3_4_6_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6} := by
  rw [ex_1_2_3_4_6]
  decide

theorem ex_5_6 : factSum {5, 6} = 840 := by decide

theorem ex_5_6_v : 3 ^ 1 ∣ factSum {5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6} := by
  rw [ex_5_6]
  decide

theorem ex_2_5_6 : factSum {2, 5, 6} = 842 := by decide

theorem ex_2_5_6_v : 2 ^ 1 ∣ factSum {2, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6} := by
  rw [ex_2_5_6]
  decide

theorem ex_1_2_5_6 : factSum {1, 2, 5, 6} = 843 := by decide

theorem ex_1_2_5_6_v : 3 ^ 1 ∣ factSum {1, 2, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6} := by
  rw [ex_1_2_5_6]
  decide

theorem ex_3_5_6 : factSum {3, 5, 6} = 846 := by decide

theorem ex_3_5_6_v : 2 ^ 1 ∣ factSum {3, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6} := by
  rw [ex_3_5_6]
  decide

theorem ex_1_3_5_6 : factSum {1, 3, 5, 6} = 847 := by decide

theorem ex_1_3_5_6_v : 7 ^ 1 ∣ factSum {1, 3, 5, 6} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6} := by
  rw [ex_1_3_5_6]
  decide

theorem ex_2_3_5_6 : factSum {2, 3, 5, 6} = 848 := by decide

theorem ex_2_3_5_6_v : 53 ^ 1 ∣ factSum {2, 3, 5, 6} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 5, 6} := by
  rw [ex_2_3_5_6]
  decide

theorem ex_1_2_3_5_6 : factSum {1, 2, 3, 5, 6} = 849 := by decide

theorem ex_1_2_3_5_6_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6} := by
  rw [ex_1_2_3_5_6]
  decide

theorem ex_1_4_5_6 : factSum {1, 4, 5, 6} = 865 := by decide

theorem ex_1_4_5_6_v : 5 ^ 1 ∣ factSum {1, 4, 5, 6} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6} := by
  rw [ex_1_4_5_6]
  decide

theorem ex_2_4_5_6 : factSum {2, 4, 5, 6} = 866 := by decide

theorem ex_2_4_5_6_v : 2 ^ 1 ∣ factSum {2, 4, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6} := by
  rw [ex_2_4_5_6]
  decide

theorem ex_1_2_4_5_6 : factSum {1, 2, 4, 5, 6} = 867 := by decide

theorem ex_1_2_4_5_6_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6} := by
  rw [ex_1_2_4_5_6]
  decide

theorem ex_3_4_5_6 : factSum {3, 4, 5, 6} = 870 := by decide

theorem ex_3_4_5_6_v : 2 ^ 1 ∣ factSum {3, 4, 5, 6} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6} := by
  rw [ex_3_4_5_6]
  decide

theorem ex_1_3_4_5_6 : factSum {1, 3, 4, 5, 6} = 871 := by decide

theorem ex_1_3_4_5_6_v : 13 ^ 1 ∣ factSum {1, 3, 4, 5, 6} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 5, 6} := by
  rw [ex_1_3_4_5_6]
  decide

theorem ex_2_3_4_5_6 : factSum {2, 3, 4, 5, 6} = 872 := by decide

theorem ex_2_3_4_5_6_v : 109 ^ 1 ∣ factSum {2, 3, 4, 5, 6} ∧ ¬ 109 ^ 2 ∣ factSum {2, 3, 4, 5, 6} := by
  rw [ex_2_3_4_5_6]
  decide

theorem ex_1_2_3_4_5_6 : factSum {1, 2, 3, 4, 5, 6} = 873 := by decide

theorem ex_1_2_3_4_5_6_v : 97 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6} ∧ ¬ 97 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6} := by
  rw [ex_1_2_3_4_5_6]
  decide

theorem ex_7 : factSum {7} = 5040 := by decide

theorem ex_7_v : 5 ^ 1 ∣ factSum {7} ∧ ¬ 5 ^ 2 ∣ factSum {7} := by
  rw [ex_7]
  decide

theorem ex_2_7 : factSum {2, 7} = 5042 := by decide

theorem ex_2_7_v : 2 ^ 1 ∣ factSum {2, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7} := by
  rw [ex_2_7]
  decide

theorem ex_1_2_7 : factSum {1, 2, 7} = 5043 := by decide

theorem ex_1_2_7_v : 3 ^ 1 ∣ factSum {1, 2, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7} := by
  rw [ex_1_2_7]
  decide

theorem ex_3_7 : factSum {3, 7} = 5046 := by decide

theorem ex_3_7_v : 2 ^ 1 ∣ factSum {3, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7} := by
  rw [ex_3_7]
  decide

theorem ex_1_3_7 : factSum {1, 3, 7} = 5047 := by decide

theorem ex_1_3_7_v : 103 ^ 1 ∣ factSum {1, 3, 7} ∧ ¬ 103 ^ 2 ∣ factSum {1, 3, 7} := by
  rw [ex_1_3_7]
  decide

theorem ex_2_3_7 : factSum {2, 3, 7} = 5048 := by decide

theorem ex_2_3_7_v : 631 ^ 1 ∣ factSum {2, 3, 7} ∧ ¬ 631 ^ 2 ∣ factSum {2, 3, 7} := by
  rw [ex_2_3_7]
  decide

theorem ex_1_2_3_7 : factSum {1, 2, 3, 7} = 5049 := by decide

theorem ex_1_2_3_7_v : 11 ^ 1 ∣ factSum {1, 2, 3, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 7} := by
  rw [ex_1_2_3_7]
  decide

theorem ex_4_7 : factSum {4, 7} = 5064 := by decide

theorem ex_4_7_v : 3 ^ 1 ∣ factSum {4, 7} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7} := by
  rw [ex_4_7]
  decide

theorem ex_1_4_7 : factSum {1, 4, 7} = 5065 := by decide

theorem ex_1_4_7_v : 5 ^ 1 ∣ factSum {1, 4, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7} := by
  rw [ex_1_4_7]
  decide

theorem ex_2_4_7 : factSum {2, 4, 7} = 5066 := by decide

theorem ex_2_4_7_v : 2 ^ 1 ∣ factSum {2, 4, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7} := by
  rw [ex_2_4_7]
  decide

theorem ex_1_2_4_7 : factSum {1, 2, 4, 7} = 5067 := by decide

theorem ex_1_2_4_7_v : 563 ^ 1 ∣ factSum {1, 2, 4, 7} ∧ ¬ 563 ^ 2 ∣ factSum {1, 2, 4, 7} := by
  rw [ex_1_2_4_7]
  decide

theorem ex_3_4_7 : factSum {3, 4, 7} = 5070 := by decide

theorem ex_3_4_7_v : 2 ^ 1 ∣ factSum {3, 4, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7} := by
  rw [ex_3_4_7]
  decide

theorem ex_1_3_4_7 : factSum {1, 3, 4, 7} = 5071 := by decide

theorem ex_1_3_4_7_v : 11 ^ 1 ∣ factSum {1, 3, 4, 7} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 4, 7} := by
  rw [ex_1_3_4_7]
  decide

theorem ex_2_3_4_7 : factSum {2, 3, 4, 7} = 5072 := by decide

theorem ex_2_3_4_7_v : 317 ^ 1 ∣ factSum {2, 3, 4, 7} ∧ ¬ 317 ^ 2 ∣ factSum {2, 3, 4, 7} := by
  rw [ex_2_3_4_7]
  decide

theorem ex_1_2_3_4_7 : factSum {1, 2, 3, 4, 7} = 5073 := by decide

theorem ex_1_2_3_4_7_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7} := by
  rw [ex_1_2_3_4_7]
  decide

theorem ex_5_7 : factSum {5, 7} = 5160 := by decide

theorem ex_5_7_v : 3 ^ 1 ∣ factSum {5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7} := by
  rw [ex_5_7]
  decide

theorem ex_1_5_7 : factSum {1, 5, 7} = 5161 := by decide

theorem ex_1_5_7_v : 13 ^ 1 ∣ factSum {1, 5, 7} ∧ ¬ 13 ^ 2 ∣ factSum {1, 5, 7} := by
  rw [ex_1_5_7]
  decide

theorem ex_2_5_7 : factSum {2, 5, 7} = 5162 := by decide

theorem ex_2_5_7_v : 2 ^ 1 ∣ factSum {2, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7} := by
  rw [ex_2_5_7]
  decide

theorem ex_1_2_5_7 : factSum {1, 2, 5, 7} = 5163 := by decide

theorem ex_1_2_5_7_v : 3 ^ 1 ∣ factSum {1, 2, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7} := by
  rw [ex_1_2_5_7]
  decide

theorem ex_3_5_7 : factSum {3, 5, 7} = 5166 := by decide

theorem ex_3_5_7_v : 2 ^ 1 ∣ factSum {3, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7} := by
  rw [ex_3_5_7]
  decide

theorem ex_1_3_5_7 : factSum {1, 3, 5, 7} = 5167 := by decide

theorem ex_1_3_5_7_v : 5167 ^ 1 ∣ factSum {1, 3, 5, 7} ∧ ¬ 5167 ^ 2 ∣ factSum {1, 3, 5, 7} := by
  rw [ex_1_3_5_7]
  decide

theorem ex_2_3_5_7 : factSum {2, 3, 5, 7} = 5168 := by decide

theorem ex_2_3_5_7_v : 17 ^ 1 ∣ factSum {2, 3, 5, 7} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 5, 7} := by
  rw [ex_2_3_5_7]
  decide

theorem ex_1_2_3_5_7 : factSum {1, 2, 3, 5, 7} = 5169 := by decide

theorem ex_1_2_3_5_7_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7} := by
  rw [ex_1_2_3_5_7]
  decide

theorem ex_1_4_5_7 : factSum {1, 4, 5, 7} = 5185 := by decide

theorem ex_1_4_5_7_v : 5 ^ 1 ∣ factSum {1, 4, 5, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7} := by
  rw [ex_1_4_5_7]
  decide

theorem ex_2_4_5_7 : factSum {2, 4, 5, 7} = 5186 := by decide

theorem ex_2_4_5_7_v : 2 ^ 1 ∣ factSum {2, 4, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7} := by
  rw [ex_2_4_5_7]
  decide

theorem ex_1_2_4_5_7 : factSum {1, 2, 4, 5, 7} = 5187 := by decide

theorem ex_1_2_4_5_7_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7} := by
  rw [ex_1_2_4_5_7]
  decide

theorem ex_3_4_5_7 : factSum {3, 4, 5, 7} = 5190 := by decide

theorem ex_3_4_5_7_v : 2 ^ 1 ∣ factSum {3, 4, 5, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7} := by
  rw [ex_3_4_5_7]
  decide

theorem ex_1_3_4_5_7 : factSum {1, 3, 4, 5, 7} = 5191 := by decide

theorem ex_1_3_4_5_7_v : 29 ^ 1 ∣ factSum {1, 3, 4, 5, 7} ∧ ¬ 29 ^ 2 ∣ factSum {1, 3, 4, 5, 7} := by
  rw [ex_1_3_4_5_7]
  decide

theorem ex_2_3_4_5_7 : factSum {2, 3, 4, 5, 7} = 5192 := by decide

theorem ex_2_3_4_5_7_v : 11 ^ 1 ∣ factSum {2, 3, 4, 5, 7} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 5, 7} := by
  rw [ex_2_3_4_5_7]
  decide

theorem ex_1_2_3_4_5_7 : factSum {1, 2, 3, 4, 5, 7} = 5193 := by decide

theorem ex_1_2_3_4_5_7_v : 577 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7} ∧ ¬ 577 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7} := by
  rw [ex_1_2_3_4_5_7]
  decide

theorem ex_6_7 : factSum {6, 7} = 5760 := by decide

theorem ex_6_7_v : 5 ^ 1 ∣ factSum {6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7} := by
  rw [ex_6_7]
  decide

theorem ex_1_6_7 : factSum {1, 6, 7} = 5761 := by decide

theorem ex_1_6_7_v : 7 ^ 1 ∣ factSum {1, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7} := by
  rw [ex_1_6_7]
  decide

theorem ex_2_6_7 : factSum {2, 6, 7} = 5762 := by decide

theorem ex_2_6_7_v : 2 ^ 1 ∣ factSum {2, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7} := by
  rw [ex_2_6_7]
  decide

theorem ex_1_2_6_7 : factSum {1, 2, 6, 7} = 5763 := by decide

theorem ex_1_2_6_7_v : 3 ^ 1 ∣ factSum {1, 2, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7} := by
  rw [ex_1_2_6_7]
  decide

theorem ex_3_6_7 : factSum {3, 6, 7} = 5766 := by decide

theorem ex_3_6_7_v : 2 ^ 1 ∣ factSum {3, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7} := by
  rw [ex_3_6_7]
  decide

theorem ex_1_3_6_7 : factSum {1, 3, 6, 7} = 5767 := by decide

theorem ex_1_3_6_7_v : 73 ^ 1 ∣ factSum {1, 3, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 3, 6, 7} := by
  rw [ex_1_3_6_7]
  decide

theorem ex_2_3_6_7 : factSum {2, 3, 6, 7} = 5768 := by decide

theorem ex_2_3_6_7_v : 7 ^ 1 ∣ factSum {2, 3, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7} := by
  rw [ex_2_3_6_7]
  decide

theorem ex_1_2_3_6_7 : factSum {1, 2, 3, 6, 7} = 5769 := by decide

theorem ex_1_2_3_6_7_v : 641 ^ 1 ∣ factSum {1, 2, 3, 6, 7} ∧ ¬ 641 ^ 2 ∣ factSum {1, 2, 3, 6, 7} := by
  rw [ex_1_2_3_6_7]
  decide

theorem ex_4_6_7 : factSum {4, 6, 7} = 5784 := by decide

theorem ex_4_6_7_v : 3 ^ 1 ∣ factSum {4, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7} := by
  rw [ex_4_6_7]
  decide

theorem ex_1_4_6_7 : factSum {1, 4, 6, 7} = 5785 := by decide

theorem ex_1_4_6_7_v : 5 ^ 1 ∣ factSum {1, 4, 6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7} := by
  rw [ex_1_4_6_7]
  decide

theorem ex_2_4_6_7 : factSum {2, 4, 6, 7} = 5786 := by decide

theorem ex_2_4_6_7_v : 2 ^ 1 ∣ factSum {2, 4, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7} := by
  rw [ex_2_4_6_7]
  decide

theorem ex_1_2_4_6_7 : factSum {1, 2, 4, 6, 7} = 5787 := by decide

theorem ex_1_2_4_6_7_v : 643 ^ 1 ∣ factSum {1, 2, 4, 6, 7} ∧ ¬ 643 ^ 2 ∣ factSum {1, 2, 4, 6, 7} := by
  rw [ex_1_2_4_6_7]
  decide

theorem ex_3_4_6_7 : factSum {3, 4, 6, 7} = 5790 := by decide

theorem ex_3_4_6_7_v : 2 ^ 1 ∣ factSum {3, 4, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7} := by
  rw [ex_3_4_6_7]
  decide

theorem ex_1_3_4_6_7 : factSum {1, 3, 4, 6, 7} = 5791 := by decide

theorem ex_1_3_4_6_7_v : 5791 ^ 1 ∣ factSum {1, 3, 4, 6, 7} ∧ ¬ 5791 ^ 2 ∣ factSum {1, 3, 4, 6, 7} := by
  rw [ex_1_3_4_6_7]
  decide

theorem ex_2_3_4_6_7 : factSum {2, 3, 4, 6, 7} = 5792 := by decide

theorem ex_2_3_4_6_7_v : 181 ^ 1 ∣ factSum {2, 3, 4, 6, 7} ∧ ¬ 181 ^ 2 ∣ factSum {2, 3, 4, 6, 7} := by
  rw [ex_2_3_4_6_7]
  decide

theorem ex_1_2_3_4_6_7 : factSum {1, 2, 3, 4, 6, 7} = 5793 := by decide

theorem ex_1_2_3_4_6_7_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7} := by
  rw [ex_1_2_3_4_6_7]
  decide

theorem ex_5_6_7 : factSum {5, 6, 7} = 5880 := by decide

theorem ex_5_6_7_v : 3 ^ 1 ∣ factSum {5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7} := by
  rw [ex_5_6_7]
  decide

theorem ex_1_5_6_7 : factSum {1, 5, 6, 7} = 5881 := by decide

theorem ex_1_5_6_7_v : 5881 ^ 1 ∣ factSum {1, 5, 6, 7} ∧ ¬ 5881 ^ 2 ∣ factSum {1, 5, 6, 7} := by
  rw [ex_1_5_6_7]
  decide

theorem ex_2_5_6_7 : factSum {2, 5, 6, 7} = 5882 := by decide

theorem ex_2_5_6_7_v : 2 ^ 1 ∣ factSum {2, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7} := by
  rw [ex_2_5_6_7]
  decide

theorem ex_1_2_5_6_7 : factSum {1, 2, 5, 6, 7} = 5883 := by decide

theorem ex_1_2_5_6_7_v : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7} := by
  rw [ex_1_2_5_6_7]
  decide

theorem ex_3_5_6_7 : factSum {3, 5, 6, 7} = 5886 := by decide

theorem ex_3_5_6_7_v : 2 ^ 1 ∣ factSum {3, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7} := by
  rw [ex_3_5_6_7]
  decide

theorem ex_1_3_5_6_7 : factSum {1, 3, 5, 6, 7} = 5887 := by decide

theorem ex_1_3_5_6_7_v : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 7} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 7} := by
  rw [ex_1_3_5_6_7]
  decide

theorem ex_2_3_5_6_7 : factSum {2, 3, 5, 6, 7} = 5888 := by decide

theorem ex_2_3_5_6_7_v : 23 ^ 1 ∣ factSum {2, 3, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {2, 3, 5, 6, 7} := by
  rw [ex_2_3_5_6_7]
  decide

theorem ex_1_2_3_5_6_7 : factSum {1, 2, 3, 5, 6, 7} = 5889 := by decide

theorem ex_1_2_3_5_6_7_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7} := by
  rw [ex_1_2_3_5_6_7]
  decide

theorem ex_4_5_6_7 : factSum {4, 5, 6, 7} = 5904 := by decide

theorem ex_4_5_6_7_v : 41 ^ 1 ∣ factSum {4, 5, 6, 7} ∧ ¬ 41 ^ 2 ∣ factSum {4, 5, 6, 7} := by
  rw [ex_4_5_6_7]
  decide

theorem ex_1_4_5_6_7 : factSum {1, 4, 5, 6, 7} = 5905 := by decide

theorem ex_1_4_5_6_7_v : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 7} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 7} := by
  rw [ex_1_4_5_6_7]
  decide

theorem ex_2_4_5_6_7 : factSum {2, 4, 5, 6, 7} = 5906 := by decide

theorem ex_2_4_5_6_7_v : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7} := by
  rw [ex_2_4_5_6_7]
  decide

theorem ex_1_2_4_5_6_7 : factSum {1, 2, 4, 5, 6, 7} = 5907 := by decide

theorem ex_1_2_4_5_6_7_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7} := by
  rw [ex_1_2_4_5_6_7]
  decide

theorem ex_3_4_5_6_7 : factSum {3, 4, 5, 6, 7} = 5910 := by decide

theorem ex_3_4_5_6_7_v : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7} := by
  rw [ex_3_4_5_6_7]
  decide

theorem ex_1_3_4_5_6_7 : factSum {1, 3, 4, 5, 6, 7} = 5911 := by decide

theorem ex_1_3_4_5_6_7_v : 23 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7} := by
  rw [ex_1_3_4_5_6_7]
  decide

theorem ex_2_3_4_5_6_7 : factSum {2, 3, 4, 5, 6, 7} = 5912 := by decide

theorem ex_2_3_4_5_6_7_v : 739 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7} ∧ ¬ 739 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7} := by
  rw [ex_2_3_4_5_6_7]
  decide

theorem ex_1_2_3_4_5_6_7 : factSum {1, 2, 3, 4, 5, 6, 7} = 5913 := by decide

theorem ex_1_2_3_4_5_6_7_v : 73 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7} ∧ ¬ 73 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7} := by
  rw [ex_1_2_3_4_5_6_7]
  decide

theorem ex_8 : factSum {8} = 40320 := by decide

theorem ex_8_v : 5 ^ 1 ∣ factSum {8} ∧ ¬ 5 ^ 2 ∣ factSum {8} := by
  rw [ex_8]
  decide

theorem ex_1_8 : factSum {1, 8} = 40321 := by decide

theorem ex_1_8_v : 61 ^ 1 ∣ factSum {1, 8} ∧ ¬ 61 ^ 2 ∣ factSum {1, 8} := by
  rw [ex_1_8]
  decide

theorem ex_2_8 : factSum {2, 8} = 40322 := by decide

theorem ex_2_8_v : 2 ^ 1 ∣ factSum {2, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 8} := by
  rw [ex_2_8]
  decide

theorem ex_1_2_8 : factSum {1, 2, 8} = 40323 := by decide

theorem ex_1_2_8_v : 3 ^ 1 ∣ factSum {1, 2, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 8} := by
  rw [ex_1_2_8]
  decide

theorem ex_3_8 : factSum {3, 8} = 40326 := by decide

theorem ex_3_8_v : 2 ^ 1 ∣ factSum {3, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 8} := by
  rw [ex_3_8]
  decide

theorem ex_1_3_8 : factSum {1, 3, 8} = 40327 := by decide

theorem ex_1_3_8_v : 823 ^ 1 ∣ factSum {1, 3, 8} ∧ ¬ 823 ^ 2 ∣ factSum {1, 3, 8} := by
  rw [ex_1_3_8]
  decide

theorem ex_1_2_3_8 : factSum {1, 2, 3, 8} = 40329 := by decide

theorem ex_1_2_3_8_v : 4481 ^ 1 ∣ factSum {1, 2, 3, 8} ∧ ¬ 4481 ^ 2 ∣ factSum {1, 2, 3, 8} := by
  rw [ex_1_2_3_8]
  decide

theorem ex_4_8 : factSum {4, 8} = 40344 := by decide

theorem ex_4_8_v : 3 ^ 1 ∣ factSum {4, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 8} := by
  rw [ex_4_8]
  decide

theorem ex_1_4_8 : factSum {1, 4, 8} = 40345 := by decide

theorem ex_1_4_8_v : 5 ^ 1 ∣ factSum {1, 4, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 8} := by
  rw [ex_1_4_8]
  decide

theorem ex_2_4_8 : factSum {2, 4, 8} = 40346 := by decide

theorem ex_2_4_8_v : 2 ^ 1 ∣ factSum {2, 4, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 8} := by
  rw [ex_2_4_8]
  decide

theorem ex_1_2_4_8 : factSum {1, 2, 4, 8} = 40347 := by decide

theorem ex_1_2_4_8_v : 4483 ^ 1 ∣ factSum {1, 2, 4, 8} ∧ ¬ 4483 ^ 2 ∣ factSum {1, 2, 4, 8} := by
  rw [ex_1_2_4_8]
  decide

theorem ex_3_4_8 : factSum {3, 4, 8} = 40350 := by decide

theorem ex_3_4_8_v : 2 ^ 1 ∣ factSum {3, 4, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 8} := by
  rw [ex_3_4_8]
  decide

theorem ex_1_3_4_8 : factSum {1, 3, 4, 8} = 40351 := by decide

theorem ex_1_3_4_8_v : 40351 ^ 1 ∣ factSum {1, 3, 4, 8} ∧ ¬ 40351 ^ 2 ∣ factSum {1, 3, 4, 8} := by
  rw [ex_1_3_4_8]
  decide

theorem ex_2_3_4_8 : factSum {2, 3, 4, 8} = 40352 := by decide

theorem ex_2_3_4_8_v : 13 ^ 1 ∣ factSum {2, 3, 4, 8} ∧ ¬ 13 ^ 2 ∣ factSum {2, 3, 4, 8} := by
  rw [ex_2_3_4_8]
  decide

theorem ex_1_2_3_4_8 : factSum {1, 2, 3, 4, 8} = 40353 := by decide

theorem ex_1_2_3_4_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 8} := by
  rw [ex_1_2_3_4_8]
  decide

theorem ex_5_8 : factSum {5, 8} = 40440 := by decide

theorem ex_5_8_v : 3 ^ 1 ∣ factSum {5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 8} := by
  rw [ex_5_8]
  decide

theorem ex_1_5_8 : factSum {1, 5, 8} = 40441 := by decide

theorem ex_1_5_8_v : 37 ^ 1 ∣ factSum {1, 5, 8} ∧ ¬ 37 ^ 2 ∣ factSum {1, 5, 8} := by
  rw [ex_1_5_8]
  decide

theorem ex_2_5_8 : factSum {2, 5, 8} = 40442 := by decide

theorem ex_2_5_8_v : 2 ^ 1 ∣ factSum {2, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 8} := by
  rw [ex_2_5_8]
  decide

theorem ex_1_2_5_8 : factSum {1, 2, 5, 8} = 40443 := by decide

theorem ex_1_2_5_8_v : 3 ^ 1 ∣ factSum {1, 2, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 8} := by
  rw [ex_1_2_5_8]
  decide

theorem ex_3_5_8 : factSum {3, 5, 8} = 40446 := by decide

theorem ex_3_5_8_v : 2 ^ 1 ∣ factSum {3, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 8} := by
  rw [ex_3_5_8]
  decide

theorem ex_1_3_5_8 : factSum {1, 3, 5, 8} = 40447 := by decide

theorem ex_1_3_5_8_v : 11 ^ 1 ∣ factSum {1, 3, 5, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 3, 5, 8} := by
  rw [ex_1_3_5_8]
  decide

theorem ex_2_3_5_8 : factSum {2, 3, 5, 8} = 40448 := by decide

theorem ex_2_3_5_8_v : 79 ^ 1 ∣ factSum {2, 3, 5, 8} ∧ ¬ 79 ^ 2 ∣ factSum {2, 3, 5, 8} := by
  rw [ex_2_3_5_8]
  decide

theorem ex_1_2_3_5_8 : factSum {1, 2, 3, 5, 8} = 40449 := by decide

theorem ex_1_2_3_5_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 8} := by
  rw [ex_1_2_3_5_8]
  decide

theorem ex_4_5_8 : factSum {4, 5, 8} = 40464 := by decide

theorem ex_4_5_8_v : 281 ^ 1 ∣ factSum {4, 5, 8} ∧ ¬ 281 ^ 2 ∣ factSum {4, 5, 8} := by
  rw [ex_4_5_8]
  decide

theorem ex_1_4_5_8 : factSum {1, 4, 5, 8} = 40465 := by decide

theorem ex_1_4_5_8_v : 5 ^ 1 ∣ factSum {1, 4, 5, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 8} := by
  rw [ex_1_4_5_8]
  decide

theorem ex_2_4_5_8 : factSum {2, 4, 5, 8} = 40466 := by decide

theorem ex_2_4_5_8_v : 2 ^ 1 ∣ factSum {2, 4, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 8} := by
  rw [ex_2_4_5_8]
  decide

theorem ex_1_2_4_5_8 : factSum {1, 2, 4, 5, 8} = 40467 := by decide

theorem ex_1_2_4_5_8_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 8} := by
  rw [ex_1_2_4_5_8]
  decide

theorem ex_3_4_5_8 : factSum {3, 4, 5, 8} = 40470 := by decide

theorem ex_3_4_5_8_v : 2 ^ 1 ∣ factSum {3, 4, 5, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 8} := by
  rw [ex_3_4_5_8]
  decide

theorem ex_1_3_4_5_8 : factSum {1, 3, 4, 5, 8} = 40471 := by decide

theorem ex_1_3_4_5_8_v : 40471 ^ 1 ∣ factSum {1, 3, 4, 5, 8} ∧ ¬ 40471 ^ 2 ∣ factSum {1, 3, 4, 5, 8} := by
  rw [ex_1_3_4_5_8]
  decide

theorem ex_2_3_4_5_8 : factSum {2, 3, 4, 5, 8} = 40472 := by decide

theorem ex_2_3_4_5_8_v : 5059 ^ 1 ∣ factSum {2, 3, 4, 5, 8} ∧ ¬ 5059 ^ 2 ∣ factSum {2, 3, 4, 5, 8} := by
  rw [ex_2_3_4_5_8]
  decide

theorem ex_1_2_3_4_5_8 : factSum {1, 2, 3, 4, 5, 8} = 40473 := by decide

theorem ex_1_2_3_4_5_8_v : 1499 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 8} ∧ ¬ 1499 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 8} := by
  rw [ex_1_2_3_4_5_8]
  decide

theorem ex_6_8 : factSum {6, 8} = 41040 := by decide

theorem ex_6_8_v : 5 ^ 1 ∣ factSum {6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {6, 8} := by
  rw [ex_6_8]
  decide

theorem ex_1_6_8 : factSum {1, 6, 8} = 41041 := by decide

theorem ex_1_6_8_v : 7 ^ 1 ∣ factSum {1, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 8} := by
  rw [ex_1_6_8]
  decide

theorem ex_2_6_8 : factSum {2, 6, 8} = 41042 := by decide

theorem ex_2_6_8_v : 2 ^ 1 ∣ factSum {2, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 8} := by
  rw [ex_2_6_8]
  decide

theorem ex_1_2_6_8 : factSum {1, 2, 6, 8} = 41043 := by decide

theorem ex_1_2_6_8_v : 3 ^ 1 ∣ factSum {1, 2, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 8} := by
  rw [ex_1_2_6_8]
  decide

theorem ex_3_6_8 : factSum {3, 6, 8} = 41046 := by decide

theorem ex_3_6_8_v : 2 ^ 1 ∣ factSum {3, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 8} := by
  rw [ex_3_6_8]
  decide

theorem ex_1_3_6_8 : factSum {1, 3, 6, 8} = 41047 := by decide

theorem ex_1_3_6_8_v : 41047 ^ 1 ∣ factSum {1, 3, 6, 8} ∧ ¬ 41047 ^ 2 ∣ factSum {1, 3, 6, 8} := by
  rw [ex_1_3_6_8]
  decide

theorem ex_2_3_6_8 : factSum {2, 3, 6, 8} = 41048 := by decide

theorem ex_2_3_6_8_v : 7 ^ 1 ∣ factSum {2, 3, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 8} := by
  rw [ex_2_3_6_8]
  decide

theorem ex_1_2_3_6_8 : factSum {1, 2, 3, 6, 8} = 41049 := by decide

theorem ex_1_2_3_6_8_v : 4561 ^ 1 ∣ factSum {1, 2, 3, 6, 8} ∧ ¬ 4561 ^ 2 ∣ factSum {1, 2, 3, 6, 8} := by
  rw [ex_1_2_3_6_8]
  decide

theorem ex_4_6_8 : factSum {4, 6, 8} = 41064 := by decide

theorem ex_4_6_8_v : 3 ^ 1 ∣ factSum {4, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 8} := by
  rw [ex_4_6_8]
  decide

theorem ex_1_4_6_8 : factSum {1, 4, 6, 8} = 41065 := by decide

theorem ex_1_4_6_8_v : 5 ^ 1 ∣ factSum {1, 4, 6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 8} := by
  rw [ex_1_4_6_8]
  decide

theorem ex_2_4_6_8 : factSum {2, 4, 6, 8} = 41066 := by decide

theorem ex_2_4_6_8_v : 2 ^ 1 ∣ factSum {2, 4, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 8} := by
  rw [ex_2_4_6_8]
  decide

theorem ex_3_4_6_8 : factSum {3, 4, 6, 8} = 41070 := by decide

theorem ex_3_4_6_8_v : 2 ^ 1 ∣ factSum {3, 4, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 8} := by
  rw [ex_3_4_6_8]
  decide

theorem ex_1_3_4_6_8 : factSum {1, 3, 4, 6, 8} = 41071 := by decide

theorem ex_1_3_4_6_8_v : 67 ^ 1 ∣ factSum {1, 3, 4, 6, 8} ∧ ¬ 67 ^ 2 ∣ factSum {1, 3, 4, 6, 8} := by
  rw [ex_1_3_4_6_8]
  decide

theorem ex_2_3_4_6_8 : factSum {2, 3, 4, 6, 8} = 41072 := by decide

theorem ex_2_3_4_6_8_v : 17 ^ 1 ∣ factSum {2, 3, 4, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {2, 3, 4, 6, 8} := by
  rw [ex_2_3_4_6_8]
  decide

theorem ex_1_2_3_4_6_8 : factSum {1, 2, 3, 4, 6, 8} = 41073 := by decide

theorem ex_1_2_3_4_6_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 8} := by
  rw [ex_1_2_3_4_6_8]
  decide

theorem ex_5_6_8 : factSum {5, 6, 8} = 41160 := by decide

theorem ex_5_6_8_v : 3 ^ 1 ∣ factSum {5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 8} := by
  rw [ex_5_6_8]
  decide

theorem ex_1_5_6_8 : factSum {1, 5, 6, 8} = 41161 := by decide

theorem ex_1_5_6_8_v : 41161 ^ 1 ∣ factSum {1, 5, 6, 8} ∧ ¬ 41161 ^ 2 ∣ factSum {1, 5, 6, 8} := by
  rw [ex_1_5_6_8]
  decide

theorem ex_2_5_6_8 : factSum {2, 5, 6, 8} = 41162 := by decide

theorem ex_2_5_6_8_v : 2 ^ 1 ∣ factSum {2, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 8} := by
  rw [ex_2_5_6_8]
  decide

theorem ex_1_2_5_6_8 : factSum {1, 2, 5, 6, 8} = 41163 := by decide

theorem ex_1_2_5_6_8_v : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 8} := by
  rw [ex_1_2_5_6_8]
  decide

theorem ex_3_5_6_8 : factSum {3, 5, 6, 8} = 41166 := by decide

theorem ex_3_5_6_8_v : 2 ^ 1 ∣ factSum {3, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 8} := by
  rw [ex_3_5_6_8]
  decide

theorem ex_1_3_5_6_8 : factSum {1, 3, 5, 6, 8} = 41167 := by decide

theorem ex_1_3_5_6_8_v : 7 ^ 1 ∣ factSum {1, 3, 5, 6, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 5, 6, 8} := by
  rw [ex_1_3_5_6_8]
  decide

theorem ex_2_3_5_6_8 : factSum {2, 3, 5, 6, 8} = 41168 := by decide

theorem ex_2_3_5_6_8_v : 31 ^ 1 ∣ factSum {2, 3, 5, 6, 8} ∧ ¬ 31 ^ 2 ∣ factSum {2, 3, 5, 6, 8} := by
  rw [ex_2_3_5_6_8]
  decide

theorem ex_1_2_3_5_6_8 : factSum {1, 2, 3, 5, 6, 8} = 41169 := by decide

theorem ex_1_2_3_5_6_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 8} := by
  rw [ex_1_2_3_5_6_8]
  decide

theorem ex_4_5_6_8 : factSum {4, 5, 6, 8} = 41184 := by decide

theorem ex_4_5_6_8_v : 11 ^ 1 ∣ factSum {4, 5, 6, 8} ∧ ¬ 11 ^ 2 ∣ factSum {4, 5, 6, 8} := by
  rw [ex_4_5_6_8]
  decide

theorem ex_1_4_5_6_8 : factSum {1, 4, 5, 6, 8} = 41185 := by decide

theorem ex_1_4_5_6_8_v : 5 ^ 1 ∣ factSum {1, 4, 5, 6, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 6, 8} := by
  rw [ex_1_4_5_6_8]
  decide

theorem ex_2_4_5_6_8 : factSum {2, 4, 5, 6, 8} = 41186 := by decide

theorem ex_2_4_5_6_8_v : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 8} := by
  rw [ex_2_4_5_6_8]
  decide

theorem ex_1_2_4_5_6_8 : factSum {1, 2, 4, 5, 6, 8} = 41187 := by decide

theorem ex_1_2_4_5_6_8_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 8} := by
  rw [ex_1_2_4_5_6_8]
  decide

theorem ex_3_4_5_6_8 : factSum {3, 4, 5, 6, 8} = 41190 := by decide

theorem ex_3_4_5_6_8_v : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 8} := by
  rw [ex_3_4_5_6_8]
  decide

theorem ex_1_3_4_5_6_8 : factSum {1, 3, 4, 5, 6, 8} = 41191 := by decide

theorem ex_1_3_4_5_6_8_v : 17 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 8} := by
  rw [ex_1_3_4_5_6_8]
  decide

theorem ex_2_3_4_5_6_8 : factSum {2, 3, 4, 5, 6, 8} = 41192 := by decide

theorem ex_2_3_4_5_6_8_v : 19 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 8} ∧ ¬ 19 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 8} := by
  rw [ex_2_3_4_5_6_8]
  decide

theorem ex_1_2_3_4_5_6_8 : factSum {1, 2, 3, 4, 5, 6, 8} = 41193 := by decide

theorem ex_1_2_3_4_5_6_8_v : 23 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 8} := by
  rw [ex_1_2_3_4_5_6_8]
  decide

theorem ex_7_8 : factSum {7, 8} = 45360 := by decide

theorem ex_7_8_v : 5 ^ 1 ∣ factSum {7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {7, 8} := by
  rw [ex_7_8]
  decide

theorem ex_1_7_8 : factSum {1, 7, 8} = 45361 := by decide

theorem ex_1_7_8_v : 45361 ^ 1 ∣ factSum {1, 7, 8} ∧ ¬ 45361 ^ 2 ∣ factSum {1, 7, 8} := by
  rw [ex_1_7_8]
  decide

theorem ex_2_7_8 : factSum {2, 7, 8} = 45362 := by decide

theorem ex_2_7_8_v : 2 ^ 1 ∣ factSum {2, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 7, 8} := by
  rw [ex_2_7_8]
  decide

theorem ex_1_2_7_8 : factSum {1, 2, 7, 8} = 45363 := by decide

theorem ex_1_2_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 7, 8} := by
  rw [ex_1_2_7_8]
  decide

theorem ex_3_7_8 : factSum {3, 7, 8} = 45366 := by decide

theorem ex_3_7_8_v : 2 ^ 1 ∣ factSum {3, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 7, 8} := by
  rw [ex_3_7_8]
  decide

theorem ex_1_3_7_8 : factSum {1, 3, 7, 8} = 45367 := by decide

theorem ex_1_3_7_8_v : 7 ^ 1 ∣ factSum {1, 3, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 3, 7, 8} := by
  rw [ex_1_3_7_8]
  decide

theorem ex_2_3_7_8 : factSum {2, 3, 7, 8} = 45368 := by decide

theorem ex_2_3_7_8_v : 53 ^ 1 ∣ factSum {2, 3, 7, 8} ∧ ¬ 53 ^ 2 ∣ factSum {2, 3, 7, 8} := by
  rw [ex_2_3_7_8]
  decide

theorem ex_4_7_8 : factSum {4, 7, 8} = 45384 := by decide

theorem ex_4_7_8_v : 3 ^ 1 ∣ factSum {4, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 7, 8} := by
  rw [ex_4_7_8]
  decide

theorem ex_1_4_7_8 : factSum {1, 4, 7, 8} = 45385 := by decide

theorem ex_1_4_7_8_v : 5 ^ 1 ∣ factSum {1, 4, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 7, 8} := by
  rw [ex_1_4_7_8]
  decide

theorem ex_2_4_7_8 : factSum {2, 4, 7, 8} = 45386 := by decide

theorem ex_2_4_7_8_v : 2 ^ 1 ∣ factSum {2, 4, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 7, 8} := by
  rw [ex_2_4_7_8]
  decide

theorem ex_3_4_7_8 : factSum {3, 4, 7, 8} = 45390 := by decide

theorem ex_3_4_7_8_v : 2 ^ 1 ∣ factSum {3, 4, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 7, 8} := by
  rw [ex_3_4_7_8]
  decide

theorem ex_1_3_4_7_8 : factSum {1, 3, 4, 7, 8} = 45391 := by decide

theorem ex_1_3_4_7_8_v : 19 ^ 1 ∣ factSum {1, 3, 4, 7, 8} ∧ ¬ 19 ^ 2 ∣ factSum {1, 3, 4, 7, 8} := by
  rw [ex_1_3_4_7_8]
  decide

theorem ex_2_3_4_7_8 : factSum {2, 3, 4, 7, 8} = 45392 := by decide

theorem ex_2_3_4_7_8_v : 2837 ^ 1 ∣ factSum {2, 3, 4, 7, 8} ∧ ¬ 2837 ^ 2 ∣ factSum {2, 3, 4, 7, 8} := by
  rw [ex_2_3_4_7_8]
  decide

theorem ex_1_2_3_4_7_8 : factSum {1, 2, 3, 4, 7, 8} = 45393 := by decide

theorem ex_1_2_3_4_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 7, 8} := by
  rw [ex_1_2_3_4_7_8]
  decide

theorem ex_5_7_8 : factSum {5, 7, 8} = 45480 := by decide

theorem ex_5_7_8_v : 3 ^ 1 ∣ factSum {5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 7, 8} := by
  rw [ex_5_7_8]
  decide

theorem ex_1_5_7_8 : factSum {1, 5, 7, 8} = 45481 := by decide

theorem ex_1_5_7_8_v : 45481 ^ 1 ∣ factSum {1, 5, 7, 8} ∧ ¬ 45481 ^ 2 ∣ factSum {1, 5, 7, 8} := by
  rw [ex_1_5_7_8]
  decide

theorem ex_2_5_7_8 : factSum {2, 5, 7, 8} = 45482 := by decide

theorem ex_2_5_7_8_v : 2 ^ 1 ∣ factSum {2, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 7, 8} := by
  rw [ex_2_5_7_8]
  decide

theorem ex_1_2_5_7_8 : factSum {1, 2, 5, 7, 8} = 45483 := by decide

theorem ex_1_2_5_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 7, 8} := by
  rw [ex_1_2_5_7_8]
  decide

theorem ex_3_5_7_8 : factSum {3, 5, 7, 8} = 45486 := by decide

theorem ex_3_5_7_8_v : 2 ^ 1 ∣ factSum {3, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 7, 8} := by
  rw [ex_3_5_7_8]
  decide

theorem ex_1_3_5_7_8 : factSum {1, 3, 5, 7, 8} = 45487 := by decide

theorem ex_1_3_5_7_8_v : 13 ^ 1 ∣ factSum {1, 3, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 5, 7, 8} := by
  rw [ex_1_3_5_7_8]
  decide

theorem ex_2_3_5_7_8 : factSum {2, 3, 5, 7, 8} = 45488 := by decide

theorem ex_2_3_5_7_8_v : 2843 ^ 1 ∣ factSum {2, 3, 5, 7, 8} ∧ ¬ 2843 ^ 2 ∣ factSum {2, 3, 5, 7, 8} := by
  rw [ex_2_3_5_7_8]
  decide

theorem ex_1_2_3_5_7_8 : factSum {1, 2, 3, 5, 7, 8} = 45489 := by decide

theorem ex_1_2_3_5_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 7, 8} := by
  rw [ex_1_2_3_5_7_8]
  decide

theorem ex_4_5_7_8 : factSum {4, 5, 7, 8} = 45504 := by decide

theorem ex_4_5_7_8_v : 79 ^ 1 ∣ factSum {4, 5, 7, 8} ∧ ¬ 79 ^ 2 ∣ factSum {4, 5, 7, 8} := by
  rw [ex_4_5_7_8]
  decide

theorem ex_1_4_5_7_8 : factSum {1, 4, 5, 7, 8} = 45505 := by decide

theorem ex_1_4_5_7_8_v : 5 ^ 1 ∣ factSum {1, 4, 5, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 5, 7, 8} := by
  rw [ex_1_4_5_7_8]
  decide

theorem ex_2_4_5_7_8 : factSum {2, 4, 5, 7, 8} = 45506 := by decide

theorem ex_2_4_5_7_8_v : 2 ^ 1 ∣ factSum {2, 4, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 7, 8} := by
  rw [ex_2_4_5_7_8]
  decide

theorem ex_1_2_4_5_7_8 : factSum {1, 2, 4, 5, 7, 8} = 45507 := by decide

theorem ex_1_2_4_5_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 7, 8} := by
  rw [ex_1_2_4_5_7_8]
  decide

theorem ex_3_4_5_7_8 : factSum {3, 4, 5, 7, 8} = 45510 := by decide

theorem ex_3_4_5_7_8_v : 2 ^ 1 ∣ factSum {3, 4, 5, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 7, 8} := by
  rw [ex_3_4_5_7_8]
  decide

theorem ex_1_3_4_5_7_8 : factSum {1, 3, 4, 5, 7, 8} = 45511 := by decide

theorem ex_1_3_4_5_7_8_v : 71 ^ 1 ∣ factSum {1, 3, 4, 5, 7, 8} ∧ ¬ 71 ^ 2 ∣ factSum {1, 3, 4, 5, 7, 8} := by
  rw [ex_1_3_4_5_7_8]
  decide

theorem ex_2_3_4_5_7_8 : factSum {2, 3, 4, 5, 7, 8} = 45512 := by decide

theorem ex_2_3_4_5_7_8_v : 5689 ^ 1 ∣ factSum {2, 3, 4, 5, 7, 8} ∧ ¬ 5689 ^ 2 ∣ factSum {2, 3, 4, 5, 7, 8} := by
  rw [ex_2_3_4_5_7_8]
  decide

theorem ex_1_2_3_4_5_7_8 : factSum {1, 2, 3, 4, 5, 7, 8} = 45513 := by decide

theorem ex_1_2_3_4_5_7_8_v : 13 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 7, 8} := by
  rw [ex_1_2_3_4_5_7_8]
  decide

theorem ex_6_7_8 : factSum {6, 7, 8} = 46080 := by decide

theorem ex_6_7_8_v : 5 ^ 1 ∣ factSum {6, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {6, 7, 8} := by
  rw [ex_6_7_8]
  decide

theorem ex_1_6_7_8 : factSum {1, 6, 7, 8} = 46081 := by decide

theorem ex_1_6_7_8_v : 7 ^ 1 ∣ factSum {1, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {1, 6, 7, 8} := by
  rw [ex_1_6_7_8]
  decide

theorem ex_2_6_7_8 : factSum {2, 6, 7, 8} = 46082 := by decide

theorem ex_2_6_7_8_v : 2 ^ 1 ∣ factSum {2, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 6, 7, 8} := by
  rw [ex_2_6_7_8]
  decide

theorem ex_1_2_6_7_8 : factSum {1, 2, 6, 7, 8} = 46083 := by decide

theorem ex_1_2_6_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 6, 7, 8} := by
  rw [ex_1_2_6_7_8]
  decide

theorem ex_3_6_7_8 : factSum {3, 6, 7, 8} = 46086 := by decide

theorem ex_3_6_7_8_v : 2 ^ 1 ∣ factSum {3, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 6, 7, 8} := by
  rw [ex_3_6_7_8]
  decide

theorem ex_1_3_6_7_8 : factSum {1, 3, 6, 7, 8} = 46087 := by decide

theorem ex_1_3_6_7_8_v : 17 ^ 1 ∣ factSum {1, 3, 6, 7, 8} ∧ ¬ 17 ^ 2 ∣ factSum {1, 3, 6, 7, 8} := by
  rw [ex_1_3_6_7_8]
  decide

theorem ex_2_3_6_7_8 : factSum {2, 3, 6, 7, 8} = 46088 := by decide

theorem ex_2_3_6_7_8_v : 7 ^ 1 ∣ factSum {2, 3, 6, 7, 8} ∧ ¬ 7 ^ 2 ∣ factSum {2, 3, 6, 7, 8} := by
  rw [ex_2_3_6_7_8]
  decide

theorem ex_1_2_3_6_7_8 : factSum {1, 2, 3, 6, 7, 8} = 46089 := by decide

theorem ex_1_2_3_6_7_8_v : 569 ^ 1 ∣ factSum {1, 2, 3, 6, 7, 8} ∧ ¬ 569 ^ 2 ∣ factSum {1, 2, 3, 6, 7, 8} := by
  rw [ex_1_2_3_6_7_8]
  decide

theorem ex_4_6_7_8 : factSum {4, 6, 7, 8} = 46104 := by decide

theorem ex_4_6_7_8_v : 3 ^ 1 ∣ factSum {4, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {4, 6, 7, 8} := by
  rw [ex_4_6_7_8]
  decide

theorem ex_1_4_6_7_8 : factSum {1, 4, 6, 7, 8} = 46105 := by decide

theorem ex_1_4_6_7_8_v : 5 ^ 1 ∣ factSum {1, 4, 6, 7, 8} ∧ ¬ 5 ^ 2 ∣ factSum {1, 4, 6, 7, 8} := by
  rw [ex_1_4_6_7_8]
  decide

theorem ex_2_4_6_7_8 : factSum {2, 4, 6, 7, 8} = 46106 := by decide

theorem ex_2_4_6_7_8_v : 2 ^ 1 ∣ factSum {2, 4, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 6, 7, 8} := by
  rw [ex_2_4_6_7_8]
  decide

theorem ex_1_2_4_6_7_8 : factSum {1, 2, 4, 6, 7, 8} = 46107 := by decide

theorem ex_1_2_4_6_7_8_v : 47 ^ 1 ∣ factSum {1, 2, 4, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 2, 4, 6, 7, 8} := by
  rw [ex_1_2_4_6_7_8]
  decide

theorem ex_3_4_6_7_8 : factSum {3, 4, 6, 7, 8} = 46110 := by decide

theorem ex_3_4_6_7_8_v : 2 ^ 1 ∣ factSum {3, 4, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 6, 7, 8} := by
  rw [ex_3_4_6_7_8]
  decide

theorem ex_1_3_4_6_7_8 : factSum {1, 3, 4, 6, 7, 8} = 46111 := by decide

theorem ex_1_3_4_6_7_8_v : 13 ^ 1 ∣ factSum {1, 3, 4, 6, 7, 8} ∧ ¬ 13 ^ 2 ∣ factSum {1, 3, 4, 6, 7, 8} := by
  rw [ex_1_3_4_6_7_8]
  decide

theorem ex_2_3_4_6_7_8 : factSum {2, 3, 4, 6, 7, 8} = 46112 := by decide

theorem ex_2_3_4_6_7_8_v : 11 ^ 1 ∣ factSum {2, 3, 4, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {2, 3, 4, 6, 7, 8} := by
  rw [ex_2_3_4_6_7_8]
  decide

theorem ex_1_2_3_4_6_7_8 : factSum {1, 2, 3, 4, 6, 7, 8} = 46113 := by decide

theorem ex_1_2_3_4_6_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 4, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 4, 6, 7, 8} := by
  rw [ex_1_2_3_4_6_7_8]
  decide

theorem ex_5_6_7_8 : factSum {5, 6, 7, 8} = 46200 := by decide

theorem ex_5_6_7_8_v : 3 ^ 1 ∣ factSum {5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {5, 6, 7, 8} := by
  rw [ex_5_6_7_8]
  decide

theorem ex_1_5_6_7_8 : factSum {1, 5, 6, 7, 8} = 46201 := by decide

theorem ex_1_5_6_7_8_v : 47 ^ 1 ∣ factSum {1, 5, 6, 7, 8} ∧ ¬ 47 ^ 2 ∣ factSum {1, 5, 6, 7, 8} := by
  rw [ex_1_5_6_7_8]
  decide

theorem ex_2_5_6_7_8 : factSum {2, 5, 6, 7, 8} = 46202 := by decide

theorem ex_2_5_6_7_8_v : 2 ^ 1 ∣ factSum {2, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 5, 6, 7, 8} := by
  rw [ex_2_5_6_7_8]
  decide

theorem ex_1_2_5_6_7_8 : factSum {1, 2, 5, 6, 7, 8} = 46203 := by decide

theorem ex_1_2_5_6_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 5, 6, 7, 8} := by
  rw [ex_1_2_5_6_7_8]
  decide

theorem ex_3_5_6_7_8 : factSum {3, 5, 6, 7, 8} = 46206 := by decide

theorem ex_3_5_6_7_8_v : 2 ^ 1 ∣ factSum {3, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 5, 6, 7, 8} := by
  rw [ex_3_5_6_7_8]
  decide

theorem ex_1_3_5_6_7_8 : factSum {1, 3, 5, 6, 7, 8} = 46207 := by decide

theorem ex_1_3_5_6_7_8_v : 23 ^ 1 ∣ factSum {1, 3, 5, 6, 7, 8} ∧ ¬ 23 ^ 2 ∣ factSum {1, 3, 5, 6, 7, 8} := by
  rw [ex_1_3_5_6_7_8]
  decide

theorem ex_1_2_3_5_6_7_8 : factSum {1, 2, 3, 5, 6, 7, 8} = 46209 := by decide

theorem ex_1_2_3_5_6_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 3, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 3, 5, 6, 7, 8} := by
  rw [ex_1_2_3_5_6_7_8]
  decide

theorem ex_4_5_6_7_8 : factSum {4, 5, 6, 7, 8} = 46224 := by decide

theorem ex_4_5_6_7_8_v : 107 ^ 1 ∣ factSum {4, 5, 6, 7, 8} ∧ ¬ 107 ^ 2 ∣ factSum {4, 5, 6, 7, 8} := by
  rw [ex_4_5_6_7_8]
  decide

theorem ex_2_4_5_6_7_8 : factSum {2, 4, 5, 6, 7, 8} = 46226 := by decide

theorem ex_2_4_5_6_7_8_v : 2 ^ 1 ∣ factSum {2, 4, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {2, 4, 5, 6, 7, 8} := by
  rw [ex_2_4_5_6_7_8]
  decide

theorem ex_1_2_4_5_6_7_8 : factSum {1, 2, 4, 5, 6, 7, 8} = 46227 := by decide

theorem ex_1_2_4_5_6_7_8_v : 3 ^ 1 ∣ factSum {1, 2, 4, 5, 6, 7, 8} ∧ ¬ 3 ^ 2 ∣ factSum {1, 2, 4, 5, 6, 7, 8} := by
  rw [ex_1_2_4_5_6_7_8]
  decide

theorem ex_3_4_5_6_7_8 : factSum {3, 4, 5, 6, 7, 8} = 46230 := by decide

theorem ex_3_4_5_6_7_8_v : 2 ^ 1 ∣ factSum {3, 4, 5, 6, 7, 8} ∧ ¬ 2 ^ 2 ∣ factSum {3, 4, 5, 6, 7, 8} := by
  rw [ex_3_4_5_6_7_8]
  decide

theorem ex_1_3_4_5_6_7_8 : factSum {1, 3, 4, 5, 6, 7, 8} = 46231 := by decide

theorem ex_1_3_4_5_6_7_8_v : 83 ^ 1 ∣ factSum {1, 3, 4, 5, 6, 7, 8} ∧ ¬ 83 ^ 2 ∣ factSum {1, 3, 4, 5, 6, 7, 8} := by
  rw [ex_1_3_4_5_6_7_8]
  decide

theorem ex_2_3_4_5_6_7_8 : factSum {2, 3, 4, 5, 6, 7, 8} = 46232 := by decide

theorem ex_2_3_4_5_6_7_8_v : 5779 ^ 1 ∣ factSum {2, 3, 4, 5, 6, 7, 8} ∧ ¬ 5779 ^ 2 ∣ factSum {2, 3, 4, 5, 6, 7, 8} := by
  rw [ex_2_3_4_5_6_7_8]
  decide

theorem ex_1_2_3_4_5_6_7_8 : factSum {1, 2, 3, 4, 5, 6, 7, 8} = 46233 := by decide

theorem ex_1_2_3_4_5_6_7_8_v : 11 ^ 1 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} ∧ ¬ 11 ^ 2 ∣ factSum {1, 2, 3, 4, 5, 6, 7, 8} := by
  rw [ex_1_2_3_4_5_6_7_8]
  decide

end Erdos1108