import Mathlib
import Erdos1108Certs.Core

/-!
# Erdős #1108 — the complete square classification at `15!`

`Erdos1108Certs.SquareClassification15`

Over every nonempty subset `S ⊆ {1, …, 15}`, exactly **15** have a square factorial sum:

```
{1}                                  1 = 1^2
{1,2,3}                              9 = 3^2
{1,4}                                25 = 5^2
{1,5}                                121 = 11^2
{4,5}                                144 = 12^2
{1,2,3,6}                            729 = 27^2
{1,5,6}                              841 = 29^2
{1,7}                                5041 = 71^2
{4,5,7}                              5184 = 72^2
{1,2,3,7,8}                          45369 = 213^2
{1,4,5,6,7,8}                        46225 = 215^2
{1,2,3,6,9}                          363609 = 603^2
{1,4,8,9}                            403225 = 635^2
{1,2,3,6,7,8,10}                     3674889 = 1917^2
{1,2,3,7,8,9,10,11,12,13,14,15}      1401602635449 = 1183893^2
```

The last entry is the largest known solution, `1183893 ^ 2`.

## How the 32767 cases collapse

A prefix-pruning tree (`scripts/search_square_tree.py`) applies two sound tests at every depth
`d`, with the prefix `P ⊆ {1, …, d-1}`:

* **residue test** (`SquarePruning.not_sq_of_mod_ne`): if `M ∣ (d-1)!` and the residue of
  `factSum P` modulo `M` is not a square residue, no extension is a square;
* **frozen-valuation test**: if `v_p(factSum P) < v_p(d!)` and the former is odd, every suffix
  term adds a multiple of `p ^ (v_p(factSum P) + 1)`, so the valuation stays odd forever.

These cut the search to 775 candidates. Each is then decided exactly below: 15 witnesses and
760 `decide`-checked non-squares. Every statement is on closed numerals, so kernel-level
decision on closed terms discharges it, with no compiler-evaluated shortcut.
-/

open Nat

namespace Erdos1108

open scoped BigOperators

/-! ## Square witnesses -/

/-- `factSum {4, 5} = 12 ^ 2`. -/
theorem sq_4_5 : factSum {4, 5} = 12 ^ 2 := by decide

/-- `factSum {4, 5, 7} = 72 ^ 2`. -/
theorem sq_4_5_7 : factSum {4, 5, 7} = 72 ^ 2 := by decide

/-- `factSum {1} = 1 ^ 2`. -/
theorem sq_1 : factSum {1} = 1 ^ 2 := by decide

/-- `factSum {1, 7} = 71 ^ 2`. -/
theorem sq_1_7 : factSum {1, 7} = 71 ^ 2 := by decide

/-- `factSum {1, 5} = 11 ^ 2`. -/
theorem sq_1_5 : factSum {1, 5} = 11 ^ 2 := by decide

/-- `factSum {1, 5, 6} = 29 ^ 2`. -/
theorem sq_1_5_6 : factSum {1, 5, 6} = 29 ^ 2 := by decide

/-- `factSum {1, 4} = 5 ^ 2`. -/
theorem sq_1_4 : factSum {1, 4} = 5 ^ 2 := by decide

/-- `factSum {1, 4, 8, 9} = 635 ^ 2`. -/
theorem sq_1_4_8_9 : factSum {1, 4, 8, 9} = 635 ^ 2 := by decide

/-- `factSum {1, 4, 5, 6, 7, 8} = 215 ^ 2`. -/
theorem sq_1_4_5_6_7_8 : factSum {1, 4, 5, 6, 7, 8} = 215 ^ 2 := by decide

/-- `factSum {1, 2, 3} = 3 ^ 2`. -/
theorem sq_1_2_3 : factSum {1, 2, 3} = 3 ^ 2 := by decide

/-- `factSum {1, 2, 3, 7, 8} = 213 ^ 2`. -/
theorem sq_1_2_3_7_8 : factSum {1, 2, 3, 7, 8} = 213 ^ 2 := by decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15} = 1183893 ^ 2`. -/
theorem sq_1_2_3_7_8_9_10_11_12_13_14_15 : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15} = 1183893 ^ 2 := by decide

/-- `factSum {1, 2, 3, 6} = 27 ^ 2`. -/
theorem sq_1_2_3_6 : factSum {1, 2, 3, 6} = 27 ^ 2 := by decide

/-- `factSum {1, 2, 3, 6, 9} = 603 ^ 2`. -/
theorem sq_1_2_3_6_9 : factSum {1, 2, 3, 6, 9} = 603 ^ 2 := by decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10} = 1917 ^ 2`. -/
theorem sq_1_2_3_6_7_8_10 : factSum {1, 2, 3, 6, 7, 8, 10} = 1917 ^ 2 := by decide

/-! ## Non-square certificates -/

/-- `factSum {15} = 1307674368000`, which is not a square. -/
theorem nsq_15_val : factSum {15} = 1307674368000 := by decide
theorem nsq_15 : ¬ ∃ x, x ^ 2 = factSum {15} := by
  rw [nsq_15_val]
  decide

/-- `factSum {4, 5, 15} = 1307674368144`, which is not a square. -/
theorem nsq_4_5_15_val : factSum {4, 5, 15} = 1307674368144 := by decide
theorem nsq_4_5_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 15} := by
  rw [nsq_4_5_15_val]
  decide

/-- `factSum {4, 5, 14} = 87178291344`, which is not a square. -/
theorem nsq_4_5_14_val : factSum {4, 5, 14} = 87178291344 := by decide
theorem nsq_4_5_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 14} := by
  rw [nsq_4_5_14_val]
  decide

/-- `factSum {4, 5, 14, 15} = 1394852659344`, which is not a square. -/
theorem nsq_4_5_14_15_val : factSum {4, 5, 14, 15} = 1394852659344 := by decide
theorem nsq_4_5_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 14, 15} := by
  rw [nsq_4_5_14_15_val]
  decide

/-- `factSum {4, 5, 13} = 6227020944`, which is not a square. -/
theorem nsq_4_5_13_val : factSum {4, 5, 13} = 6227020944 := by decide
theorem nsq_4_5_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 13} := by
  rw [nsq_4_5_13_val]
  decide

/-- `factSum {4, 5, 13, 15} = 1313901388944`, which is not a square. -/
theorem nsq_4_5_13_15_val : factSum {4, 5, 13, 15} = 1313901388944 := by decide
theorem nsq_4_5_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 13, 15} := by
  rw [nsq_4_5_13_15_val]
  decide

/-- `factSum {4, 5, 13, 14} = 93405312144`, which is not a square. -/
theorem nsq_4_5_13_14_val : factSum {4, 5, 13, 14} = 93405312144 := by decide
theorem nsq_4_5_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 13, 14} := by
  rw [nsq_4_5_13_14_val]
  decide

/-- `factSum {4, 5, 13, 14, 15} = 1401079680144`, which is not a square. -/
theorem nsq_4_5_13_14_15_val : factSum {4, 5, 13, 14, 15} = 1401079680144 := by decide
theorem nsq_4_5_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 13, 14, 15} := by
  rw [nsq_4_5_13_14_15_val]
  decide

/-- `factSum {4, 5, 12} = 479001744`, which is not a square. -/
theorem nsq_4_5_12_val : factSum {4, 5, 12} = 479001744 := by decide
theorem nsq_4_5_12 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12} := by
  rw [nsq_4_5_12_val]
  decide

/-- `factSum {4, 5, 12, 15} = 1308153369744`, which is not a square. -/
theorem nsq_4_5_12_15_val : factSum {4, 5, 12, 15} = 1308153369744 := by decide
theorem nsq_4_5_12_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 15} := by
  rw [nsq_4_5_12_15_val]
  decide

/-- `factSum {4, 5, 12, 14} = 87657292944`, which is not a square. -/
theorem nsq_4_5_12_14_val : factSum {4, 5, 12, 14} = 87657292944 := by decide
theorem nsq_4_5_12_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 14} := by
  rw [nsq_4_5_12_14_val]
  decide

/-- `factSum {4, 5, 12, 14, 15} = 1395331660944`, which is not a square. -/
theorem nsq_4_5_12_14_15_val : factSum {4, 5, 12, 14, 15} = 1395331660944 := by decide
theorem nsq_4_5_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 14, 15} := by
  rw [nsq_4_5_12_14_15_val]
  decide

/-- `factSum {4, 5, 12, 13} = 6706022544`, which is not a square. -/
theorem nsq_4_5_12_13_val : factSum {4, 5, 12, 13} = 6706022544 := by decide
theorem nsq_4_5_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 13} := by
  rw [nsq_4_5_12_13_val]
  decide

/-- `factSum {4, 5, 12, 13, 15} = 1314380390544`, which is not a square. -/
theorem nsq_4_5_12_13_15_val : factSum {4, 5, 12, 13, 15} = 1314380390544 := by decide
theorem nsq_4_5_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 13, 15} := by
  rw [nsq_4_5_12_13_15_val]
  decide

/-- `factSum {4, 5, 12, 13, 14} = 93884313744`, which is not a square. -/
theorem nsq_4_5_12_13_14_val : factSum {4, 5, 12, 13, 14} = 93884313744 := by decide
theorem nsq_4_5_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 13, 14} := by
  rw [nsq_4_5_12_13_14_val]
  decide

/-- `factSum {4, 5, 12, 13, 14, 15} = 1401558681744`, which is not a square. -/
theorem nsq_4_5_12_13_14_15_val : factSum {4, 5, 12, 13, 14, 15} = 1401558681744 := by decide
theorem nsq_4_5_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 12, 13, 14, 15} := by
  rw [nsq_4_5_12_13_14_15_val]
  decide

/-- `factSum {4, 5, 11, 12} = 518918544`, which is not a square. -/
theorem nsq_4_5_11_12_val : factSum {4, 5, 11, 12} = 518918544 := by decide
theorem nsq_4_5_11_12 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12} := by
  rw [nsq_4_5_11_12_val]
  decide

/-- `factSum {4, 5, 11, 12, 15} = 1308193286544`, which is not a square. -/
theorem nsq_4_5_11_12_15_val : factSum {4, 5, 11, 12, 15} = 1308193286544 := by decide
theorem nsq_4_5_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 15} := by
  rw [nsq_4_5_11_12_15_val]
  decide

/-- `factSum {4, 5, 11, 12, 14} = 87697209744`, which is not a square. -/
theorem nsq_4_5_11_12_14_val : factSum {4, 5, 11, 12, 14} = 87697209744 := by decide
theorem nsq_4_5_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 14} := by
  rw [nsq_4_5_11_12_14_val]
  decide

/-- `factSum {4, 5, 11, 12, 14, 15} = 1395371577744`, which is not a square. -/
theorem nsq_4_5_11_12_14_15_val : factSum {4, 5, 11, 12, 14, 15} = 1395371577744 := by decide
theorem nsq_4_5_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 14, 15} := by
  rw [nsq_4_5_11_12_14_15_val]
  decide

/-- `factSum {4, 5, 11, 12, 13} = 6745939344`, which is not a square. -/
theorem nsq_4_5_11_12_13_val : factSum {4, 5, 11, 12, 13} = 6745939344 := by decide
theorem nsq_4_5_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 13} := by
  rw [nsq_4_5_11_12_13_val]
  decide

/-- `factSum {4, 5, 11, 12, 13, 15} = 1314420307344`, which is not a square. -/
theorem nsq_4_5_11_12_13_15_val : factSum {4, 5, 11, 12, 13, 15} = 1314420307344 := by decide
theorem nsq_4_5_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 13, 15} := by
  rw [nsq_4_5_11_12_13_15_val]
  decide

/-- `factSum {4, 5, 11, 12, 13, 14} = 93924230544`, which is not a square. -/
theorem nsq_4_5_11_12_13_14_val : factSum {4, 5, 11, 12, 13, 14} = 93924230544 := by decide
theorem nsq_4_5_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 13, 14} := by
  rw [nsq_4_5_11_12_13_14_val]
  decide

/-- `factSum {4, 5, 11, 12, 13, 14, 15} = 1401598598544`, which is not a square. -/
theorem nsq_4_5_11_12_13_14_15_val : factSum {4, 5, 11, 12, 13, 14, 15} = 1401598598544 := by decide
theorem nsq_4_5_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 11, 12, 13, 14, 15} := by
  rw [nsq_4_5_11_12_13_14_15_val]
  decide

/-- `factSum {4, 5, 9, 10, 12} = 482993424`, which is not a square. -/
theorem nsq_4_5_9_10_12_val : factSum {4, 5, 9, 10, 12} = 482993424 := by decide
theorem nsq_4_5_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12} := by
  rw [nsq_4_5_9_10_12_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 15} = 1308157361424`, which is not a square. -/
theorem nsq_4_5_9_10_12_15_val : factSum {4, 5, 9, 10, 12, 15} = 1308157361424 := by decide
theorem nsq_4_5_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 15} := by
  rw [nsq_4_5_9_10_12_15_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 14} = 87661284624`, which is not a square. -/
theorem nsq_4_5_9_10_12_14_val : factSum {4, 5, 9, 10, 12, 14} = 87661284624 := by decide
theorem nsq_4_5_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 14} := by
  rw [nsq_4_5_9_10_12_14_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 14, 15} = 1395335652624`, which is not a square. -/
theorem nsq_4_5_9_10_12_14_15_val : factSum {4, 5, 9, 10, 12, 14, 15} = 1395335652624 := by decide
theorem nsq_4_5_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 14, 15} := by
  rw [nsq_4_5_9_10_12_14_15_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 13} = 6710014224`, which is not a square. -/
theorem nsq_4_5_9_10_12_13_val : factSum {4, 5, 9, 10, 12, 13} = 6710014224 := by decide
theorem nsq_4_5_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 13} := by
  rw [nsq_4_5_9_10_12_13_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 13, 15} = 1314384382224`, which is not a square. -/
theorem nsq_4_5_9_10_12_13_15_val : factSum {4, 5, 9, 10, 12, 13, 15} = 1314384382224 := by decide
theorem nsq_4_5_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 13, 15} := by
  rw [nsq_4_5_9_10_12_13_15_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 13, 14} = 93888305424`, which is not a square. -/
theorem nsq_4_5_9_10_12_13_14_val : factSum {4, 5, 9, 10, 12, 13, 14} = 93888305424 := by decide
theorem nsq_4_5_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 13, 14} := by
  rw [nsq_4_5_9_10_12_13_14_val]
  decide

/-- `factSum {4, 5, 9, 10, 12, 13, 14, 15} = 1401562673424`, which is not a square. -/
theorem nsq_4_5_9_10_12_13_14_15_val : factSum {4, 5, 9, 10, 12, 13, 14, 15} = 1401562673424 := by decide
theorem nsq_4_5_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_4_5_9_10_12_13_14_15_val]
  decide

/-- `factSum {4, 5, 7, 15} = 1307674373184`, which is not a square. -/
theorem nsq_4_5_7_15_val : factSum {4, 5, 7, 15} = 1307674373184 := by decide
theorem nsq_4_5_7_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 15} := by
  rw [nsq_4_5_7_15_val]
  decide

/-- `factSum {4, 5, 7, 14} = 87178296384`, which is not a square. -/
theorem nsq_4_5_7_14_val : factSum {4, 5, 7, 14} = 87178296384 := by decide
theorem nsq_4_5_7_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 14} := by
  rw [nsq_4_5_7_14_val]
  decide

/-- `factSum {4, 5, 7, 14, 15} = 1394852664384`, which is not a square. -/
theorem nsq_4_5_7_14_15_val : factSum {4, 5, 7, 14, 15} = 1394852664384 := by decide
theorem nsq_4_5_7_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 14, 15} := by
  rw [nsq_4_5_7_14_15_val]
  decide

/-- `factSum {4, 5, 7, 13} = 6227025984`, which is not a square. -/
theorem nsq_4_5_7_13_val : factSum {4, 5, 7, 13} = 6227025984 := by decide
theorem nsq_4_5_7_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 13} := by
  rw [nsq_4_5_7_13_val]
  decide

/-- `factSum {4, 5, 7, 13, 15} = 1313901393984`, which is not a square. -/
theorem nsq_4_5_7_13_15_val : factSum {4, 5, 7, 13, 15} = 1313901393984 := by decide
theorem nsq_4_5_7_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 13, 15} := by
  rw [nsq_4_5_7_13_15_val]
  decide

/-- `factSum {4, 5, 7, 13, 14} = 93405317184`, which is not a square. -/
theorem nsq_4_5_7_13_14_val : factSum {4, 5, 7, 13, 14} = 93405317184 := by decide
theorem nsq_4_5_7_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 13, 14} := by
  rw [nsq_4_5_7_13_14_val]
  decide

/-- `factSum {4, 5, 7, 13, 14, 15} = 1401079685184`, which is not a square. -/
theorem nsq_4_5_7_13_14_15_val : factSum {4, 5, 7, 13, 14, 15} = 1401079685184 := by decide
theorem nsq_4_5_7_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 13, 14, 15} := by
  rw [nsq_4_5_7_13_14_15_val]
  decide

/-- `factSum {4, 5, 7, 12} = 479006784`, which is not a square. -/
theorem nsq_4_5_7_12_val : factSum {4, 5, 7, 12} = 479006784 := by decide
theorem nsq_4_5_7_12 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12} := by
  rw [nsq_4_5_7_12_val]
  decide

/-- `factSum {4, 5, 7, 12, 15} = 1308153374784`, which is not a square. -/
theorem nsq_4_5_7_12_15_val : factSum {4, 5, 7, 12, 15} = 1308153374784 := by decide
theorem nsq_4_5_7_12_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 15} := by
  rw [nsq_4_5_7_12_15_val]
  decide

/-- `factSum {4, 5, 7, 12, 14} = 87657297984`, which is not a square. -/
theorem nsq_4_5_7_12_14_val : factSum {4, 5, 7, 12, 14} = 87657297984 := by decide
theorem nsq_4_5_7_12_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 14} := by
  rw [nsq_4_5_7_12_14_val]
  decide

/-- `factSum {4, 5, 7, 12, 14, 15} = 1395331665984`, which is not a square. -/
theorem nsq_4_5_7_12_14_15_val : factSum {4, 5, 7, 12, 14, 15} = 1395331665984 := by decide
theorem nsq_4_5_7_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 14, 15} := by
  rw [nsq_4_5_7_12_14_15_val]
  decide

/-- `factSum {4, 5, 7, 12, 13} = 6706027584`, which is not a square. -/
theorem nsq_4_5_7_12_13_val : factSum {4, 5, 7, 12, 13} = 6706027584 := by decide
theorem nsq_4_5_7_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 13} := by
  rw [nsq_4_5_7_12_13_val]
  decide

/-- `factSum {4, 5, 7, 12, 13, 15} = 1314380395584`, which is not a square. -/
theorem nsq_4_5_7_12_13_15_val : factSum {4, 5, 7, 12, 13, 15} = 1314380395584 := by decide
theorem nsq_4_5_7_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 13, 15} := by
  rw [nsq_4_5_7_12_13_15_val]
  decide

/-- `factSum {4, 5, 7, 12, 13, 14} = 93884318784`, which is not a square. -/
theorem nsq_4_5_7_12_13_14_val : factSum {4, 5, 7, 12, 13, 14} = 93884318784 := by decide
theorem nsq_4_5_7_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 13, 14} := by
  rw [nsq_4_5_7_12_13_14_val]
  decide

/-- `factSum {4, 5, 7, 12, 13, 14, 15} = 1401558686784`, which is not a square. -/
theorem nsq_4_5_7_12_13_14_15_val : factSum {4, 5, 7, 12, 13, 14, 15} = 1401558686784 := by decide
theorem nsq_4_5_7_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 12, 13, 14, 15} := by
  rw [nsq_4_5_7_12_13_14_15_val]
  decide

/-- `factSum {4, 5, 7, 11, 12, 13} = 6745944384`, which is not a square. -/
theorem nsq_4_5_7_11_12_13_val : factSum {4, 5, 7, 11, 12, 13} = 6745944384 := by decide
theorem nsq_4_5_7_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 11, 12, 13} := by
  rw [nsq_4_5_7_11_12_13_val]
  decide

/-- `factSum {4, 5, 7, 11, 12, 13, 15} = 1314420312384`, which is not a square. -/
theorem nsq_4_5_7_11_12_13_15_val : factSum {4, 5, 7, 11, 12, 13, 15} = 1314420312384 := by decide
theorem nsq_4_5_7_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 11, 12, 13, 15} := by
  rw [nsq_4_5_7_11_12_13_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 11} = 40284864`, which is not a square. -/
theorem nsq_4_5_7_9_11_val : factSum {4, 5, 7, 9, 11} = 40284864 := by decide
theorem nsq_4_5_7_9_11 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11} := by
  rw [nsq_4_5_7_9_11_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 15} = 1307714652864`, which is not a square. -/
theorem nsq_4_5_7_9_11_15_val : factSum {4, 5, 7, 9, 11, 15} = 1307714652864 := by decide
theorem nsq_4_5_7_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 15} := by
  rw [nsq_4_5_7_9_11_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 14} = 87218576064`, which is not a square. -/
theorem nsq_4_5_7_9_11_14_val : factSum {4, 5, 7, 9, 11, 14} = 87218576064 := by decide
theorem nsq_4_5_7_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 14} := by
  rw [nsq_4_5_7_9_11_14_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 14, 15} = 1394892944064`, which is not a square. -/
theorem nsq_4_5_7_9_11_14_15_val : factSum {4, 5, 7, 9, 11, 14, 15} = 1394892944064 := by decide
theorem nsq_4_5_7_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 14, 15} := by
  rw [nsq_4_5_7_9_11_14_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 13} = 6267305664`, which is not a square. -/
theorem nsq_4_5_7_9_11_13_val : factSum {4, 5, 7, 9, 11, 13} = 6267305664 := by decide
theorem nsq_4_5_7_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 13} := by
  rw [nsq_4_5_7_9_11_13_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 13, 15} = 1313941673664`, which is not a square. -/
theorem nsq_4_5_7_9_11_13_15_val : factSum {4, 5, 7, 9, 11, 13, 15} = 1313941673664 := by decide
theorem nsq_4_5_7_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 13, 15} := by
  rw [nsq_4_5_7_9_11_13_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 13, 14} = 93445596864`, which is not a square. -/
theorem nsq_4_5_7_9_11_13_14_val : factSum {4, 5, 7, 9, 11, 13, 14} = 93445596864 := by decide
theorem nsq_4_5_7_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 13, 14} := by
  rw [nsq_4_5_7_9_11_13_14_val]
  decide

/-- `factSum {4, 5, 7, 9, 11, 13, 14, 15} = 1401119964864`, which is not a square. -/
theorem nsq_4_5_7_9_11_13_14_15_val : factSum {4, 5, 7, 9, 11, 13, 14, 15} = 1401119964864 := by decide
theorem nsq_4_5_7_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 11, 13, 14, 15} := by
  rw [nsq_4_5_7_9_11_13_14_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 14} = 87182288064`, which is not a square. -/
theorem nsq_4_5_7_9_10_14_val : factSum {4, 5, 7, 9, 10, 14} = 87182288064 := by decide
theorem nsq_4_5_7_9_10_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 14} := by
  rw [nsq_4_5_7_9_10_14_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 14, 15} = 1394856656064`, which is not a square. -/
theorem nsq_4_5_7_9_10_14_15_val : factSum {4, 5, 7, 9, 10, 14, 15} = 1394856656064 := by decide
theorem nsq_4_5_7_9_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 14, 15} := by
  rw [nsq_4_5_7_9_10_14_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 12, 13} = 6710019264`, which is not a square. -/
theorem nsq_4_5_7_9_10_12_13_val : factSum {4, 5, 7, 9, 10, 12, 13} = 6710019264 := by decide
theorem nsq_4_5_7_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 12, 13} := by
  rw [nsq_4_5_7_9_10_12_13_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 12, 13, 15} = 1314384387264`, which is not a square. -/
theorem nsq_4_5_7_9_10_12_13_15_val : factSum {4, 5, 7, 9, 10, 12, 13, 15} = 1314384387264 := by decide
theorem nsq_4_5_7_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 12, 13, 15} := by
  rw [nsq_4_5_7_9_10_12_13_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12} = 522915264`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_val : factSum {4, 5, 7, 9, 10, 11, 12} = 522915264 := by decide
theorem nsq_4_5_7_9_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12} := by
  rw [nsq_4_5_7_9_10_11_12_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 15} = 1308197283264`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_15_val : factSum {4, 5, 7, 9, 10, 11, 12, 15} = 1308197283264 := by decide
theorem nsq_4_5_7_9_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 15} := by
  rw [nsq_4_5_7_9_10_11_12_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 14} = 87701206464`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_14_val : factSum {4, 5, 7, 9, 10, 11, 12, 14} = 87701206464 := by decide
theorem nsq_4_5_7_9_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 14} := by
  rw [nsq_4_5_7_9_10_11_12_14_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 14, 15} = 1395375574464`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_14_15_val : factSum {4, 5, 7, 9, 10, 11, 12, 14, 15} = 1395375574464 := by decide
theorem nsq_4_5_7_9_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 14, 15} := by
  rw [nsq_4_5_7_9_10_11_12_14_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 13} = 6749936064`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_13_val : factSum {4, 5, 7, 9, 10, 11, 12, 13} = 6749936064 := by decide
theorem nsq_4_5_7_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 13} := by
  rw [nsq_4_5_7_9_10_11_12_13_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 13, 15} = 1314424304064`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_13_15_val : factSum {4, 5, 7, 9, 10, 11, 12, 13, 15} = 1314424304064 := by decide
theorem nsq_4_5_7_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_4_5_7_9_10_11_12_13_15_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 13, 14} = 93928227264`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_13_14_val : factSum {4, 5, 7, 9, 10, 11, 12, 13, 14} = 93928227264 := by decide
theorem nsq_4_5_7_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_4_5_7_9_10_11_12_13_14_val]
  decide

/-- `factSum {4, 5, 7, 9, 10, 11, 12, 13, 14, 15} = 1401602595264`, which is not a square. -/
theorem nsq_4_5_7_9_10_11_12_13_14_15_val : factSum {4, 5, 7, 9, 10, 11, 12, 13, 14, 15} = 1401602595264 := by decide
theorem nsq_4_5_7_9_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 9, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_4_5_7_9_10_11_12_13_14_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12} = 479409984`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_val : factSum {4, 5, 7, 8, 9, 12} = 479409984 := by decide
theorem nsq_4_5_7_8_9_12 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12} := by
  rw [nsq_4_5_7_8_9_12_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 15} = 1308153777984`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_15_val : factSum {4, 5, 7, 8, 9, 12, 15} = 1308153777984 := by decide
theorem nsq_4_5_7_8_9_12_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 15} := by
  rw [nsq_4_5_7_8_9_12_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 14} = 87657701184`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_14_val : factSum {4, 5, 7, 8, 9, 12, 14} = 87657701184 := by decide
theorem nsq_4_5_7_8_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 14} := by
  rw [nsq_4_5_7_8_9_12_14_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 14, 15} = 1395332069184`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_14_15_val : factSum {4, 5, 7, 8, 9, 12, 14, 15} = 1395332069184 := by decide
theorem nsq_4_5_7_8_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 14, 15} := by
  rw [nsq_4_5_7_8_9_12_14_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 13} = 6706430784`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_13_val : factSum {4, 5, 7, 8, 9, 12, 13} = 6706430784 := by decide
theorem nsq_4_5_7_8_9_12_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 13} := by
  rw [nsq_4_5_7_8_9_12_13_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 13, 15} = 1314380798784`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_13_15_val : factSum {4, 5, 7, 8, 9, 12, 13, 15} = 1314380798784 := by decide
theorem nsq_4_5_7_8_9_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 13, 15} := by
  rw [nsq_4_5_7_8_9_12_13_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 13, 14} = 93884721984`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_13_14_val : factSum {4, 5, 7, 8, 9, 12, 13, 14} = 93884721984 := by decide
theorem nsq_4_5_7_8_9_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 13, 14} := by
  rw [nsq_4_5_7_8_9_12_13_14_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 12, 13, 14, 15} = 1401559089984`, which is not a square. -/
theorem nsq_4_5_7_8_9_12_13_14_15_val : factSum {4, 5, 7, 8, 9, 12, 13, 14, 15} = 1401559089984 := by decide
theorem nsq_4_5_7_8_9_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 12, 13, 14, 15} := by
  rw [nsq_4_5_7_8_9_12_13_14_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11} = 40325184`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_val : factSum {4, 5, 7, 8, 9, 11} = 40325184 := by decide
theorem nsq_4_5_7_8_9_11 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11} := by
  rw [nsq_4_5_7_8_9_11_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 15} = 1307714693184`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_15_val : factSum {4, 5, 7, 8, 9, 11, 15} = 1307714693184 := by decide
theorem nsq_4_5_7_8_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 15} := by
  rw [nsq_4_5_7_8_9_11_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 14} = 87218616384`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_14_val : factSum {4, 5, 7, 8, 9, 11, 14} = 87218616384 := by decide
theorem nsq_4_5_7_8_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 14} := by
  rw [nsq_4_5_7_8_9_11_14_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 14, 15} = 1394892984384`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_14_15_val : factSum {4, 5, 7, 8, 9, 11, 14, 15} = 1394892984384 := by decide
theorem nsq_4_5_7_8_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 14, 15} := by
  rw [nsq_4_5_7_8_9_11_14_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 13} = 6267345984`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_13_val : factSum {4, 5, 7, 8, 9, 11, 13} = 6267345984 := by decide
theorem nsq_4_5_7_8_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 13} := by
  rw [nsq_4_5_7_8_9_11_13_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 13, 15} = 1313941713984`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_13_15_val : factSum {4, 5, 7, 8, 9, 11, 13, 15} = 1313941713984 := by decide
theorem nsq_4_5_7_8_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 13, 15} := by
  rw [nsq_4_5_7_8_9_11_13_15_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 13, 14} = 93445637184`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_13_14_val : factSum {4, 5, 7, 8, 9, 11, 13, 14} = 93445637184 := by decide
theorem nsq_4_5_7_8_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 13, 14} := by
  rw [nsq_4_5_7_8_9_11_13_14_val]
  decide

/-- `factSum {4, 5, 7, 8, 9, 11, 13, 14, 15} = 1401120005184`, which is not a square. -/
theorem nsq_4_5_7_8_9_11_13_14_15_val : factSum {4, 5, 7, 8, 9, 11, 13, 14, 15} = 1401120005184 := by decide
theorem nsq_4_5_7_8_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {4, 5, 7, 8, 9, 11, 13, 14, 15} := by
  rw [nsq_4_5_7_8_9_11_13_14_15_val]
  decide

/-- `factSum {1, 15} = 1307674368001`, which is not a square. -/
theorem nsq_1_15_val : factSum {1, 15} = 1307674368001 := by decide
theorem nsq_1_15 : ¬ ∃ x, x ^ 2 = factSum {1, 15} := by
  rw [nsq_1_15_val]
  decide

/-- `factSum {1, 14} = 87178291201`, which is not a square. -/
theorem nsq_1_14_val : factSum {1, 14} = 87178291201 := by decide
theorem nsq_1_14 : ¬ ∃ x, x ^ 2 = factSum {1, 14} := by
  rw [nsq_1_14_val]
  decide

/-- `factSum {1, 14, 15} = 1394852659201`, which is not a square. -/
theorem nsq_1_14_15_val : factSum {1, 14, 15} = 1394852659201 := by decide
theorem nsq_1_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 14, 15} := by
  rw [nsq_1_14_15_val]
  decide

/-- `factSum {1, 13} = 6227020801`, which is not a square. -/
theorem nsq_1_13_val : factSum {1, 13} = 6227020801 := by decide
theorem nsq_1_13 : ¬ ∃ x, x ^ 2 = factSum {1, 13} := by
  rw [nsq_1_13_val]
  decide

/-- `factSum {1, 13, 15} = 1313901388801`, which is not a square. -/
theorem nsq_1_13_15_val : factSum {1, 13, 15} = 1313901388801 := by decide
theorem nsq_1_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 13, 15} := by
  rw [nsq_1_13_15_val]
  decide

/-- `factSum {1, 13, 14} = 93405312001`, which is not a square. -/
theorem nsq_1_13_14_val : factSum {1, 13, 14} = 93405312001 := by decide
theorem nsq_1_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 13, 14} := by
  rw [nsq_1_13_14_val]
  decide

/-- `factSum {1, 13, 14, 15} = 1401079680001`, which is not a square. -/
theorem nsq_1_13_14_15_val : factSum {1, 13, 14, 15} = 1401079680001 := by decide
theorem nsq_1_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 13, 14, 15} := by
  rw [nsq_1_13_14_15_val]
  decide

/-- `factSum {1, 12} = 479001601`, which is not a square. -/
theorem nsq_1_12_val : factSum {1, 12} = 479001601 := by decide
theorem nsq_1_12 : ¬ ∃ x, x ^ 2 = factSum {1, 12} := by
  rw [nsq_1_12_val]
  decide

/-- `factSum {1, 12, 15} = 1308153369601`, which is not a square. -/
theorem nsq_1_12_15_val : factSum {1, 12, 15} = 1308153369601 := by decide
theorem nsq_1_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 15} := by
  rw [nsq_1_12_15_val]
  decide

/-- `factSum {1, 12, 14} = 87657292801`, which is not a square. -/
theorem nsq_1_12_14_val : factSum {1, 12, 14} = 87657292801 := by decide
theorem nsq_1_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 14} := by
  rw [nsq_1_12_14_val]
  decide

/-- `factSum {1, 12, 14, 15} = 1395331660801`, which is not a square. -/
theorem nsq_1_12_14_15_val : factSum {1, 12, 14, 15} = 1395331660801 := by decide
theorem nsq_1_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 14, 15} := by
  rw [nsq_1_12_14_15_val]
  decide

/-- `factSum {1, 12, 13} = 6706022401`, which is not a square. -/
theorem nsq_1_12_13_val : factSum {1, 12, 13} = 6706022401 := by decide
theorem nsq_1_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 13} := by
  rw [nsq_1_12_13_val]
  decide

/-- `factSum {1, 12, 13, 15} = 1314380390401`, which is not a square. -/
theorem nsq_1_12_13_15_val : factSum {1, 12, 13, 15} = 1314380390401 := by decide
theorem nsq_1_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 13, 15} := by
  rw [nsq_1_12_13_15_val]
  decide

/-- `factSum {1, 12, 13, 14} = 93884313601`, which is not a square. -/
theorem nsq_1_12_13_14_val : factSum {1, 12, 13, 14} = 93884313601 := by decide
theorem nsq_1_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 13, 14} := by
  rw [nsq_1_12_13_14_val]
  decide

/-- `factSum {1, 12, 13, 14, 15} = 1401558681601`, which is not a square. -/
theorem nsq_1_12_13_14_15_val : factSum {1, 12, 13, 14, 15} = 1401558681601 := by decide
theorem nsq_1_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 12, 13, 14, 15} := by
  rw [nsq_1_12_13_14_15_val]
  decide

/-- `factSum {1, 11, 12} = 518918401`, which is not a square. -/
theorem nsq_1_11_12_val : factSum {1, 11, 12} = 518918401 := by decide
theorem nsq_1_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12} := by
  rw [nsq_1_11_12_val]
  decide

/-- `factSum {1, 11, 12, 15} = 1308193286401`, which is not a square. -/
theorem nsq_1_11_12_15_val : factSum {1, 11, 12, 15} = 1308193286401 := by decide
theorem nsq_1_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 15} := by
  rw [nsq_1_11_12_15_val]
  decide

/-- `factSum {1, 11, 12, 14} = 87697209601`, which is not a square. -/
theorem nsq_1_11_12_14_val : factSum {1, 11, 12, 14} = 87697209601 := by decide
theorem nsq_1_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 14} := by
  rw [nsq_1_11_12_14_val]
  decide

/-- `factSum {1, 11, 12, 14, 15} = 1395371577601`, which is not a square. -/
theorem nsq_1_11_12_14_15_val : factSum {1, 11, 12, 14, 15} = 1395371577601 := by decide
theorem nsq_1_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 14, 15} := by
  rw [nsq_1_11_12_14_15_val]
  decide

/-- `factSum {1, 11, 12, 13} = 6745939201`, which is not a square. -/
theorem nsq_1_11_12_13_val : factSum {1, 11, 12, 13} = 6745939201 := by decide
theorem nsq_1_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 13} := by
  rw [nsq_1_11_12_13_val]
  decide

/-- `factSum {1, 11, 12, 13, 15} = 1314420307201`, which is not a square. -/
theorem nsq_1_11_12_13_15_val : factSum {1, 11, 12, 13, 15} = 1314420307201 := by decide
theorem nsq_1_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 13, 15} := by
  rw [nsq_1_11_12_13_15_val]
  decide

/-- `factSum {1, 11, 12, 13, 14} = 93924230401`, which is not a square. -/
theorem nsq_1_11_12_13_14_val : factSum {1, 11, 12, 13, 14} = 93924230401 := by decide
theorem nsq_1_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 13, 14} := by
  rw [nsq_1_11_12_13_14_val]
  decide

/-- `factSum {1, 11, 12, 13, 14, 15} = 1401598598401`, which is not a square. -/
theorem nsq_1_11_12_13_14_15_val : factSum {1, 11, 12, 13, 14, 15} = 1401598598401 := by decide
theorem nsq_1_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 11, 12, 13, 14, 15} := by
  rw [nsq_1_11_12_13_14_15_val]
  decide

/-- `factSum {1, 9, 10, 12} = 482993281`, which is not a square. -/
theorem nsq_1_9_10_12_val : factSum {1, 9, 10, 12} = 482993281 := by decide
theorem nsq_1_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12} := by
  rw [nsq_1_9_10_12_val]
  decide

/-- `factSum {1, 9, 10, 12, 15} = 1308157361281`, which is not a square. -/
theorem nsq_1_9_10_12_15_val : factSum {1, 9, 10, 12, 15} = 1308157361281 := by decide
theorem nsq_1_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 15} := by
  rw [nsq_1_9_10_12_15_val]
  decide

/-- `factSum {1, 9, 10, 12, 14} = 87661284481`, which is not a square. -/
theorem nsq_1_9_10_12_14_val : factSum {1, 9, 10, 12, 14} = 87661284481 := by decide
theorem nsq_1_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 14} := by
  rw [nsq_1_9_10_12_14_val]
  decide

/-- `factSum {1, 9, 10, 12, 14, 15} = 1395335652481`, which is not a square. -/
theorem nsq_1_9_10_12_14_15_val : factSum {1, 9, 10, 12, 14, 15} = 1395335652481 := by decide
theorem nsq_1_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 14, 15} := by
  rw [nsq_1_9_10_12_14_15_val]
  decide

/-- `factSum {1, 9, 10, 12, 13} = 6710014081`, which is not a square. -/
theorem nsq_1_9_10_12_13_val : factSum {1, 9, 10, 12, 13} = 6710014081 := by decide
theorem nsq_1_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 13} := by
  rw [nsq_1_9_10_12_13_val]
  decide

/-- `factSum {1, 9, 10, 12, 13, 15} = 1314384382081`, which is not a square. -/
theorem nsq_1_9_10_12_13_15_val : factSum {1, 9, 10, 12, 13, 15} = 1314384382081 := by decide
theorem nsq_1_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 13, 15} := by
  rw [nsq_1_9_10_12_13_15_val]
  decide

/-- `factSum {1, 9, 10, 12, 13, 14} = 93888305281`, which is not a square. -/
theorem nsq_1_9_10_12_13_14_val : factSum {1, 9, 10, 12, 13, 14} = 93888305281 := by decide
theorem nsq_1_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 13, 14} := by
  rw [nsq_1_9_10_12_13_14_val]
  decide

/-- `factSum {1, 9, 10, 12, 13, 14, 15} = 1401562673281`, which is not a square. -/
theorem nsq_1_9_10_12_13_14_15_val : factSum {1, 9, 10, 12, 13, 14, 15} = 1401562673281 := by decide
theorem nsq_1_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_1_9_10_12_13_14_15_val]
  decide

/-- `factSum {1, 8, 10} = 3669121`, which is not a square. -/
theorem nsq_1_8_10_val : factSum {1, 8, 10} = 3669121 := by decide
theorem nsq_1_8_10 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10} := by
  rw [nsq_1_8_10_val]
  decide

/-- `factSum {1, 8, 10, 15} = 1307678037121`, which is not a square. -/
theorem nsq_1_8_10_15_val : factSum {1, 8, 10, 15} = 1307678037121 := by decide
theorem nsq_1_8_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 15} := by
  rw [nsq_1_8_10_15_val]
  decide

/-- `factSum {1, 8, 10, 14} = 87181960321`, which is not a square. -/
theorem nsq_1_8_10_14_val : factSum {1, 8, 10, 14} = 87181960321 := by decide
theorem nsq_1_8_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 14} := by
  rw [nsq_1_8_10_14_val]
  decide

/-- `factSum {1, 8, 10, 14, 15} = 1394856328321`, which is not a square. -/
theorem nsq_1_8_10_14_15_val : factSum {1, 8, 10, 14, 15} = 1394856328321 := by decide
theorem nsq_1_8_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 14, 15} := by
  rw [nsq_1_8_10_14_15_val]
  decide

/-- `factSum {1, 8, 10, 13} = 6230689921`, which is not a square. -/
theorem nsq_1_8_10_13_val : factSum {1, 8, 10, 13} = 6230689921 := by decide
theorem nsq_1_8_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 13} := by
  rw [nsq_1_8_10_13_val]
  decide

/-- `factSum {1, 8, 10, 13, 15} = 1313905057921`, which is not a square. -/
theorem nsq_1_8_10_13_15_val : factSum {1, 8, 10, 13, 15} = 1313905057921 := by decide
theorem nsq_1_8_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 13, 15} := by
  rw [nsq_1_8_10_13_15_val]
  decide

/-- `factSum {1, 8, 10, 13, 14} = 93408981121`, which is not a square. -/
theorem nsq_1_8_10_13_14_val : factSum {1, 8, 10, 13, 14} = 93408981121 := by decide
theorem nsq_1_8_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 13, 14} := by
  rw [nsq_1_8_10_13_14_val]
  decide

/-- `factSum {1, 8, 10, 13, 14, 15} = 1401083349121`, which is not a square. -/
theorem nsq_1_8_10_13_14_15_val : factSum {1, 8, 10, 13, 14, 15} = 1401083349121 := by decide
theorem nsq_1_8_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 13, 14, 15} := by
  rw [nsq_1_8_10_13_14_15_val]
  decide

/-- `factSum {1, 8, 10, 12} = 482670721`, which is not a square. -/
theorem nsq_1_8_10_12_val : factSum {1, 8, 10, 12} = 482670721 := by decide
theorem nsq_1_8_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12} := by
  rw [nsq_1_8_10_12_val]
  decide

/-- `factSum {1, 8, 10, 12, 15} = 1308157038721`, which is not a square. -/
theorem nsq_1_8_10_12_15_val : factSum {1, 8, 10, 12, 15} = 1308157038721 := by decide
theorem nsq_1_8_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 15} := by
  rw [nsq_1_8_10_12_15_val]
  decide

/-- `factSum {1, 8, 10, 12, 14} = 87660961921`, which is not a square. -/
theorem nsq_1_8_10_12_14_val : factSum {1, 8, 10, 12, 14} = 87660961921 := by decide
theorem nsq_1_8_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 14} := by
  rw [nsq_1_8_10_12_14_val]
  decide

/-- `factSum {1, 8, 10, 12, 14, 15} = 1395335329921`, which is not a square. -/
theorem nsq_1_8_10_12_14_15_val : factSum {1, 8, 10, 12, 14, 15} = 1395335329921 := by decide
theorem nsq_1_8_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 14, 15} := by
  rw [nsq_1_8_10_12_14_15_val]
  decide

/-- `factSum {1, 8, 10, 12, 13} = 6709691521`, which is not a square. -/
theorem nsq_1_8_10_12_13_val : factSum {1, 8, 10, 12, 13} = 6709691521 := by decide
theorem nsq_1_8_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 13} := by
  rw [nsq_1_8_10_12_13_val]
  decide

/-- `factSum {1, 8, 10, 12, 13, 15} = 1314384059521`, which is not a square. -/
theorem nsq_1_8_10_12_13_15_val : factSum {1, 8, 10, 12, 13, 15} = 1314384059521 := by decide
theorem nsq_1_8_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 13, 15} := by
  rw [nsq_1_8_10_12_13_15_val]
  decide

/-- `factSum {1, 8, 10, 12, 13, 14} = 93887982721`, which is not a square. -/
theorem nsq_1_8_10_12_13_14_val : factSum {1, 8, 10, 12, 13, 14} = 93887982721 := by decide
theorem nsq_1_8_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 13, 14} := by
  rw [nsq_1_8_10_12_13_14_val]
  decide

/-- `factSum {1, 8, 10, 12, 13, 14, 15} = 1401562350721`, which is not a square. -/
theorem nsq_1_8_10_12_13_14_15_val : factSum {1, 8, 10, 12, 13, 14, 15} = 1401562350721 := by decide
theorem nsq_1_8_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 12, 13, 14, 15} := by
  rw [nsq_1_8_10_12_13_14_15_val]
  decide

/-- `factSum {1, 8, 10, 11, 12} = 522587521`, which is not a square. -/
theorem nsq_1_8_10_11_12_val : factSum {1, 8, 10, 11, 12} = 522587521 := by decide
theorem nsq_1_8_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12} := by
  rw [nsq_1_8_10_11_12_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 15} = 1308196955521`, which is not a square. -/
theorem nsq_1_8_10_11_12_15_val : factSum {1, 8, 10, 11, 12, 15} = 1308196955521 := by decide
theorem nsq_1_8_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 15} := by
  rw [nsq_1_8_10_11_12_15_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 14} = 87700878721`, which is not a square. -/
theorem nsq_1_8_10_11_12_14_val : factSum {1, 8, 10, 11, 12, 14} = 87700878721 := by decide
theorem nsq_1_8_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 14} := by
  rw [nsq_1_8_10_11_12_14_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 14, 15} = 1395375246721`, which is not a square. -/
theorem nsq_1_8_10_11_12_14_15_val : factSum {1, 8, 10, 11, 12, 14, 15} = 1395375246721 := by decide
theorem nsq_1_8_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 14, 15} := by
  rw [nsq_1_8_10_11_12_14_15_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 13} = 6749608321`, which is not a square. -/
theorem nsq_1_8_10_11_12_13_val : factSum {1, 8, 10, 11, 12, 13} = 6749608321 := by decide
theorem nsq_1_8_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 13} := by
  rw [nsq_1_8_10_11_12_13_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 13, 15} = 1314423976321`, which is not a square. -/
theorem nsq_1_8_10_11_12_13_15_val : factSum {1, 8, 10, 11, 12, 13, 15} = 1314423976321 := by decide
theorem nsq_1_8_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 13, 15} := by
  rw [nsq_1_8_10_11_12_13_15_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 13, 14} = 93927899521`, which is not a square. -/
theorem nsq_1_8_10_11_12_13_14_val : factSum {1, 8, 10, 11, 12, 13, 14} = 93927899521 := by decide
theorem nsq_1_8_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 13, 14} := by
  rw [nsq_1_8_10_11_12_13_14_val]
  decide

/-- `factSum {1, 8, 10, 11, 12, 13, 14, 15} = 1401602267521`, which is not a square. -/
theorem nsq_1_8_10_11_12_13_14_15_val : factSum {1, 8, 10, 11, 12, 13, 14, 15} = 1401602267521 := by decide
theorem nsq_1_8_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 8, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_8_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 7, 15} = 1307674373041`, which is not a square. -/
theorem nsq_1_7_15_val : factSum {1, 7, 15} = 1307674373041 := by decide
theorem nsq_1_7_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 15} := by
  rw [nsq_1_7_15_val]
  decide

/-- `factSum {1, 7, 14} = 87178296241`, which is not a square. -/
theorem nsq_1_7_14_val : factSum {1, 7, 14} = 87178296241 := by decide
theorem nsq_1_7_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 14} := by
  rw [nsq_1_7_14_val]
  decide

/-- `factSum {1, 7, 14, 15} = 1394852664241`, which is not a square. -/
theorem nsq_1_7_14_15_val : factSum {1, 7, 14, 15} = 1394852664241 := by decide
theorem nsq_1_7_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 14, 15} := by
  rw [nsq_1_7_14_15_val]
  decide

/-- `factSum {1, 7, 13} = 6227025841`, which is not a square. -/
theorem nsq_1_7_13_val : factSum {1, 7, 13} = 6227025841 := by decide
theorem nsq_1_7_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 13} := by
  rw [nsq_1_7_13_val]
  decide

/-- `factSum {1, 7, 13, 15} = 1313901393841`, which is not a square. -/
theorem nsq_1_7_13_15_val : factSum {1, 7, 13, 15} = 1313901393841 := by decide
theorem nsq_1_7_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 13, 15} := by
  rw [nsq_1_7_13_15_val]
  decide

/-- `factSum {1, 7, 13, 14} = 93405317041`, which is not a square. -/
theorem nsq_1_7_13_14_val : factSum {1, 7, 13, 14} = 93405317041 := by decide
theorem nsq_1_7_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 13, 14} := by
  rw [nsq_1_7_13_14_val]
  decide

/-- `factSum {1, 7, 13, 14, 15} = 1401079685041`, which is not a square. -/
theorem nsq_1_7_13_14_15_val : factSum {1, 7, 13, 14, 15} = 1401079685041 := by decide
theorem nsq_1_7_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 13, 14, 15} := by
  rw [nsq_1_7_13_14_15_val]
  decide

/-- `factSum {1, 7, 12} = 479006641`, which is not a square. -/
theorem nsq_1_7_12_val : factSum {1, 7, 12} = 479006641 := by decide
theorem nsq_1_7_12 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12} := by
  rw [nsq_1_7_12_val]
  decide

/-- `factSum {1, 7, 12, 15} = 1308153374641`, which is not a square. -/
theorem nsq_1_7_12_15_val : factSum {1, 7, 12, 15} = 1308153374641 := by decide
theorem nsq_1_7_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 15} := by
  rw [nsq_1_7_12_15_val]
  decide

/-- `factSum {1, 7, 12, 14} = 87657297841`, which is not a square. -/
theorem nsq_1_7_12_14_val : factSum {1, 7, 12, 14} = 87657297841 := by decide
theorem nsq_1_7_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 14} := by
  rw [nsq_1_7_12_14_val]
  decide

/-- `factSum {1, 7, 12, 14, 15} = 1395331665841`, which is not a square. -/
theorem nsq_1_7_12_14_15_val : factSum {1, 7, 12, 14, 15} = 1395331665841 := by decide
theorem nsq_1_7_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 14, 15} := by
  rw [nsq_1_7_12_14_15_val]
  decide

/-- `factSum {1, 7, 12, 13} = 6706027441`, which is not a square. -/
theorem nsq_1_7_12_13_val : factSum {1, 7, 12, 13} = 6706027441 := by decide
theorem nsq_1_7_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 13} := by
  rw [nsq_1_7_12_13_val]
  decide

/-- `factSum {1, 7, 12, 13, 15} = 1314380395441`, which is not a square. -/
theorem nsq_1_7_12_13_15_val : factSum {1, 7, 12, 13, 15} = 1314380395441 := by decide
theorem nsq_1_7_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 13, 15} := by
  rw [nsq_1_7_12_13_15_val]
  decide

/-- `factSum {1, 7, 12, 13, 14} = 93884318641`, which is not a square. -/
theorem nsq_1_7_12_13_14_val : factSum {1, 7, 12, 13, 14} = 93884318641 := by decide
theorem nsq_1_7_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 13, 14} := by
  rw [nsq_1_7_12_13_14_val]
  decide

/-- `factSum {1, 7, 12, 13, 14, 15} = 1401558686641`, which is not a square. -/
theorem nsq_1_7_12_13_14_15_val : factSum {1, 7, 12, 13, 14, 15} = 1401558686641 := by decide
theorem nsq_1_7_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 12, 13, 14, 15} := by
  rw [nsq_1_7_12_13_14_15_val]
  decide

/-- `factSum {1, 7, 11, 12} = 518923441`, which is not a square. -/
theorem nsq_1_7_11_12_val : factSum {1, 7, 11, 12} = 518923441 := by decide
theorem nsq_1_7_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12} := by
  rw [nsq_1_7_11_12_val]
  decide

/-- `factSum {1, 7, 11, 12, 15} = 1308193291441`, which is not a square. -/
theorem nsq_1_7_11_12_15_val : factSum {1, 7, 11, 12, 15} = 1308193291441 := by decide
theorem nsq_1_7_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 15} := by
  rw [nsq_1_7_11_12_15_val]
  decide

/-- `factSum {1, 7, 11, 12, 14} = 87697214641`, which is not a square. -/
theorem nsq_1_7_11_12_14_val : factSum {1, 7, 11, 12, 14} = 87697214641 := by decide
theorem nsq_1_7_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 14} := by
  rw [nsq_1_7_11_12_14_val]
  decide

/-- `factSum {1, 7, 11, 12, 14, 15} = 1395371582641`, which is not a square. -/
theorem nsq_1_7_11_12_14_15_val : factSum {1, 7, 11, 12, 14, 15} = 1395371582641 := by decide
theorem nsq_1_7_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 14, 15} := by
  rw [nsq_1_7_11_12_14_15_val]
  decide

/-- `factSum {1, 7, 11, 12, 13} = 6745944241`, which is not a square. -/
theorem nsq_1_7_11_12_13_val : factSum {1, 7, 11, 12, 13} = 6745944241 := by decide
theorem nsq_1_7_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 13} := by
  rw [nsq_1_7_11_12_13_val]
  decide

/-- `factSum {1, 7, 11, 12, 13, 15} = 1314420312241`, which is not a square. -/
theorem nsq_1_7_11_12_13_15_val : factSum {1, 7, 11, 12, 13, 15} = 1314420312241 := by decide
theorem nsq_1_7_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 13, 15} := by
  rw [nsq_1_7_11_12_13_15_val]
  decide

/-- `factSum {1, 7, 11, 12, 13, 14} = 93924235441`, which is not a square. -/
theorem nsq_1_7_11_12_13_14_val : factSum {1, 7, 11, 12, 13, 14} = 93924235441 := by decide
theorem nsq_1_7_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 13, 14} := by
  rw [nsq_1_7_11_12_13_14_val]
  decide

/-- `factSum {1, 7, 11, 12, 13, 14, 15} = 1401598603441`, which is not a square. -/
theorem nsq_1_7_11_12_13_14_15_val : factSum {1, 7, 11, 12, 13, 14, 15} = 1401598603441 := by decide
theorem nsq_1_7_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 11, 12, 13, 14, 15} := by
  rw [nsq_1_7_11_12_13_14_15_val]
  decide

/-- `factSum {1, 7, 9, 11} = 40284721`, which is not a square. -/
theorem nsq_1_7_9_11_val : factSum {1, 7, 9, 11} = 40284721 := by decide
theorem nsq_1_7_9_11 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11} := by
  rw [nsq_1_7_9_11_val]
  decide

/-- `factSum {1, 7, 9, 11, 15} = 1307714652721`, which is not a square. -/
theorem nsq_1_7_9_11_15_val : factSum {1, 7, 9, 11, 15} = 1307714652721 := by decide
theorem nsq_1_7_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 15} := by
  rw [nsq_1_7_9_11_15_val]
  decide

/-- `factSum {1, 7, 9, 11, 14} = 87218575921`, which is not a square. -/
theorem nsq_1_7_9_11_14_val : factSum {1, 7, 9, 11, 14} = 87218575921 := by decide
theorem nsq_1_7_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 14} := by
  rw [nsq_1_7_9_11_14_val]
  decide

/-- `factSum {1, 7, 9, 11, 14, 15} = 1394892943921`, which is not a square. -/
theorem nsq_1_7_9_11_14_15_val : factSum {1, 7, 9, 11, 14, 15} = 1394892943921 := by decide
theorem nsq_1_7_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 14, 15} := by
  rw [nsq_1_7_9_11_14_15_val]
  decide

/-- `factSum {1, 7, 9, 11, 13} = 6267305521`, which is not a square. -/
theorem nsq_1_7_9_11_13_val : factSum {1, 7, 9, 11, 13} = 6267305521 := by decide
theorem nsq_1_7_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 13} := by
  rw [nsq_1_7_9_11_13_val]
  decide

/-- `factSum {1, 7, 9, 11, 13, 15} = 1313941673521`, which is not a square. -/
theorem nsq_1_7_9_11_13_15_val : factSum {1, 7, 9, 11, 13, 15} = 1313941673521 := by decide
theorem nsq_1_7_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 13, 15} := by
  rw [nsq_1_7_9_11_13_15_val]
  decide

/-- `factSum {1, 7, 9, 11, 13, 14} = 93445596721`, which is not a square. -/
theorem nsq_1_7_9_11_13_14_val : factSum {1, 7, 9, 11, 13, 14} = 93445596721 := by decide
theorem nsq_1_7_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 13, 14} := by
  rw [nsq_1_7_9_11_13_14_val]
  decide

/-- `factSum {1, 7, 9, 11, 13, 14, 15} = 1401119964721`, which is not a square. -/
theorem nsq_1_7_9_11_13_14_15_val : factSum {1, 7, 9, 11, 13, 14, 15} = 1401119964721 := by decide
theorem nsq_1_7_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 11, 13, 14, 15} := by
  rw [nsq_1_7_9_11_13_14_15_val]
  decide

/-- `factSum {1, 7, 9, 10} = 3996721`, which is not a square. -/
theorem nsq_1_7_9_10_val : factSum {1, 7, 9, 10} = 3996721 := by decide
theorem nsq_1_7_9_10 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10} := by
  rw [nsq_1_7_9_10_val]
  decide

/-- `factSum {1, 7, 9, 10, 15} = 1307678364721`, which is not a square. -/
theorem nsq_1_7_9_10_15_val : factSum {1, 7, 9, 10, 15} = 1307678364721 := by decide
theorem nsq_1_7_9_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 15} := by
  rw [nsq_1_7_9_10_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 14} = 87182287921`, which is not a square. -/
theorem nsq_1_7_9_10_14_val : factSum {1, 7, 9, 10, 14} = 87182287921 := by decide
theorem nsq_1_7_9_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 14} := by
  rw [nsq_1_7_9_10_14_val]
  decide

/-- `factSum {1, 7, 9, 10, 14, 15} = 1394856655921`, which is not a square. -/
theorem nsq_1_7_9_10_14_15_val : factSum {1, 7, 9, 10, 14, 15} = 1394856655921 := by decide
theorem nsq_1_7_9_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 14, 15} := by
  rw [nsq_1_7_9_10_14_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 13} = 6231017521`, which is not a square. -/
theorem nsq_1_7_9_10_13_val : factSum {1, 7, 9, 10, 13} = 6231017521 := by decide
theorem nsq_1_7_9_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 13} := by
  rw [nsq_1_7_9_10_13_val]
  decide

/-- `factSum {1, 7, 9, 10, 13, 15} = 1313905385521`, which is not a square. -/
theorem nsq_1_7_9_10_13_15_val : factSum {1, 7, 9, 10, 13, 15} = 1313905385521 := by decide
theorem nsq_1_7_9_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 13, 15} := by
  rw [nsq_1_7_9_10_13_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 13, 14} = 93409308721`, which is not a square. -/
theorem nsq_1_7_9_10_13_14_val : factSum {1, 7, 9, 10, 13, 14} = 93409308721 := by decide
theorem nsq_1_7_9_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 13, 14} := by
  rw [nsq_1_7_9_10_13_14_val]
  decide

/-- `factSum {1, 7, 9, 10, 13, 14, 15} = 1401083676721`, which is not a square. -/
theorem nsq_1_7_9_10_13_14_15_val : factSum {1, 7, 9, 10, 13, 14, 15} = 1401083676721 := by decide
theorem nsq_1_7_9_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 13, 14, 15} := by
  rw [nsq_1_7_9_10_13_14_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 12} = 482998321`, which is not a square. -/
theorem nsq_1_7_9_10_12_val : factSum {1, 7, 9, 10, 12} = 482998321 := by decide
theorem nsq_1_7_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12} := by
  rw [nsq_1_7_9_10_12_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 15} = 1308157366321`, which is not a square. -/
theorem nsq_1_7_9_10_12_15_val : factSum {1, 7, 9, 10, 12, 15} = 1308157366321 := by decide
theorem nsq_1_7_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 15} := by
  rw [nsq_1_7_9_10_12_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 14} = 87661289521`, which is not a square. -/
theorem nsq_1_7_9_10_12_14_val : factSum {1, 7, 9, 10, 12, 14} = 87661289521 := by decide
theorem nsq_1_7_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 14} := by
  rw [nsq_1_7_9_10_12_14_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 14, 15} = 1395335657521`, which is not a square. -/
theorem nsq_1_7_9_10_12_14_15_val : factSum {1, 7, 9, 10, 12, 14, 15} = 1395335657521 := by decide
theorem nsq_1_7_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 14, 15} := by
  rw [nsq_1_7_9_10_12_14_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 13} = 6710019121`, which is not a square. -/
theorem nsq_1_7_9_10_12_13_val : factSum {1, 7, 9, 10, 12, 13} = 6710019121 := by decide
theorem nsq_1_7_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 13} := by
  rw [nsq_1_7_9_10_12_13_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 13, 15} = 1314384387121`, which is not a square. -/
theorem nsq_1_7_9_10_12_13_15_val : factSum {1, 7, 9, 10, 12, 13, 15} = 1314384387121 := by decide
theorem nsq_1_7_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 13, 15} := by
  rw [nsq_1_7_9_10_12_13_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 13, 14} = 93888310321`, which is not a square. -/
theorem nsq_1_7_9_10_12_13_14_val : factSum {1, 7, 9, 10, 12, 13, 14} = 93888310321 := by decide
theorem nsq_1_7_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 13, 14} := by
  rw [nsq_1_7_9_10_12_13_14_val]
  decide

/-- `factSum {1, 7, 9, 10, 12, 13, 14, 15} = 1401562678321`, which is not a square. -/
theorem nsq_1_7_9_10_12_13_14_15_val : factSum {1, 7, 9, 10, 12, 13, 14, 15} = 1401562678321 := by decide
theorem nsq_1_7_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_1_7_9_10_12_13_14_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12} = 522915121`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_val : factSum {1, 7, 9, 10, 11, 12} = 522915121 := by decide
theorem nsq_1_7_9_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12} := by
  rw [nsq_1_7_9_10_11_12_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 15} = 1308197283121`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_15_val : factSum {1, 7, 9, 10, 11, 12, 15} = 1308197283121 := by decide
theorem nsq_1_7_9_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 15} := by
  rw [nsq_1_7_9_10_11_12_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 14} = 87701206321`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_14_val : factSum {1, 7, 9, 10, 11, 12, 14} = 87701206321 := by decide
theorem nsq_1_7_9_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 14} := by
  rw [nsq_1_7_9_10_11_12_14_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 14, 15} = 1395375574321`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_14_15_val : factSum {1, 7, 9, 10, 11, 12, 14, 15} = 1395375574321 := by decide
theorem nsq_1_7_9_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 14, 15} := by
  rw [nsq_1_7_9_10_11_12_14_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 13} = 6749935921`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_13_val : factSum {1, 7, 9, 10, 11, 12, 13} = 6749935921 := by decide
theorem nsq_1_7_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 13} := by
  rw [nsq_1_7_9_10_11_12_13_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 13, 15} = 1314424303921`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_13_15_val : factSum {1, 7, 9, 10, 11, 12, 13, 15} = 1314424303921 := by decide
theorem nsq_1_7_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_1_7_9_10_11_12_13_15_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 13, 14} = 93928227121`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_13_14_val : factSum {1, 7, 9, 10, 11, 12, 13, 14} = 93928227121 := by decide
theorem nsq_1_7_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_1_7_9_10_11_12_13_14_val]
  decide

/-- `factSum {1, 7, 9, 10, 11, 12, 13, 14, 15} = 1401602595121`, which is not a square. -/
theorem nsq_1_7_9_10_11_12_13_14_15_val : factSum {1, 7, 9, 10, 11, 12, 13, 14, 15} = 1401602595121 := by decide
theorem nsq_1_7_9_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 9, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_7_9_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 12} = 479409841`, which is not a square. -/
theorem nsq_1_7_8_9_12_val : factSum {1, 7, 8, 9, 12} = 479409841 := by decide
theorem nsq_1_7_8_9_12 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12} := by
  rw [nsq_1_7_8_9_12_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 15} = 1308153777841`, which is not a square. -/
theorem nsq_1_7_8_9_12_15_val : factSum {1, 7, 8, 9, 12, 15} = 1308153777841 := by decide
theorem nsq_1_7_8_9_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 15} := by
  rw [nsq_1_7_8_9_12_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 14} = 87657701041`, which is not a square. -/
theorem nsq_1_7_8_9_12_14_val : factSum {1, 7, 8, 9, 12, 14} = 87657701041 := by decide
theorem nsq_1_7_8_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 14} := by
  rw [nsq_1_7_8_9_12_14_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 14, 15} = 1395332069041`, which is not a square. -/
theorem nsq_1_7_8_9_12_14_15_val : factSum {1, 7, 8, 9, 12, 14, 15} = 1395332069041 := by decide
theorem nsq_1_7_8_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 14, 15} := by
  rw [nsq_1_7_8_9_12_14_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 13} = 6706430641`, which is not a square. -/
theorem nsq_1_7_8_9_12_13_val : factSum {1, 7, 8, 9, 12, 13} = 6706430641 := by decide
theorem nsq_1_7_8_9_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 13} := by
  rw [nsq_1_7_8_9_12_13_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 13, 15} = 1314380798641`, which is not a square. -/
theorem nsq_1_7_8_9_12_13_15_val : factSum {1, 7, 8, 9, 12, 13, 15} = 1314380798641 := by decide
theorem nsq_1_7_8_9_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 13, 15} := by
  rw [nsq_1_7_8_9_12_13_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 13, 14} = 93884721841`, which is not a square. -/
theorem nsq_1_7_8_9_12_13_14_val : factSum {1, 7, 8, 9, 12, 13, 14} = 93884721841 := by decide
theorem nsq_1_7_8_9_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 13, 14} := by
  rw [nsq_1_7_8_9_12_13_14_val]
  decide

/-- `factSum {1, 7, 8, 9, 12, 13, 14, 15} = 1401559089841`, which is not a square. -/
theorem nsq_1_7_8_9_12_13_14_15_val : factSum {1, 7, 8, 9, 12, 13, 14, 15} = 1401559089841 := by decide
theorem nsq_1_7_8_9_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 12, 13, 14, 15} := by
  rw [nsq_1_7_8_9_12_13_14_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 11} = 40325041`, which is not a square. -/
theorem nsq_1_7_8_9_11_val : factSum {1, 7, 8, 9, 11} = 40325041 := by decide
theorem nsq_1_7_8_9_11 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11} := by
  rw [nsq_1_7_8_9_11_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 15} = 1307714693041`, which is not a square. -/
theorem nsq_1_7_8_9_11_15_val : factSum {1, 7, 8, 9, 11, 15} = 1307714693041 := by decide
theorem nsq_1_7_8_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 15} := by
  rw [nsq_1_7_8_9_11_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 14} = 87218616241`, which is not a square. -/
theorem nsq_1_7_8_9_11_14_val : factSum {1, 7, 8, 9, 11, 14} = 87218616241 := by decide
theorem nsq_1_7_8_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 14} := by
  rw [nsq_1_7_8_9_11_14_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 14, 15} = 1394892984241`, which is not a square. -/
theorem nsq_1_7_8_9_11_14_15_val : factSum {1, 7, 8, 9, 11, 14, 15} = 1394892984241 := by decide
theorem nsq_1_7_8_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 14, 15} := by
  rw [nsq_1_7_8_9_11_14_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 13} = 6267345841`, which is not a square. -/
theorem nsq_1_7_8_9_11_13_val : factSum {1, 7, 8, 9, 11, 13} = 6267345841 := by decide
theorem nsq_1_7_8_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 13} := by
  rw [nsq_1_7_8_9_11_13_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 13, 15} = 1313941713841`, which is not a square. -/
theorem nsq_1_7_8_9_11_13_15_val : factSum {1, 7, 8, 9, 11, 13, 15} = 1313941713841 := by decide
theorem nsq_1_7_8_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 13, 15} := by
  rw [nsq_1_7_8_9_11_13_15_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 13, 14} = 93445637041`, which is not a square. -/
theorem nsq_1_7_8_9_11_13_14_val : factSum {1, 7, 8, 9, 11, 13, 14} = 93445637041 := by decide
theorem nsq_1_7_8_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 13, 14} := by
  rw [nsq_1_7_8_9_11_13_14_val]
  decide

/-- `factSum {1, 7, 8, 9, 11, 13, 14, 15} = 1401120005041`, which is not a square. -/
theorem nsq_1_7_8_9_11_13_14_15_val : factSum {1, 7, 8, 9, 11, 13, 14, 15} = 1401120005041 := by decide
theorem nsq_1_7_8_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 7, 8, 9, 11, 13, 14, 15} := by
  rw [nsq_1_7_8_9_11_13_14_15_val]
  decide

/-- `factSum {1, 6, 10, 13} = 6230650321`, which is not a square. -/
theorem nsq_1_6_10_13_val : factSum {1, 6, 10, 13} = 6230650321 := by decide
theorem nsq_1_6_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 10, 13} := by
  rw [nsq_1_6_10_13_val]
  decide

/-- `factSum {1, 6, 10, 13, 15} = 1313905018321`, which is not a square. -/
theorem nsq_1_6_10_13_15_val : factSum {1, 6, 10, 13, 15} = 1313905018321 := by decide
theorem nsq_1_6_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 10, 13, 15} := by
  rw [nsq_1_6_10_13_15_val]
  decide

/-- `factSum {1, 6, 10, 13, 14} = 93408941521`, which is not a square. -/
theorem nsq_1_6_10_13_14_val : factSum {1, 6, 10, 13, 14} = 93408941521 := by decide
theorem nsq_1_6_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 10, 13, 14} := by
  rw [nsq_1_6_10_13_14_val]
  decide

/-- `factSum {1, 6, 10, 13, 14, 15} = 1401083309521`, which is not a square. -/
theorem nsq_1_6_10_13_14_15_val : factSum {1, 6, 10, 13, 14, 15} = 1401083309521 := by decide
theorem nsq_1_6_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 10, 13, 14, 15} := by
  rw [nsq_1_6_10_13_14_15_val]
  decide

/-- `factSum {1, 6, 8, 11, 12} = 518959441`, which is not a square. -/
theorem nsq_1_6_8_11_12_val : factSum {1, 6, 8, 11, 12} = 518959441 := by decide
theorem nsq_1_6_8_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 11, 12} := by
  rw [nsq_1_6_8_11_12_val]
  decide

/-- `factSum {1, 6, 8, 11, 12, 15} = 1308193327441`, which is not a square. -/
theorem nsq_1_6_8_11_12_15_val : factSum {1, 6, 8, 11, 12, 15} = 1308193327441 := by decide
theorem nsq_1_6_8_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 11, 12, 15} := by
  rw [nsq_1_6_8_11_12_15_val]
  decide

/-- `factSum {1, 6, 8, 11, 12, 14} = 87697250641`, which is not a square. -/
theorem nsq_1_6_8_11_12_14_val : factSum {1, 6, 8, 11, 12, 14} = 87697250641 := by decide
theorem nsq_1_6_8_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 11, 12, 14} := by
  rw [nsq_1_6_8_11_12_14_val]
  decide

/-- `factSum {1, 6, 8, 11, 12, 14, 15} = 1395371618641`, which is not a square. -/
theorem nsq_1_6_8_11_12_14_15_val : factSum {1, 6, 8, 11, 12, 14, 15} = 1395371618641 := by decide
theorem nsq_1_6_8_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 11, 12, 14, 15} := by
  rw [nsq_1_6_8_11_12_14_15_val]
  decide

/-- `factSum {1, 6, 8, 9, 11, 13} = 6267341521`, which is not a square. -/
theorem nsq_1_6_8_9_11_13_val : factSum {1, 6, 8, 9, 11, 13} = 6267341521 := by decide
theorem nsq_1_6_8_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 11, 13} := by
  rw [nsq_1_6_8_9_11_13_val]
  decide

/-- `factSum {1, 6, 8, 9, 11, 13, 15} = 1313941709521`, which is not a square. -/
theorem nsq_1_6_8_9_11_13_15_val : factSum {1, 6, 8, 9, 11, 13, 15} = 1313941709521 := by decide
theorem nsq_1_6_8_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 11, 13, 15} := by
  rw [nsq_1_6_8_9_11_13_15_val]
  decide

/-- `factSum {1, 6, 8, 9, 11, 13, 14} = 93445632721`, which is not a square. -/
theorem nsq_1_6_8_9_11_13_14_val : factSum {1, 6, 8, 9, 11, 13, 14} = 93445632721 := by decide
theorem nsq_1_6_8_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 11, 13, 14} := by
  rw [nsq_1_6_8_9_11_13_14_val]
  decide

/-- `factSum {1, 6, 8, 9, 11, 13, 14, 15} = 1401120000721`, which is not a square. -/
theorem nsq_1_6_8_9_11_13_14_15_val : factSum {1, 6, 8, 9, 11, 13, 14, 15} = 1401120000721 := by decide
theorem nsq_1_6_8_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 11, 13, 14, 15} := by
  rw [nsq_1_6_8_9_11_13_14_15_val]
  decide

/-- `factSum {1, 6, 8, 9, 10, 11, 12, 13} = 6749971921`, which is not a square. -/
theorem nsq_1_6_8_9_10_11_12_13_val : factSum {1, 6, 8, 9, 10, 11, 12, 13} = 6749971921 := by decide
theorem nsq_1_6_8_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 10, 11, 12, 13} := by
  rw [nsq_1_6_8_9_10_11_12_13_val]
  decide

/-- `factSum {1, 6, 8, 9, 10, 11, 12, 13, 15} = 1314424339921`, which is not a square. -/
theorem nsq_1_6_8_9_10_11_12_13_15_val : factSum {1, 6, 8, 9, 10, 11, 12, 13, 15} = 1314424339921 := by decide
theorem nsq_1_6_8_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_1_6_8_9_10_11_12_13_15_val]
  decide

/-- `factSum {1, 6, 8, 9, 10, 11, 12, 13, 14} = 93928263121`, which is not a square. -/
theorem nsq_1_6_8_9_10_11_12_13_14_val : factSum {1, 6, 8, 9, 10, 11, 12, 13, 14} = 93928263121 := by decide
theorem nsq_1_6_8_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_1_6_8_9_10_11_12_13_14_val]
  decide

/-- `factSum {1, 6, 8, 9, 10, 11, 12, 13, 14, 15} = 1401602631121`, which is not a square. -/
theorem nsq_1_6_8_9_10_11_12_13_14_15_val : factSum {1, 6, 8, 9, 10, 11, 12, 13, 14, 15} = 1401602631121 := by decide
theorem nsq_1_6_8_9_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 8, 9, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_6_8_9_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 6, 7, 9, 11, 13} = 6267306241`, which is not a square. -/
theorem nsq_1_6_7_9_11_13_val : factSum {1, 6, 7, 9, 11, 13} = 6267306241 := by decide
theorem nsq_1_6_7_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 7, 9, 11, 13} := by
  rw [nsq_1_6_7_9_11_13_val]
  decide

/-- `factSum {1, 6, 7, 9, 11, 13, 15} = 1313941674241`, which is not a square. -/
theorem nsq_1_6_7_9_11_13_15_val : factSum {1, 6, 7, 9, 11, 13, 15} = 1313941674241 := by decide
theorem nsq_1_6_7_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 7, 9, 11, 13, 15} := by
  rw [nsq_1_6_7_9_11_13_15_val]
  decide

/-- `factSum {1, 6, 7, 9, 11, 13, 14} = 93445597441`, which is not a square. -/
theorem nsq_1_6_7_9_11_13_14_val : factSum {1, 6, 7, 9, 11, 13, 14} = 93445597441 := by decide
theorem nsq_1_6_7_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 7, 9, 11, 13, 14} := by
  rw [nsq_1_6_7_9_11_13_14_val]
  decide

/-- `factSum {1, 6, 7, 9, 11, 13, 14, 15} = 1401119965441`, which is not a square. -/
theorem nsq_1_6_7_9_11_13_14_15_val : factSum {1, 6, 7, 9, 11, 13, 14, 15} = 1401119965441 := by decide
theorem nsq_1_6_7_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 6, 7, 9, 11, 13, 14, 15} := by
  rw [nsq_1_6_7_9_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 15} = 1307674368121`, which is not a square. -/
theorem nsq_1_5_15_val : factSum {1, 5, 15} = 1307674368121 := by decide
theorem nsq_1_5_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 15} := by
  rw [nsq_1_5_15_val]
  decide

/-- `factSum {1, 5, 14} = 87178291321`, which is not a square. -/
theorem nsq_1_5_14_val : factSum {1, 5, 14} = 87178291321 := by decide
theorem nsq_1_5_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 14} := by
  rw [nsq_1_5_14_val]
  decide

/-- `factSum {1, 5, 14, 15} = 1394852659321`, which is not a square. -/
theorem nsq_1_5_14_15_val : factSum {1, 5, 14, 15} = 1394852659321 := by decide
theorem nsq_1_5_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 14, 15} := by
  rw [nsq_1_5_14_15_val]
  decide

/-- `factSum {1, 5, 13} = 6227020921`, which is not a square. -/
theorem nsq_1_5_13_val : factSum {1, 5, 13} = 6227020921 := by decide
theorem nsq_1_5_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 13} := by
  rw [nsq_1_5_13_val]
  decide

/-- `factSum {1, 5, 13, 15} = 1313901388921`, which is not a square. -/
theorem nsq_1_5_13_15_val : factSum {1, 5, 13, 15} = 1313901388921 := by decide
theorem nsq_1_5_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 13, 15} := by
  rw [nsq_1_5_13_15_val]
  decide

/-- `factSum {1, 5, 13, 14} = 93405312121`, which is not a square. -/
theorem nsq_1_5_13_14_val : factSum {1, 5, 13, 14} = 93405312121 := by decide
theorem nsq_1_5_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 13, 14} := by
  rw [nsq_1_5_13_14_val]
  decide

/-- `factSum {1, 5, 13, 14, 15} = 1401079680121`, which is not a square. -/
theorem nsq_1_5_13_14_15_val : factSum {1, 5, 13, 14, 15} = 1401079680121 := by decide
theorem nsq_1_5_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 13, 14, 15} := by
  rw [nsq_1_5_13_14_15_val]
  decide

/-- `factSum {1, 5, 12} = 479001721`, which is not a square. -/
theorem nsq_1_5_12_val : factSum {1, 5, 12} = 479001721 := by decide
theorem nsq_1_5_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12} := by
  rw [nsq_1_5_12_val]
  decide

/-- `factSum {1, 5, 12, 15} = 1308153369721`, which is not a square. -/
theorem nsq_1_5_12_15_val : factSum {1, 5, 12, 15} = 1308153369721 := by decide
theorem nsq_1_5_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 15} := by
  rw [nsq_1_5_12_15_val]
  decide

/-- `factSum {1, 5, 12, 14} = 87657292921`, which is not a square. -/
theorem nsq_1_5_12_14_val : factSum {1, 5, 12, 14} = 87657292921 := by decide
theorem nsq_1_5_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 14} := by
  rw [nsq_1_5_12_14_val]
  decide

/-- `factSum {1, 5, 12, 14, 15} = 1395331660921`, which is not a square. -/
theorem nsq_1_5_12_14_15_val : factSum {1, 5, 12, 14, 15} = 1395331660921 := by decide
theorem nsq_1_5_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 14, 15} := by
  rw [nsq_1_5_12_14_15_val]
  decide

/-- `factSum {1, 5, 12, 13} = 6706022521`, which is not a square. -/
theorem nsq_1_5_12_13_val : factSum {1, 5, 12, 13} = 6706022521 := by decide
theorem nsq_1_5_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 13} := by
  rw [nsq_1_5_12_13_val]
  decide

/-- `factSum {1, 5, 12, 13, 15} = 1314380390521`, which is not a square. -/
theorem nsq_1_5_12_13_15_val : factSum {1, 5, 12, 13, 15} = 1314380390521 := by decide
theorem nsq_1_5_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 13, 15} := by
  rw [nsq_1_5_12_13_15_val]
  decide

/-- `factSum {1, 5, 12, 13, 14} = 93884313721`, which is not a square. -/
theorem nsq_1_5_12_13_14_val : factSum {1, 5, 12, 13, 14} = 93884313721 := by decide
theorem nsq_1_5_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 13, 14} := by
  rw [nsq_1_5_12_13_14_val]
  decide

/-- `factSum {1, 5, 12, 13, 14, 15} = 1401558681721`, which is not a square. -/
theorem nsq_1_5_12_13_14_15_val : factSum {1, 5, 12, 13, 14, 15} = 1401558681721 := by decide
theorem nsq_1_5_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 12, 13, 14, 15} := by
  rw [nsq_1_5_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 11, 12} = 518918521`, which is not a square. -/
theorem nsq_1_5_11_12_val : factSum {1, 5, 11, 12} = 518918521 := by decide
theorem nsq_1_5_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12} := by
  rw [nsq_1_5_11_12_val]
  decide

/-- `factSum {1, 5, 11, 12, 15} = 1308193286521`, which is not a square. -/
theorem nsq_1_5_11_12_15_val : factSum {1, 5, 11, 12, 15} = 1308193286521 := by decide
theorem nsq_1_5_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 15} := by
  rw [nsq_1_5_11_12_15_val]
  decide

/-- `factSum {1, 5, 11, 12, 14} = 87697209721`, which is not a square. -/
theorem nsq_1_5_11_12_14_val : factSum {1, 5, 11, 12, 14} = 87697209721 := by decide
theorem nsq_1_5_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 14} := by
  rw [nsq_1_5_11_12_14_val]
  decide

/-- `factSum {1, 5, 11, 12, 14, 15} = 1395371577721`, which is not a square. -/
theorem nsq_1_5_11_12_14_15_val : factSum {1, 5, 11, 12, 14, 15} = 1395371577721 := by decide
theorem nsq_1_5_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 14, 15} := by
  rw [nsq_1_5_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 11, 12, 13} = 6745939321`, which is not a square. -/
theorem nsq_1_5_11_12_13_val : factSum {1, 5, 11, 12, 13} = 6745939321 := by decide
theorem nsq_1_5_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 13} := by
  rw [nsq_1_5_11_12_13_val]
  decide

/-- `factSum {1, 5, 11, 12, 13, 15} = 1314420307321`, which is not a square. -/
theorem nsq_1_5_11_12_13_15_val : factSum {1, 5, 11, 12, 13, 15} = 1314420307321 := by decide
theorem nsq_1_5_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 13, 15} := by
  rw [nsq_1_5_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 11, 12, 13, 14} = 93924230521`, which is not a square. -/
theorem nsq_1_5_11_12_13_14_val : factSum {1, 5, 11, 12, 13, 14} = 93924230521 := by decide
theorem nsq_1_5_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 13, 14} := by
  rw [nsq_1_5_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 11, 12, 13, 14, 15} = 1401598598521`, which is not a square. -/
theorem nsq_1_5_11_12_13_14_15_val : factSum {1, 5, 11, 12, 13, 14, 15} = 1401598598521 := by decide
theorem nsq_1_5_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 9, 12} = 479364601`, which is not a square. -/
theorem nsq_1_5_9_12_val : factSum {1, 5, 9, 12} = 479364601 := by decide
theorem nsq_1_5_9_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12} := by
  rw [nsq_1_5_9_12_val]
  decide

/-- `factSum {1, 5, 9, 12, 15} = 1308153732601`, which is not a square. -/
theorem nsq_1_5_9_12_15_val : factSum {1, 5, 9, 12, 15} = 1308153732601 := by decide
theorem nsq_1_5_9_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 15} := by
  rw [nsq_1_5_9_12_15_val]
  decide

/-- `factSum {1, 5, 9, 12, 14} = 87657655801`, which is not a square. -/
theorem nsq_1_5_9_12_14_val : factSum {1, 5, 9, 12, 14} = 87657655801 := by decide
theorem nsq_1_5_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 14} := by
  rw [nsq_1_5_9_12_14_val]
  decide

/-- `factSum {1, 5, 9, 12, 14, 15} = 1395332023801`, which is not a square. -/
theorem nsq_1_5_9_12_14_15_val : factSum {1, 5, 9, 12, 14, 15} = 1395332023801 := by decide
theorem nsq_1_5_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 14, 15} := by
  rw [nsq_1_5_9_12_14_15_val]
  decide

/-- `factSum {1, 5, 9, 12, 13} = 6706385401`, which is not a square. -/
theorem nsq_1_5_9_12_13_val : factSum {1, 5, 9, 12, 13} = 6706385401 := by decide
theorem nsq_1_5_9_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 13} := by
  rw [nsq_1_5_9_12_13_val]
  decide

/-- `factSum {1, 5, 9, 12, 13, 15} = 1314380753401`, which is not a square. -/
theorem nsq_1_5_9_12_13_15_val : factSum {1, 5, 9, 12, 13, 15} = 1314380753401 := by decide
theorem nsq_1_5_9_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 13, 15} := by
  rw [nsq_1_5_9_12_13_15_val]
  decide

/-- `factSum {1, 5, 9, 12, 13, 14} = 93884676601`, which is not a square. -/
theorem nsq_1_5_9_12_13_14_val : factSum {1, 5, 9, 12, 13, 14} = 93884676601 := by decide
theorem nsq_1_5_9_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 13, 14} := by
  rw [nsq_1_5_9_12_13_14_val]
  decide

/-- `factSum {1, 5, 9, 12, 13, 14, 15} = 1401559044601`, which is not a square. -/
theorem nsq_1_5_9_12_13_14_15_val : factSum {1, 5, 9, 12, 13, 14, 15} = 1401559044601 := by decide
theorem nsq_1_5_9_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 12, 13, 14, 15} := by
  rw [nsq_1_5_9_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 9, 11} = 40279801`, which is not a square. -/
theorem nsq_1_5_9_11_val : factSum {1, 5, 9, 11} = 40279801 := by decide
theorem nsq_1_5_9_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11} := by
  rw [nsq_1_5_9_11_val]
  decide

/-- `factSum {1, 5, 9, 11, 15} = 1307714647801`, which is not a square. -/
theorem nsq_1_5_9_11_15_val : factSum {1, 5, 9, 11, 15} = 1307714647801 := by decide
theorem nsq_1_5_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 15} := by
  rw [nsq_1_5_9_11_15_val]
  decide

/-- `factSum {1, 5, 9, 11, 14} = 87218571001`, which is not a square. -/
theorem nsq_1_5_9_11_14_val : factSum {1, 5, 9, 11, 14} = 87218571001 := by decide
theorem nsq_1_5_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 14} := by
  rw [nsq_1_5_9_11_14_val]
  decide

/-- `factSum {1, 5, 9, 11, 14, 15} = 1394892939001`, which is not a square. -/
theorem nsq_1_5_9_11_14_15_val : factSum {1, 5, 9, 11, 14, 15} = 1394892939001 := by decide
theorem nsq_1_5_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 14, 15} := by
  rw [nsq_1_5_9_11_14_15_val]
  decide

/-- `factSum {1, 5, 9, 11, 13} = 6267300601`, which is not a square. -/
theorem nsq_1_5_9_11_13_val : factSum {1, 5, 9, 11, 13} = 6267300601 := by decide
theorem nsq_1_5_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 13} := by
  rw [nsq_1_5_9_11_13_val]
  decide

/-- `factSum {1, 5, 9, 11, 13, 15} = 1313941668601`, which is not a square. -/
theorem nsq_1_5_9_11_13_15_val : factSum {1, 5, 9, 11, 13, 15} = 1313941668601 := by decide
theorem nsq_1_5_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 13, 15} := by
  rw [nsq_1_5_9_11_13_15_val]
  decide

/-- `factSum {1, 5, 9, 11, 13, 14} = 93445591801`, which is not a square. -/
theorem nsq_1_5_9_11_13_14_val : factSum {1, 5, 9, 11, 13, 14} = 93445591801 := by decide
theorem nsq_1_5_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 13, 14} := by
  rw [nsq_1_5_9_11_13_14_val]
  decide

/-- `factSum {1, 5, 9, 11, 13, 14, 15} = 1401119959801`, which is not a square. -/
theorem nsq_1_5_9_11_13_14_15_val : factSum {1, 5, 9, 11, 13, 14, 15} = 1401119959801 := by decide
theorem nsq_1_5_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 11, 13, 14, 15} := by
  rw [nsq_1_5_9_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 9, 10, 11} = 43908601`, which is not a square. -/
theorem nsq_1_5_9_10_11_val : factSum {1, 5, 9, 10, 11} = 43908601 := by decide
theorem nsq_1_5_9_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11} := by
  rw [nsq_1_5_9_10_11_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 15} = 1307718276601`, which is not a square. -/
theorem nsq_1_5_9_10_11_15_val : factSum {1, 5, 9, 10, 11, 15} = 1307718276601 := by decide
theorem nsq_1_5_9_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 15} := by
  rw [nsq_1_5_9_10_11_15_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 14} = 87222199801`, which is not a square. -/
theorem nsq_1_5_9_10_11_14_val : factSum {1, 5, 9, 10, 11, 14} = 87222199801 := by decide
theorem nsq_1_5_9_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 14} := by
  rw [nsq_1_5_9_10_11_14_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 14, 15} = 1394896567801`, which is not a square. -/
theorem nsq_1_5_9_10_11_14_15_val : factSum {1, 5, 9, 10, 11, 14, 15} = 1394896567801 := by decide
theorem nsq_1_5_9_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 14, 15} := by
  rw [nsq_1_5_9_10_11_14_15_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 13} = 6270929401`, which is not a square. -/
theorem nsq_1_5_9_10_11_13_val : factSum {1, 5, 9, 10, 11, 13} = 6270929401 := by decide
theorem nsq_1_5_9_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 13} := by
  rw [nsq_1_5_9_10_11_13_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 13, 15} = 1313945297401`, which is not a square. -/
theorem nsq_1_5_9_10_11_13_15_val : factSum {1, 5, 9, 10, 11, 13, 15} = 1313945297401 := by decide
theorem nsq_1_5_9_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 13, 15} := by
  rw [nsq_1_5_9_10_11_13_15_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 13, 14} = 93449220601`, which is not a square. -/
theorem nsq_1_5_9_10_11_13_14_val : factSum {1, 5, 9, 10, 11, 13, 14} = 93449220601 := by decide
theorem nsq_1_5_9_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 13, 14} := by
  rw [nsq_1_5_9_10_11_13_14_val]
  decide

/-- `factSum {1, 5, 9, 10, 11, 13, 14, 15} = 1401123588601`, which is not a square. -/
theorem nsq_1_5_9_10_11_13_14_15_val : factSum {1, 5, 9, 10, 11, 13, 14, 15} = 1401123588601 := by decide
theorem nsq_1_5_9_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 9, 10, 11, 13, 14, 15} := by
  rw [nsq_1_5_9_10_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 12} = 479042041`, which is not a square. -/
theorem nsq_1_5_8_12_val : factSum {1, 5, 8, 12} = 479042041 := by decide
theorem nsq_1_5_8_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12} := by
  rw [nsq_1_5_8_12_val]
  decide

/-- `factSum {1, 5, 8, 12, 15} = 1308153410041`, which is not a square. -/
theorem nsq_1_5_8_12_15_val : factSum {1, 5, 8, 12, 15} = 1308153410041 := by decide
theorem nsq_1_5_8_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 15} := by
  rw [nsq_1_5_8_12_15_val]
  decide

/-- `factSum {1, 5, 8, 12, 14} = 87657333241`, which is not a square. -/
theorem nsq_1_5_8_12_14_val : factSum {1, 5, 8, 12, 14} = 87657333241 := by decide
theorem nsq_1_5_8_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 14} := by
  rw [nsq_1_5_8_12_14_val]
  decide

/-- `factSum {1, 5, 8, 12, 14, 15} = 1395331701241`, which is not a square. -/
theorem nsq_1_5_8_12_14_15_val : factSum {1, 5, 8, 12, 14, 15} = 1395331701241 := by decide
theorem nsq_1_5_8_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 14, 15} := by
  rw [nsq_1_5_8_12_14_15_val]
  decide

/-- `factSum {1, 5, 8, 12, 13} = 6706062841`, which is not a square. -/
theorem nsq_1_5_8_12_13_val : factSum {1, 5, 8, 12, 13} = 6706062841 := by decide
theorem nsq_1_5_8_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 13} := by
  rw [nsq_1_5_8_12_13_val]
  decide

/-- `factSum {1, 5, 8, 12, 13, 15} = 1314380430841`, which is not a square. -/
theorem nsq_1_5_8_12_13_15_val : factSum {1, 5, 8, 12, 13, 15} = 1314380430841 := by decide
theorem nsq_1_5_8_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 13, 15} := by
  rw [nsq_1_5_8_12_13_15_val]
  decide

/-- `factSum {1, 5, 8, 12, 13, 14} = 93884354041`, which is not a square. -/
theorem nsq_1_5_8_12_13_14_val : factSum {1, 5, 8, 12, 13, 14} = 93884354041 := by decide
theorem nsq_1_5_8_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 13, 14} := by
  rw [nsq_1_5_8_12_13_14_val]
  decide

/-- `factSum {1, 5, 8, 12, 13, 14, 15} = 1401558722041`, which is not a square. -/
theorem nsq_1_5_8_12_13_14_15_val : factSum {1, 5, 8, 12, 13, 14, 15} = 1401558722041 := by decide
theorem nsq_1_5_8_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 12, 13, 14, 15} := by
  rw [nsq_1_5_8_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 11} = 39957241`, which is not a square. -/
theorem nsq_1_5_8_11_val : factSum {1, 5, 8, 11} = 39957241 := by decide
theorem nsq_1_5_8_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11} := by
  rw [nsq_1_5_8_11_val]
  decide

/-- `factSum {1, 5, 8, 11, 15} = 1307714325241`, which is not a square. -/
theorem nsq_1_5_8_11_15_val : factSum {1, 5, 8, 11, 15} = 1307714325241 := by decide
theorem nsq_1_5_8_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 15} := by
  rw [nsq_1_5_8_11_15_val]
  decide

/-- `factSum {1, 5, 8, 11, 14} = 87218248441`, which is not a square. -/
theorem nsq_1_5_8_11_14_val : factSum {1, 5, 8, 11, 14} = 87218248441 := by decide
theorem nsq_1_5_8_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 14} := by
  rw [nsq_1_5_8_11_14_val]
  decide

/-- `factSum {1, 5, 8, 11, 14, 15} = 1394892616441`, which is not a square. -/
theorem nsq_1_5_8_11_14_15_val : factSum {1, 5, 8, 11, 14, 15} = 1394892616441 := by decide
theorem nsq_1_5_8_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 14, 15} := by
  rw [nsq_1_5_8_11_14_15_val]
  decide

/-- `factSum {1, 5, 8, 11, 13} = 6266978041`, which is not a square. -/
theorem nsq_1_5_8_11_13_val : factSum {1, 5, 8, 11, 13} = 6266978041 := by decide
theorem nsq_1_5_8_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 13} := by
  rw [nsq_1_5_8_11_13_val]
  decide

/-- `factSum {1, 5, 8, 11, 13, 15} = 1313941346041`, which is not a square. -/
theorem nsq_1_5_8_11_13_15_val : factSum {1, 5, 8, 11, 13, 15} = 1313941346041 := by decide
theorem nsq_1_5_8_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 13, 15} := by
  rw [nsq_1_5_8_11_13_15_val]
  decide

/-- `factSum {1, 5, 8, 11, 13, 14} = 93445269241`, which is not a square. -/
theorem nsq_1_5_8_11_13_14_val : factSum {1, 5, 8, 11, 13, 14} = 93445269241 := by decide
theorem nsq_1_5_8_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 13, 14} := by
  rw [nsq_1_5_8_11_13_14_val]
  decide

/-- `factSum {1, 5, 8, 11, 13, 14, 15} = 1401119637241`, which is not a square. -/
theorem nsq_1_5_8_11_13_14_15_val : factSum {1, 5, 8, 11, 13, 14, 15} = 1401119637241 := by decide
theorem nsq_1_5_8_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 11, 13, 14, 15} := by
  rw [nsq_1_5_8_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 10} = 3669241`, which is not a square. -/
theorem nsq_1_5_8_10_val : factSum {1, 5, 8, 10} = 3669241 := by decide
theorem nsq_1_5_8_10 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10} := by
  rw [nsq_1_5_8_10_val]
  decide

/-- `factSum {1, 5, 8, 10, 15} = 1307678037241`, which is not a square. -/
theorem nsq_1_5_8_10_15_val : factSum {1, 5, 8, 10, 15} = 1307678037241 := by decide
theorem nsq_1_5_8_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 15} := by
  rw [nsq_1_5_8_10_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 14} = 87181960441`, which is not a square. -/
theorem nsq_1_5_8_10_14_val : factSum {1, 5, 8, 10, 14} = 87181960441 := by decide
theorem nsq_1_5_8_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 14} := by
  rw [nsq_1_5_8_10_14_val]
  decide

/-- `factSum {1, 5, 8, 10, 14, 15} = 1394856328441`, which is not a square. -/
theorem nsq_1_5_8_10_14_15_val : factSum {1, 5, 8, 10, 14, 15} = 1394856328441 := by decide
theorem nsq_1_5_8_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 14, 15} := by
  rw [nsq_1_5_8_10_14_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 13} = 6230690041`, which is not a square. -/
theorem nsq_1_5_8_10_13_val : factSum {1, 5, 8, 10, 13} = 6230690041 := by decide
theorem nsq_1_5_8_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 13} := by
  rw [nsq_1_5_8_10_13_val]
  decide

/-- `factSum {1, 5, 8, 10, 13, 15} = 1313905058041`, which is not a square. -/
theorem nsq_1_5_8_10_13_15_val : factSum {1, 5, 8, 10, 13, 15} = 1313905058041 := by decide
theorem nsq_1_5_8_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 13, 15} := by
  rw [nsq_1_5_8_10_13_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 13, 14} = 93408981241`, which is not a square. -/
theorem nsq_1_5_8_10_13_14_val : factSum {1, 5, 8, 10, 13, 14} = 93408981241 := by decide
theorem nsq_1_5_8_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 13, 14} := by
  rw [nsq_1_5_8_10_13_14_val]
  decide

/-- `factSum {1, 5, 8, 10, 13, 14, 15} = 1401083349241`, which is not a square. -/
theorem nsq_1_5_8_10_13_14_15_val : factSum {1, 5, 8, 10, 13, 14, 15} = 1401083349241 := by decide
theorem nsq_1_5_8_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 13, 14, 15} := by
  rw [nsq_1_5_8_10_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 12} = 482670841`, which is not a square. -/
theorem nsq_1_5_8_10_12_val : factSum {1, 5, 8, 10, 12} = 482670841 := by decide
theorem nsq_1_5_8_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12} := by
  rw [nsq_1_5_8_10_12_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 15} = 1308157038841`, which is not a square. -/
theorem nsq_1_5_8_10_12_15_val : factSum {1, 5, 8, 10, 12, 15} = 1308157038841 := by decide
theorem nsq_1_5_8_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 15} := by
  rw [nsq_1_5_8_10_12_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 14} = 87660962041`, which is not a square. -/
theorem nsq_1_5_8_10_12_14_val : factSum {1, 5, 8, 10, 12, 14} = 87660962041 := by decide
theorem nsq_1_5_8_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 14} := by
  rw [nsq_1_5_8_10_12_14_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 14, 15} = 1395335330041`, which is not a square. -/
theorem nsq_1_5_8_10_12_14_15_val : factSum {1, 5, 8, 10, 12, 14, 15} = 1395335330041 := by decide
theorem nsq_1_5_8_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 14, 15} := by
  rw [nsq_1_5_8_10_12_14_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 13} = 6709691641`, which is not a square. -/
theorem nsq_1_5_8_10_12_13_val : factSum {1, 5, 8, 10, 12, 13} = 6709691641 := by decide
theorem nsq_1_5_8_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 13} := by
  rw [nsq_1_5_8_10_12_13_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 13, 15} = 1314384059641`, which is not a square. -/
theorem nsq_1_5_8_10_12_13_15_val : factSum {1, 5, 8, 10, 12, 13, 15} = 1314384059641 := by decide
theorem nsq_1_5_8_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 13, 15} := by
  rw [nsq_1_5_8_10_12_13_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 13, 14} = 93887982841`, which is not a square. -/
theorem nsq_1_5_8_10_12_13_14_val : factSum {1, 5, 8, 10, 12, 13, 14} = 93887982841 := by decide
theorem nsq_1_5_8_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 13, 14} := by
  rw [nsq_1_5_8_10_12_13_14_val]
  decide

/-- `factSum {1, 5, 8, 10, 12, 13, 14, 15} = 1401562350841`, which is not a square. -/
theorem nsq_1_5_8_10_12_13_14_15_val : factSum {1, 5, 8, 10, 12, 13, 14, 15} = 1401562350841 := by decide
theorem nsq_1_5_8_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 12, 13, 14, 15} := by
  rw [nsq_1_5_8_10_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12} = 522587641`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_val : factSum {1, 5, 8, 10, 11, 12} = 522587641 := by decide
theorem nsq_1_5_8_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12} := by
  rw [nsq_1_5_8_10_11_12_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 15} = 1308196955641`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_15_val : factSum {1, 5, 8, 10, 11, 12, 15} = 1308196955641 := by decide
theorem nsq_1_5_8_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 15} := by
  rw [nsq_1_5_8_10_11_12_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 14} = 87700878841`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_14_val : factSum {1, 5, 8, 10, 11, 12, 14} = 87700878841 := by decide
theorem nsq_1_5_8_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 14} := by
  rw [nsq_1_5_8_10_11_12_14_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 14, 15} = 1395375246841`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_14_15_val : factSum {1, 5, 8, 10, 11, 12, 14, 15} = 1395375246841 := by decide
theorem nsq_1_5_8_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 14, 15} := by
  rw [nsq_1_5_8_10_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 13} = 6749608441`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_13_val : factSum {1, 5, 8, 10, 11, 12, 13} = 6749608441 := by decide
theorem nsq_1_5_8_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 13} := by
  rw [nsq_1_5_8_10_11_12_13_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 13, 15} = 1314423976441`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_13_15_val : factSum {1, 5, 8, 10, 11, 12, 13, 15} = 1314423976441 := by decide
theorem nsq_1_5_8_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 13, 15} := by
  rw [nsq_1_5_8_10_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 13, 14} = 93927899641`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_13_14_val : factSum {1, 5, 8, 10, 11, 12, 13, 14} = 93927899641 := by decide
theorem nsq_1_5_8_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 13, 14} := by
  rw [nsq_1_5_8_10_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 8, 10, 11, 12, 13, 14, 15} = 1401602267641`, which is not a square. -/
theorem nsq_1_5_8_10_11_12_13_14_15_val : factSum {1, 5, 8, 10, 11, 12, 13, 14, 15} = 1401602267641 := by decide
theorem nsq_1_5_8_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_8_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12} = 483033721`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_val : factSum {1, 5, 8, 9, 10, 12} = 483033721 := by decide
theorem nsq_1_5_8_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12} := by
  rw [nsq_1_5_8_9_10_12_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 15} = 1308157401721`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_15_val : factSum {1, 5, 8, 9, 10, 12, 15} = 1308157401721 := by decide
theorem nsq_1_5_8_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 15} := by
  rw [nsq_1_5_8_9_10_12_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 14} = 87661324921`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_14_val : factSum {1, 5, 8, 9, 10, 12, 14} = 87661324921 := by decide
theorem nsq_1_5_8_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 14} := by
  rw [nsq_1_5_8_9_10_12_14_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 14, 15} = 1395335692921`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_14_15_val : factSum {1, 5, 8, 9, 10, 12, 14, 15} = 1395335692921 := by decide
theorem nsq_1_5_8_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 14, 15} := by
  rw [nsq_1_5_8_9_10_12_14_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 13} = 6710054521`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_13_val : factSum {1, 5, 8, 9, 10, 12, 13} = 6710054521 := by decide
theorem nsq_1_5_8_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 13} := by
  rw [nsq_1_5_8_9_10_12_13_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 13, 15} = 1314384422521`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_13_15_val : factSum {1, 5, 8, 9, 10, 12, 13, 15} = 1314384422521 := by decide
theorem nsq_1_5_8_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 13, 15} := by
  rw [nsq_1_5_8_9_10_12_13_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 13, 14} = 93888345721`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_13_14_val : factSum {1, 5, 8, 9, 10, 12, 13, 14} = 93888345721 := by decide
theorem nsq_1_5_8_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 13, 14} := by
  rw [nsq_1_5_8_9_10_12_13_14_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 12, 13, 14, 15} = 1401562713721`, which is not a square. -/
theorem nsq_1_5_8_9_10_12_13_14_15_val : factSum {1, 5, 8, 9, 10, 12, 13, 14, 15} = 1401562713721 := by decide
theorem nsq_1_5_8_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_1_5_8_9_10_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11} = 43948921`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_val : factSum {1, 5, 8, 9, 10, 11} = 43948921 := by decide
theorem nsq_1_5_8_9_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11} := by
  rw [nsq_1_5_8_9_10_11_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 15} = 1307718316921`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_15_val : factSum {1, 5, 8, 9, 10, 11, 15} = 1307718316921 := by decide
theorem nsq_1_5_8_9_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 15} := by
  rw [nsq_1_5_8_9_10_11_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 14} = 87222240121`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_14_val : factSum {1, 5, 8, 9, 10, 11, 14} = 87222240121 := by decide
theorem nsq_1_5_8_9_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 14} := by
  rw [nsq_1_5_8_9_10_11_14_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 14, 15} = 1394896608121`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_14_15_val : factSum {1, 5, 8, 9, 10, 11, 14, 15} = 1394896608121 := by decide
theorem nsq_1_5_8_9_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 14, 15} := by
  rw [nsq_1_5_8_9_10_11_14_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 13} = 6270969721`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_13_val : factSum {1, 5, 8, 9, 10, 11, 13} = 6270969721 := by decide
theorem nsq_1_5_8_9_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 13} := by
  rw [nsq_1_5_8_9_10_11_13_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 13, 15} = 1313945337721`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_13_15_val : factSum {1, 5, 8, 9, 10, 11, 13, 15} = 1313945337721 := by decide
theorem nsq_1_5_8_9_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 13, 15} := by
  rw [nsq_1_5_8_9_10_11_13_15_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 13, 14} = 93449260921`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_13_14_val : factSum {1, 5, 8, 9, 10, 11, 13, 14} = 93449260921 := by decide
theorem nsq_1_5_8_9_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 13, 14} := by
  rw [nsq_1_5_8_9_10_11_13_14_val]
  decide

/-- `factSum {1, 5, 8, 9, 10, 11, 13, 14, 15} = 1401123628921`, which is not a square. -/
theorem nsq_1_5_8_9_10_11_13_14_15_val : factSum {1, 5, 8, 9, 10, 11, 13, 14, 15} = 1401123628921 := by decide
theorem nsq_1_5_8_9_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 8, 9, 10, 11, 13, 14, 15} := by
  rw [nsq_1_5_8_9_10_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 12} = 479369641`, which is not a square. -/
theorem nsq_1_5_7_9_12_val : factSum {1, 5, 7, 9, 12} = 479369641 := by decide
theorem nsq_1_5_7_9_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12} := by
  rw [nsq_1_5_7_9_12_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 15} = 1308153737641`, which is not a square. -/
theorem nsq_1_5_7_9_12_15_val : factSum {1, 5, 7, 9, 12, 15} = 1308153737641 := by decide
theorem nsq_1_5_7_9_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 15} := by
  rw [nsq_1_5_7_9_12_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 14} = 87657660841`, which is not a square. -/
theorem nsq_1_5_7_9_12_14_val : factSum {1, 5, 7, 9, 12, 14} = 87657660841 := by decide
theorem nsq_1_5_7_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 14} := by
  rw [nsq_1_5_7_9_12_14_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 14, 15} = 1395332028841`, which is not a square. -/
theorem nsq_1_5_7_9_12_14_15_val : factSum {1, 5, 7, 9, 12, 14, 15} = 1395332028841 := by decide
theorem nsq_1_5_7_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 14, 15} := by
  rw [nsq_1_5_7_9_12_14_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 13} = 6706390441`, which is not a square. -/
theorem nsq_1_5_7_9_12_13_val : factSum {1, 5, 7, 9, 12, 13} = 6706390441 := by decide
theorem nsq_1_5_7_9_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 13} := by
  rw [nsq_1_5_7_9_12_13_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 13, 15} = 1314380758441`, which is not a square. -/
theorem nsq_1_5_7_9_12_13_15_val : factSum {1, 5, 7, 9, 12, 13, 15} = 1314380758441 := by decide
theorem nsq_1_5_7_9_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 13, 15} := by
  rw [nsq_1_5_7_9_12_13_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 13, 14} = 93884681641`, which is not a square. -/
theorem nsq_1_5_7_9_12_13_14_val : factSum {1, 5, 7, 9, 12, 13, 14} = 93884681641 := by decide
theorem nsq_1_5_7_9_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 13, 14} := by
  rw [nsq_1_5_7_9_12_13_14_val]
  decide

/-- `factSum {1, 5, 7, 9, 12, 13, 14, 15} = 1401559049641`, which is not a square. -/
theorem nsq_1_5_7_9_12_13_14_15_val : factSum {1, 5, 7, 9, 12, 13, 14, 15} = 1401559049641 := by decide
theorem nsq_1_5_7_9_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 12, 13, 14, 15} := by
  rw [nsq_1_5_7_9_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 11} = 40284841`, which is not a square. -/
theorem nsq_1_5_7_9_11_val : factSum {1, 5, 7, 9, 11} = 40284841 := by decide
theorem nsq_1_5_7_9_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11} := by
  rw [nsq_1_5_7_9_11_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 15} = 1307714652841`, which is not a square. -/
theorem nsq_1_5_7_9_11_15_val : factSum {1, 5, 7, 9, 11, 15} = 1307714652841 := by decide
theorem nsq_1_5_7_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 15} := by
  rw [nsq_1_5_7_9_11_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 14} = 87218576041`, which is not a square. -/
theorem nsq_1_5_7_9_11_14_val : factSum {1, 5, 7, 9, 11, 14} = 87218576041 := by decide
theorem nsq_1_5_7_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 14} := by
  rw [nsq_1_5_7_9_11_14_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 14, 15} = 1394892944041`, which is not a square. -/
theorem nsq_1_5_7_9_11_14_15_val : factSum {1, 5, 7, 9, 11, 14, 15} = 1394892944041 := by decide
theorem nsq_1_5_7_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 14, 15} := by
  rw [nsq_1_5_7_9_11_14_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 13} = 6267305641`, which is not a square. -/
theorem nsq_1_5_7_9_11_13_val : factSum {1, 5, 7, 9, 11, 13} = 6267305641 := by decide
theorem nsq_1_5_7_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 13} := by
  rw [nsq_1_5_7_9_11_13_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 13, 15} = 1313941673641`, which is not a square. -/
theorem nsq_1_5_7_9_11_13_15_val : factSum {1, 5, 7, 9, 11, 13, 15} = 1313941673641 := by decide
theorem nsq_1_5_7_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 13, 15} := by
  rw [nsq_1_5_7_9_11_13_15_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 13, 14} = 93445596841`, which is not a square. -/
theorem nsq_1_5_7_9_11_13_14_val : factSum {1, 5, 7, 9, 11, 13, 14} = 93445596841 := by decide
theorem nsq_1_5_7_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 13, 14} := by
  rw [nsq_1_5_7_9_11_13_14_val]
  decide

/-- `factSum {1, 5, 7, 9, 11, 13, 14, 15} = 1401119964841`, which is not a square. -/
theorem nsq_1_5_7_9_11_13_14_15_val : factSum {1, 5, 7, 9, 11, 13, 14, 15} = 1401119964841 := by decide
theorem nsq_1_5_7_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 7, 9, 11, 13, 14, 15} := by
  rw [nsq_1_5_7_9_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 15} = 1307674368841`, which is not a square. -/
theorem nsq_1_5_6_15_val : factSum {1, 5, 6, 15} = 1307674368841 := by decide
theorem nsq_1_5_6_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 15} := by
  rw [nsq_1_5_6_15_val]
  decide

/-- `factSum {1, 5, 6, 14} = 87178292041`, which is not a square. -/
theorem nsq_1_5_6_14_val : factSum {1, 5, 6, 14} = 87178292041 := by decide
theorem nsq_1_5_6_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 14} := by
  rw [nsq_1_5_6_14_val]
  decide

/-- `factSum {1, 5, 6, 14, 15} = 1394852660041`, which is not a square. -/
theorem nsq_1_5_6_14_15_val : factSum {1, 5, 6, 14, 15} = 1394852660041 := by decide
theorem nsq_1_5_6_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 14, 15} := by
  rw [nsq_1_5_6_14_15_val]
  decide

/-- `factSum {1, 5, 6, 13} = 6227021641`, which is not a square. -/
theorem nsq_1_5_6_13_val : factSum {1, 5, 6, 13} = 6227021641 := by decide
theorem nsq_1_5_6_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 13} := by
  rw [nsq_1_5_6_13_val]
  decide

/-- `factSum {1, 5, 6, 13, 15} = 1313901389641`, which is not a square. -/
theorem nsq_1_5_6_13_15_val : factSum {1, 5, 6, 13, 15} = 1313901389641 := by decide
theorem nsq_1_5_6_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 13, 15} := by
  rw [nsq_1_5_6_13_15_val]
  decide

/-- `factSum {1, 5, 6, 13, 14} = 93405312841`, which is not a square. -/
theorem nsq_1_5_6_13_14_val : factSum {1, 5, 6, 13, 14} = 93405312841 := by decide
theorem nsq_1_5_6_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 13, 14} := by
  rw [nsq_1_5_6_13_14_val]
  decide

/-- `factSum {1, 5, 6, 13, 14, 15} = 1401079680841`, which is not a square. -/
theorem nsq_1_5_6_13_14_15_val : factSum {1, 5, 6, 13, 14, 15} = 1401079680841 := by decide
theorem nsq_1_5_6_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 13, 14, 15} := by
  rw [nsq_1_5_6_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 11} = 39917641`, which is not a square. -/
theorem nsq_1_5_6_11_val : factSum {1, 5, 6, 11} = 39917641 := by decide
theorem nsq_1_5_6_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11} := by
  rw [nsq_1_5_6_11_val]
  decide

/-- `factSum {1, 5, 6, 11, 15} = 1307714285641`, which is not a square. -/
theorem nsq_1_5_6_11_15_val : factSum {1, 5, 6, 11, 15} = 1307714285641 := by decide
theorem nsq_1_5_6_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 15} := by
  rw [nsq_1_5_6_11_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 14} = 87218208841`, which is not a square. -/
theorem nsq_1_5_6_11_14_val : factSum {1, 5, 6, 11, 14} = 87218208841 := by decide
theorem nsq_1_5_6_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 14} := by
  rw [nsq_1_5_6_11_14_val]
  decide

/-- `factSum {1, 5, 6, 11, 14, 15} = 1394892576841`, which is not a square. -/
theorem nsq_1_5_6_11_14_15_val : factSum {1, 5, 6, 11, 14, 15} = 1394892576841 := by decide
theorem nsq_1_5_6_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 14, 15} := by
  rw [nsq_1_5_6_11_14_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 13} = 6266938441`, which is not a square. -/
theorem nsq_1_5_6_11_13_val : factSum {1, 5, 6, 11, 13} = 6266938441 := by decide
theorem nsq_1_5_6_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 13} := by
  rw [nsq_1_5_6_11_13_val]
  decide

/-- `factSum {1, 5, 6, 11, 13, 15} = 1313941306441`, which is not a square. -/
theorem nsq_1_5_6_11_13_15_val : factSum {1, 5, 6, 11, 13, 15} = 1313941306441 := by decide
theorem nsq_1_5_6_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 13, 15} := by
  rw [nsq_1_5_6_11_13_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 13, 14} = 93445229641`, which is not a square. -/
theorem nsq_1_5_6_11_13_14_val : factSum {1, 5, 6, 11, 13, 14} = 93445229641 := by decide
theorem nsq_1_5_6_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 13, 14} := by
  rw [nsq_1_5_6_11_13_14_val]
  decide

/-- `factSum {1, 5, 6, 11, 13, 14, 15} = 1401119597641`, which is not a square. -/
theorem nsq_1_5_6_11_13_14_15_val : factSum {1, 5, 6, 11, 13, 14, 15} = 1401119597641 := by decide
theorem nsq_1_5_6_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 13, 14, 15} := by
  rw [nsq_1_5_6_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 12} = 518919241`, which is not a square. -/
theorem nsq_1_5_6_11_12_val : factSum {1, 5, 6, 11, 12} = 518919241 := by decide
theorem nsq_1_5_6_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12} := by
  rw [nsq_1_5_6_11_12_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 15} = 1308193287241`, which is not a square. -/
theorem nsq_1_5_6_11_12_15_val : factSum {1, 5, 6, 11, 12, 15} = 1308193287241 := by decide
theorem nsq_1_5_6_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 15} := by
  rw [nsq_1_5_6_11_12_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 14} = 87697210441`, which is not a square. -/
theorem nsq_1_5_6_11_12_14_val : factSum {1, 5, 6, 11, 12, 14} = 87697210441 := by decide
theorem nsq_1_5_6_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 14} := by
  rw [nsq_1_5_6_11_12_14_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 14, 15} = 1395371578441`, which is not a square. -/
theorem nsq_1_5_6_11_12_14_15_val : factSum {1, 5, 6, 11, 12, 14, 15} = 1395371578441 := by decide
theorem nsq_1_5_6_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 14, 15} := by
  rw [nsq_1_5_6_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 13} = 6745940041`, which is not a square. -/
theorem nsq_1_5_6_11_12_13_val : factSum {1, 5, 6, 11, 12, 13} = 6745940041 := by decide
theorem nsq_1_5_6_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 13} := by
  rw [nsq_1_5_6_11_12_13_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 13, 15} = 1314420308041`, which is not a square. -/
theorem nsq_1_5_6_11_12_13_15_val : factSum {1, 5, 6, 11, 12, 13, 15} = 1314420308041 := by decide
theorem nsq_1_5_6_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 13, 15} := by
  rw [nsq_1_5_6_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 13, 14} = 93924231241`, which is not a square. -/
theorem nsq_1_5_6_11_12_13_14_val : factSum {1, 5, 6, 11, 12, 13, 14} = 93924231241 := by decide
theorem nsq_1_5_6_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 13, 14} := by
  rw [nsq_1_5_6_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 11, 12, 13, 14, 15} = 1401598599241`, which is not a square. -/
theorem nsq_1_5_6_11_12_13_14_15_val : factSum {1, 5, 6, 11, 12, 13, 14, 15} = 1401598599241 := by decide
theorem nsq_1_5_6_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 12} = 482631241`, which is not a square. -/
theorem nsq_1_5_6_10_12_val : factSum {1, 5, 6, 10, 12} = 482631241 := by decide
theorem nsq_1_5_6_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12} := by
  rw [nsq_1_5_6_10_12_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 15} = 1308156999241`, which is not a square. -/
theorem nsq_1_5_6_10_12_15_val : factSum {1, 5, 6, 10, 12, 15} = 1308156999241 := by decide
theorem nsq_1_5_6_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 15} := by
  rw [nsq_1_5_6_10_12_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 14} = 87660922441`, which is not a square. -/
theorem nsq_1_5_6_10_12_14_val : factSum {1, 5, 6, 10, 12, 14} = 87660922441 := by decide
theorem nsq_1_5_6_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 14} := by
  rw [nsq_1_5_6_10_12_14_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 14, 15} = 1395335290441`, which is not a square. -/
theorem nsq_1_5_6_10_12_14_15_val : factSum {1, 5, 6, 10, 12, 14, 15} = 1395335290441 := by decide
theorem nsq_1_5_6_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 14, 15} := by
  rw [nsq_1_5_6_10_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 13} = 6709652041`, which is not a square. -/
theorem nsq_1_5_6_10_12_13_val : factSum {1, 5, 6, 10, 12, 13} = 6709652041 := by decide
theorem nsq_1_5_6_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 13} := by
  rw [nsq_1_5_6_10_12_13_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 13, 15} = 1314384020041`, which is not a square. -/
theorem nsq_1_5_6_10_12_13_15_val : factSum {1, 5, 6, 10, 12, 13, 15} = 1314384020041 := by decide
theorem nsq_1_5_6_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 13, 15} := by
  rw [nsq_1_5_6_10_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 13, 14} = 93887943241`, which is not a square. -/
theorem nsq_1_5_6_10_12_13_14_val : factSum {1, 5, 6, 10, 12, 13, 14} = 93887943241 := by decide
theorem nsq_1_5_6_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 13, 14} := by
  rw [nsq_1_5_6_10_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 10, 12, 13, 14, 15} = 1401562311241`, which is not a square. -/
theorem nsq_1_5_6_10_12_13_14_15_val : factSum {1, 5, 6, 10, 12, 13, 14, 15} = 1401562311241 := by decide
theorem nsq_1_5_6_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_10_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 11} = 43546441`, which is not a square. -/
theorem nsq_1_5_6_10_11_val : factSum {1, 5, 6, 10, 11} = 43546441 := by decide
theorem nsq_1_5_6_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11} := by
  rw [nsq_1_5_6_10_11_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 15} = 1307717914441`, which is not a square. -/
theorem nsq_1_5_6_10_11_15_val : factSum {1, 5, 6, 10, 11, 15} = 1307717914441 := by decide
theorem nsq_1_5_6_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 15} := by
  rw [nsq_1_5_6_10_11_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 14} = 87221837641`, which is not a square. -/
theorem nsq_1_5_6_10_11_14_val : factSum {1, 5, 6, 10, 11, 14} = 87221837641 := by decide
theorem nsq_1_5_6_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 14} := by
  rw [nsq_1_5_6_10_11_14_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 14, 15} = 1394896205641`, which is not a square. -/
theorem nsq_1_5_6_10_11_14_15_val : factSum {1, 5, 6, 10, 11, 14, 15} = 1394896205641 := by decide
theorem nsq_1_5_6_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 14, 15} := by
  rw [nsq_1_5_6_10_11_14_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 13} = 6270567241`, which is not a square. -/
theorem nsq_1_5_6_10_11_13_val : factSum {1, 5, 6, 10, 11, 13} = 6270567241 := by decide
theorem nsq_1_5_6_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 13} := by
  rw [nsq_1_5_6_10_11_13_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 13, 15} = 1313944935241`, which is not a square. -/
theorem nsq_1_5_6_10_11_13_15_val : factSum {1, 5, 6, 10, 11, 13, 15} = 1313944935241 := by decide
theorem nsq_1_5_6_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 13, 15} := by
  rw [nsq_1_5_6_10_11_13_15_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 13, 14} = 93448858441`, which is not a square. -/
theorem nsq_1_5_6_10_11_13_14_val : factSum {1, 5, 6, 10, 11, 13, 14} = 93448858441 := by decide
theorem nsq_1_5_6_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 13, 14} := by
  rw [nsq_1_5_6_10_11_13_14_val]
  decide

/-- `factSum {1, 5, 6, 10, 11, 13, 14, 15} = 1401123226441`, which is not a square. -/
theorem nsq_1_5_6_10_11_13_14_15_val : factSum {1, 5, 6, 10, 11, 13, 14, 15} = 1401123226441 := by decide
theorem nsq_1_5_6_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 10, 11, 13, 14, 15} := by
  rw [nsq_1_5_6_10_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10} = 3992521`, which is not a square. -/
theorem nsq_1_5_6_9_10_val : factSum {1, 5, 6, 9, 10} = 3992521 := by decide
theorem nsq_1_5_6_9_10 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10} := by
  rw [nsq_1_5_6_9_10_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 15} = 1307678360521`, which is not a square. -/
theorem nsq_1_5_6_9_10_15_val : factSum {1, 5, 6, 9, 10, 15} = 1307678360521 := by decide
theorem nsq_1_5_6_9_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 15} := by
  rw [nsq_1_5_6_9_10_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 14} = 87182283721`, which is not a square. -/
theorem nsq_1_5_6_9_10_14_val : factSum {1, 5, 6, 9, 10, 14} = 87182283721 := by decide
theorem nsq_1_5_6_9_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 14} := by
  rw [nsq_1_5_6_9_10_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 14, 15} = 1394856651721`, which is not a square. -/
theorem nsq_1_5_6_9_10_14_15_val : factSum {1, 5, 6, 9, 10, 14, 15} = 1394856651721 := by decide
theorem nsq_1_5_6_9_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 14, 15} := by
  rw [nsq_1_5_6_9_10_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 13} = 6231013321`, which is not a square. -/
theorem nsq_1_5_6_9_10_13_val : factSum {1, 5, 6, 9, 10, 13} = 6231013321 := by decide
theorem nsq_1_5_6_9_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 13} := by
  rw [nsq_1_5_6_9_10_13_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 13, 15} = 1313905381321`, which is not a square. -/
theorem nsq_1_5_6_9_10_13_15_val : factSum {1, 5, 6, 9, 10, 13, 15} = 1313905381321 := by decide
theorem nsq_1_5_6_9_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 13, 15} := by
  rw [nsq_1_5_6_9_10_13_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 13, 14} = 93409304521`, which is not a square. -/
theorem nsq_1_5_6_9_10_13_14_val : factSum {1, 5, 6, 9, 10, 13, 14} = 93409304521 := by decide
theorem nsq_1_5_6_9_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 13, 14} := by
  rw [nsq_1_5_6_9_10_13_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 13, 14, 15} = 1401083672521`, which is not a square. -/
theorem nsq_1_5_6_9_10_13_14_15_val : factSum {1, 5, 6, 9, 10, 13, 14, 15} = 1401083672521 := by decide
theorem nsq_1_5_6_9_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 13, 14, 15} := by
  rw [nsq_1_5_6_9_10_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12} = 482994121`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_val : factSum {1, 5, 6, 9, 10, 12} = 482994121 := by decide
theorem nsq_1_5_6_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12} := by
  rw [nsq_1_5_6_9_10_12_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 15} = 1308157362121`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_15_val : factSum {1, 5, 6, 9, 10, 12, 15} = 1308157362121 := by decide
theorem nsq_1_5_6_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 15} := by
  rw [nsq_1_5_6_9_10_12_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 14} = 87661285321`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_14_val : factSum {1, 5, 6, 9, 10, 12, 14} = 87661285321 := by decide
theorem nsq_1_5_6_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 14} := by
  rw [nsq_1_5_6_9_10_12_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 14, 15} = 1395335653321`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_14_15_val : factSum {1, 5, 6, 9, 10, 12, 14, 15} = 1395335653321 := by decide
theorem nsq_1_5_6_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 14, 15} := by
  rw [nsq_1_5_6_9_10_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 13} = 6710014921`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_13_val : factSum {1, 5, 6, 9, 10, 12, 13} = 6710014921 := by decide
theorem nsq_1_5_6_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 13} := by
  rw [nsq_1_5_6_9_10_12_13_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 13, 15} = 1314384382921`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_13_15_val : factSum {1, 5, 6, 9, 10, 12, 13, 15} = 1314384382921 := by decide
theorem nsq_1_5_6_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 13, 15} := by
  rw [nsq_1_5_6_9_10_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 13, 14} = 93888306121`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_13_14_val : factSum {1, 5, 6, 9, 10, 12, 13, 14} = 93888306121 := by decide
theorem nsq_1_5_6_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 13, 14} := by
  rw [nsq_1_5_6_9_10_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 12, 13, 14, 15} = 1401562674121`, which is not a square. -/
theorem nsq_1_5_6_9_10_12_13_14_15_val : factSum {1, 5, 6, 9, 10, 12, 13, 14, 15} = 1401562674121 := by decide
theorem nsq_1_5_6_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_9_10_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11} = 43909321`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_val : factSum {1, 5, 6, 9, 10, 11} = 43909321 := by decide
theorem nsq_1_5_6_9_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11} := by
  rw [nsq_1_5_6_9_10_11_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 15} = 1307718277321`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_15_val : factSum {1, 5, 6, 9, 10, 11, 15} = 1307718277321 := by decide
theorem nsq_1_5_6_9_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 15} := by
  rw [nsq_1_5_6_9_10_11_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 14} = 87222200521`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_14_val : factSum {1, 5, 6, 9, 10, 11, 14} = 87222200521 := by decide
theorem nsq_1_5_6_9_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 14} := by
  rw [nsq_1_5_6_9_10_11_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 14, 15} = 1394896568521`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_14_15_val : factSum {1, 5, 6, 9, 10, 11, 14, 15} = 1394896568521 := by decide
theorem nsq_1_5_6_9_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 14, 15} := by
  rw [nsq_1_5_6_9_10_11_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 13} = 6270930121`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_13_val : factSum {1, 5, 6, 9, 10, 11, 13} = 6270930121 := by decide
theorem nsq_1_5_6_9_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 13} := by
  rw [nsq_1_5_6_9_10_11_13_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 13, 15} = 1313945298121`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_13_15_val : factSum {1, 5, 6, 9, 10, 11, 13, 15} = 1313945298121 := by decide
theorem nsq_1_5_6_9_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 13, 15} := by
  rw [nsq_1_5_6_9_10_11_13_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 13, 14} = 93449221321`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_13_14_val : factSum {1, 5, 6, 9, 10, 11, 13, 14} = 93449221321 := by decide
theorem nsq_1_5_6_9_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 13, 14} := by
  rw [nsq_1_5_6_9_10_11_13_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 13, 14, 15} = 1401123589321`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_13_14_15_val : factSum {1, 5, 6, 9, 10, 11, 13, 14, 15} = 1401123589321 := by decide
theorem nsq_1_5_6_9_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 13, 14, 15} := by
  rw [nsq_1_5_6_9_10_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12} = 522910921`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_val : factSum {1, 5, 6, 9, 10, 11, 12} = 522910921 := by decide
theorem nsq_1_5_6_9_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12} := by
  rw [nsq_1_5_6_9_10_11_12_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 15} = 1308197278921`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_15_val : factSum {1, 5, 6, 9, 10, 11, 12, 15} = 1308197278921 := by decide
theorem nsq_1_5_6_9_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 15} := by
  rw [nsq_1_5_6_9_10_11_12_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 14} = 87701202121`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_14_val : factSum {1, 5, 6, 9, 10, 11, 12, 14} = 87701202121 := by decide
theorem nsq_1_5_6_9_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 14} := by
  rw [nsq_1_5_6_9_10_11_12_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 14, 15} = 1395375570121`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_14_15_val : factSum {1, 5, 6, 9, 10, 11, 12, 14, 15} = 1395375570121 := by decide
theorem nsq_1_5_6_9_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 14, 15} := by
  rw [nsq_1_5_6_9_10_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 13} = 6749931721`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_13_val : factSum {1, 5, 6, 9, 10, 11, 12, 13} = 6749931721 := by decide
theorem nsq_1_5_6_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 13} := by
  rw [nsq_1_5_6_9_10_11_12_13_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 13, 15} = 1314424299721`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_13_15_val : factSum {1, 5, 6, 9, 10, 11, 12, 13, 15} = 1314424299721 := by decide
theorem nsq_1_5_6_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_1_5_6_9_10_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 13, 14} = 93928222921`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_13_14_val : factSum {1, 5, 6, 9, 10, 11, 12, 13, 14} = 93928222921 := by decide
theorem nsq_1_5_6_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_1_5_6_9_10_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 9, 10, 11, 12, 13, 14, 15} = 1401602590921`, which is not a square. -/
theorem nsq_1_5_6_9_10_11_12_13_14_15_val : factSum {1, 5, 6, 9, 10, 11, 12, 13, 14, 15} = 1401602590921 := by decide
theorem nsq_1_5_6_9_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 9, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_9_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10} = 3669961`, which is not a square. -/
theorem nsq_1_5_6_8_10_val : factSum {1, 5, 6, 8, 10} = 3669961 := by decide
theorem nsq_1_5_6_8_10 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10} := by
  rw [nsq_1_5_6_8_10_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 15} = 1307678037961`, which is not a square. -/
theorem nsq_1_5_6_8_10_15_val : factSum {1, 5, 6, 8, 10, 15} = 1307678037961 := by decide
theorem nsq_1_5_6_8_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 15} := by
  rw [nsq_1_5_6_8_10_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 14} = 87181961161`, which is not a square. -/
theorem nsq_1_5_6_8_10_14_val : factSum {1, 5, 6, 8, 10, 14} = 87181961161 := by decide
theorem nsq_1_5_6_8_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 14} := by
  rw [nsq_1_5_6_8_10_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 14, 15} = 1394856329161`, which is not a square. -/
theorem nsq_1_5_6_8_10_14_15_val : factSum {1, 5, 6, 8, 10, 14, 15} = 1394856329161 := by decide
theorem nsq_1_5_6_8_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 14, 15} := by
  rw [nsq_1_5_6_8_10_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 13} = 6230690761`, which is not a square. -/
theorem nsq_1_5_6_8_10_13_val : factSum {1, 5, 6, 8, 10, 13} = 6230690761 := by decide
theorem nsq_1_5_6_8_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 13} := by
  rw [nsq_1_5_6_8_10_13_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 13, 15} = 1313905058761`, which is not a square. -/
theorem nsq_1_5_6_8_10_13_15_val : factSum {1, 5, 6, 8, 10, 13, 15} = 1313905058761 := by decide
theorem nsq_1_5_6_8_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 13, 15} := by
  rw [nsq_1_5_6_8_10_13_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 13, 14} = 93408981961`, which is not a square. -/
theorem nsq_1_5_6_8_10_13_14_val : factSum {1, 5, 6, 8, 10, 13, 14} = 93408981961 := by decide
theorem nsq_1_5_6_8_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 13, 14} := by
  rw [nsq_1_5_6_8_10_13_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 13, 14, 15} = 1401083349961`, which is not a square. -/
theorem nsq_1_5_6_8_10_13_14_15_val : factSum {1, 5, 6, 8, 10, 13, 14, 15} = 1401083349961 := by decide
theorem nsq_1_5_6_8_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 13, 14, 15} := by
  rw [nsq_1_5_6_8_10_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11} = 43586761`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_val : factSum {1, 5, 6, 8, 10, 11} = 43586761 := by decide
theorem nsq_1_5_6_8_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11} := by
  rw [nsq_1_5_6_8_10_11_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 15} = 1307717954761`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_15_val : factSum {1, 5, 6, 8, 10, 11, 15} = 1307717954761 := by decide
theorem nsq_1_5_6_8_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 15} := by
  rw [nsq_1_5_6_8_10_11_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 14} = 87221877961`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_14_val : factSum {1, 5, 6, 8, 10, 11, 14} = 87221877961 := by decide
theorem nsq_1_5_6_8_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 14} := by
  rw [nsq_1_5_6_8_10_11_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 14, 15} = 1394896245961`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_14_15_val : factSum {1, 5, 6, 8, 10, 11, 14, 15} = 1394896245961 := by decide
theorem nsq_1_5_6_8_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 14, 15} := by
  rw [nsq_1_5_6_8_10_11_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 13} = 6270607561`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_13_val : factSum {1, 5, 6, 8, 10, 11, 13} = 6270607561 := by decide
theorem nsq_1_5_6_8_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 13} := by
  rw [nsq_1_5_6_8_10_11_13_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 13, 15} = 1313944975561`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_13_15_val : factSum {1, 5, 6, 8, 10, 11, 13, 15} = 1313944975561 := by decide
theorem nsq_1_5_6_8_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 13, 15} := by
  rw [nsq_1_5_6_8_10_11_13_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 13, 14} = 93448898761`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_13_14_val : factSum {1, 5, 6, 8, 10, 11, 13, 14} = 93448898761 := by decide
theorem nsq_1_5_6_8_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 13, 14} := by
  rw [nsq_1_5_6_8_10_11_13_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 13, 14, 15} = 1401123266761`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_13_14_15_val : factSum {1, 5, 6, 8, 10, 11, 13, 14, 15} = 1401123266761 := by decide
theorem nsq_1_5_6_8_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 13, 14, 15} := by
  rw [nsq_1_5_6_8_10_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12} = 522588361`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_val : factSum {1, 5, 6, 8, 10, 11, 12} = 522588361 := by decide
theorem nsq_1_5_6_8_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12} := by
  rw [nsq_1_5_6_8_10_11_12_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 15} = 1308196956361`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_15_val : factSum {1, 5, 6, 8, 10, 11, 12, 15} = 1308196956361 := by decide
theorem nsq_1_5_6_8_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 15} := by
  rw [nsq_1_5_6_8_10_11_12_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 14} = 87700879561`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_14_val : factSum {1, 5, 6, 8, 10, 11, 12, 14} = 87700879561 := by decide
theorem nsq_1_5_6_8_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 14} := by
  rw [nsq_1_5_6_8_10_11_12_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 14, 15} = 1395375247561`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_14_15_val : factSum {1, 5, 6, 8, 10, 11, 12, 14, 15} = 1395375247561 := by decide
theorem nsq_1_5_6_8_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 14, 15} := by
  rw [nsq_1_5_6_8_10_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 13} = 6749609161`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_13_val : factSum {1, 5, 6, 8, 10, 11, 12, 13} = 6749609161 := by decide
theorem nsq_1_5_6_8_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 13} := by
  rw [nsq_1_5_6_8_10_11_12_13_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 13, 15} = 1314423977161`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_13_15_val : factSum {1, 5, 6, 8, 10, 11, 12, 13, 15} = 1314423977161 := by decide
theorem nsq_1_5_6_8_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 13, 15} := by
  rw [nsq_1_5_6_8_10_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 13, 14} = 93927900361`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_13_14_val : factSum {1, 5, 6, 8, 10, 11, 12, 13, 14} = 93927900361 := by decide
theorem nsq_1_5_6_8_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 13, 14} := by
  rw [nsq_1_5_6_8_10_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 10, 11, 12, 13, 14, 15} = 1401602268361`, which is not a square. -/
theorem nsq_1_5_6_8_10_11_12_13_14_15_val : factSum {1, 5, 6, 8, 10, 11, 12, 13, 14, 15} = 1401602268361 := by decide
theorem nsq_1_5_6_8_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_8_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9} = 404041`, which is not a square. -/
theorem nsq_1_5_6_8_9_val : factSum {1, 5, 6, 8, 9} = 404041 := by decide
theorem nsq_1_5_6_8_9 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9} := by
  rw [nsq_1_5_6_8_9_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 15} = 1307674772041`, which is not a square. -/
theorem nsq_1_5_6_8_9_15_val : factSum {1, 5, 6, 8, 9, 15} = 1307674772041 := by decide
theorem nsq_1_5_6_8_9_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 15} := by
  rw [nsq_1_5_6_8_9_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 14} = 87178695241`, which is not a square. -/
theorem nsq_1_5_6_8_9_14_val : factSum {1, 5, 6, 8, 9, 14} = 87178695241 := by decide
theorem nsq_1_5_6_8_9_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 14} := by
  rw [nsq_1_5_6_8_9_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 14, 15} = 1394853063241`, which is not a square. -/
theorem nsq_1_5_6_8_9_14_15_val : factSum {1, 5, 6, 8, 9, 14, 15} = 1394853063241 := by decide
theorem nsq_1_5_6_8_9_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 14, 15} := by
  rw [nsq_1_5_6_8_9_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 13} = 6227424841`, which is not a square. -/
theorem nsq_1_5_6_8_9_13_val : factSum {1, 5, 6, 8, 9, 13} = 6227424841 := by decide
theorem nsq_1_5_6_8_9_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 13} := by
  rw [nsq_1_5_6_8_9_13_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 13, 15} = 1313901792841`, which is not a square. -/
theorem nsq_1_5_6_8_9_13_15_val : factSum {1, 5, 6, 8, 9, 13, 15} = 1313901792841 := by decide
theorem nsq_1_5_6_8_9_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 13, 15} := by
  rw [nsq_1_5_6_8_9_13_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 13, 14} = 93405716041`, which is not a square. -/
theorem nsq_1_5_6_8_9_13_14_val : factSum {1, 5, 6, 8, 9, 13, 14} = 93405716041 := by decide
theorem nsq_1_5_6_8_9_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 13, 14} := by
  rw [nsq_1_5_6_8_9_13_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 13, 14, 15} = 1401080084041`, which is not a square. -/
theorem nsq_1_5_6_8_9_13_14_15_val : factSum {1, 5, 6, 8, 9, 13, 14, 15} = 1401080084041 := by decide
theorem nsq_1_5_6_8_9_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 13, 14, 15} := by
  rw [nsq_1_5_6_8_9_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12} = 479405641`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_val : factSum {1, 5, 6, 8, 9, 12} = 479405641 := by decide
theorem nsq_1_5_6_8_9_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12} := by
  rw [nsq_1_5_6_8_9_12_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 15} = 1308153773641`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_15_val : factSum {1, 5, 6, 8, 9, 12, 15} = 1308153773641 := by decide
theorem nsq_1_5_6_8_9_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 15} := by
  rw [nsq_1_5_6_8_9_12_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 14} = 87657696841`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_14_val : factSum {1, 5, 6, 8, 9, 12, 14} = 87657696841 := by decide
theorem nsq_1_5_6_8_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 14} := by
  rw [nsq_1_5_6_8_9_12_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 14, 15} = 1395332064841`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_14_15_val : factSum {1, 5, 6, 8, 9, 12, 14, 15} = 1395332064841 := by decide
theorem nsq_1_5_6_8_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 14, 15} := by
  rw [nsq_1_5_6_8_9_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 13} = 6706426441`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_13_val : factSum {1, 5, 6, 8, 9, 12, 13} = 6706426441 := by decide
theorem nsq_1_5_6_8_9_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 13} := by
  rw [nsq_1_5_6_8_9_12_13_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 13, 15} = 1314380794441`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_13_15_val : factSum {1, 5, 6, 8, 9, 12, 13, 15} = 1314380794441 := by decide
theorem nsq_1_5_6_8_9_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 13, 15} := by
  rw [nsq_1_5_6_8_9_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 13, 14} = 93884717641`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_13_14_val : factSum {1, 5, 6, 8, 9, 12, 13, 14} = 93884717641 := by decide
theorem nsq_1_5_6_8_9_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 13, 14} := by
  rw [nsq_1_5_6_8_9_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 12, 13, 14, 15} = 1401559085641`, which is not a square. -/
theorem nsq_1_5_6_8_9_12_13_14_15_val : factSum {1, 5, 6, 8, 9, 12, 13, 14, 15} = 1401559085641 := by decide
theorem nsq_1_5_6_8_9_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_8_9_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12} = 519322441`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_val : factSum {1, 5, 6, 8, 9, 11, 12} = 519322441 := by decide
theorem nsq_1_5_6_8_9_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12} := by
  rw [nsq_1_5_6_8_9_11_12_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 15} = 1308193690441`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_15_val : factSum {1, 5, 6, 8, 9, 11, 12, 15} = 1308193690441 := by decide
theorem nsq_1_5_6_8_9_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 15} := by
  rw [nsq_1_5_6_8_9_11_12_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 14} = 87697613641`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_14_val : factSum {1, 5, 6, 8, 9, 11, 12, 14} = 87697613641 := by decide
theorem nsq_1_5_6_8_9_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 14} := by
  rw [nsq_1_5_6_8_9_11_12_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 14, 15} = 1395371981641`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_14_15_val : factSum {1, 5, 6, 8, 9, 11, 12, 14, 15} = 1395371981641 := by decide
theorem nsq_1_5_6_8_9_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 14, 15} := by
  rw [nsq_1_5_6_8_9_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 13} = 6746343241`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_13_val : factSum {1, 5, 6, 8, 9, 11, 12, 13} = 6746343241 := by decide
theorem nsq_1_5_6_8_9_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 13} := by
  rw [nsq_1_5_6_8_9_11_12_13_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 13, 15} = 1314420711241`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_13_15_val : factSum {1, 5, 6, 8, 9, 11, 12, 13, 15} = 1314420711241 := by decide
theorem nsq_1_5_6_8_9_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 13, 15} := by
  rw [nsq_1_5_6_8_9_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 13, 14} = 93924634441`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_13_14_val : factSum {1, 5, 6, 8, 9, 11, 12, 13, 14} = 93924634441 := by decide
theorem nsq_1_5_6_8_9_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 13, 14} := by
  rw [nsq_1_5_6_8_9_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 8, 9, 11, 12, 13, 14, 15} = 1401599002441`, which is not a square. -/
theorem nsq_1_5_6_8_9_11_12_13_14_15_val : factSum {1, 5, 6, 8, 9, 11, 12, 13, 14, 15} = 1401599002441 := by decide
theorem nsq_1_5_6_8_9_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 8, 9, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_8_9_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8} = 46201`, which is not a square. -/
theorem nsq_1_5_6_7_8_val : factSum {1, 5, 6, 7, 8} = 46201 := by decide
theorem nsq_1_5_6_7_8 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8} := by
  rw [nsq_1_5_6_7_8_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 15} = 1307674414201`, which is not a square. -/
theorem nsq_1_5_6_7_8_15_val : factSum {1, 5, 6, 7, 8, 15} = 1307674414201 := by decide
theorem nsq_1_5_6_7_8_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 15} := by
  rw [nsq_1_5_6_7_8_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 14} = 87178337401`, which is not a square. -/
theorem nsq_1_5_6_7_8_14_val : factSum {1, 5, 6, 7, 8, 14} = 87178337401 := by decide
theorem nsq_1_5_6_7_8_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 14} := by
  rw [nsq_1_5_6_7_8_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 14, 15} = 1394852705401`, which is not a square. -/
theorem nsq_1_5_6_7_8_14_15_val : factSum {1, 5, 6, 7, 8, 14, 15} = 1394852705401 := by decide
theorem nsq_1_5_6_7_8_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 14, 15} := by
  rw [nsq_1_5_6_7_8_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 13} = 6227067001`, which is not a square. -/
theorem nsq_1_5_6_7_8_13_val : factSum {1, 5, 6, 7, 8, 13} = 6227067001 := by decide
theorem nsq_1_5_6_7_8_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 13} := by
  rw [nsq_1_5_6_7_8_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 13, 15} = 1313901435001`, which is not a square. -/
theorem nsq_1_5_6_7_8_13_15_val : factSum {1, 5, 6, 7, 8, 13, 15} = 1313901435001 := by decide
theorem nsq_1_5_6_7_8_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 13, 15} := by
  rw [nsq_1_5_6_7_8_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 13, 14} = 93405358201`, which is not a square. -/
theorem nsq_1_5_6_7_8_13_14_val : factSum {1, 5, 6, 7, 8, 13, 14} = 93405358201 := by decide
theorem nsq_1_5_6_7_8_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 13, 14} := by
  rw [nsq_1_5_6_7_8_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 13, 14, 15} = 1401079726201`, which is not a square. -/
theorem nsq_1_5_6_7_8_13_14_15_val : factSum {1, 5, 6, 7, 8, 13, 14, 15} = 1401079726201 := by decide
theorem nsq_1_5_6_7_8_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11} = 39963001`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_val : factSum {1, 5, 6, 7, 8, 11} = 39963001 := by decide
theorem nsq_1_5_6_7_8_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11} := by
  rw [nsq_1_5_6_7_8_11_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 15} = 1307714331001`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_15_val : factSum {1, 5, 6, 7, 8, 11, 15} = 1307714331001 := by decide
theorem nsq_1_5_6_7_8_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 15} := by
  rw [nsq_1_5_6_7_8_11_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 14} = 87218254201`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_14_val : factSum {1, 5, 6, 7, 8, 11, 14} = 87218254201 := by decide
theorem nsq_1_5_6_7_8_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 14} := by
  rw [nsq_1_5_6_7_8_11_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 14, 15} = 1394892622201`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_14_15_val : factSum {1, 5, 6, 7, 8, 11, 14, 15} = 1394892622201 := by decide
theorem nsq_1_5_6_7_8_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 14, 15} := by
  rw [nsq_1_5_6_7_8_11_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 13} = 6266983801`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_13_val : factSum {1, 5, 6, 7, 8, 11, 13} = 6266983801 := by decide
theorem nsq_1_5_6_7_8_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 13} := by
  rw [nsq_1_5_6_7_8_11_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 13, 15} = 1313941351801`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_13_15_val : factSum {1, 5, 6, 7, 8, 11, 13, 15} = 1313941351801 := by decide
theorem nsq_1_5_6_7_8_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 13, 15} := by
  rw [nsq_1_5_6_7_8_11_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 13, 14} = 93445275001`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_13_14_val : factSum {1, 5, 6, 7, 8, 11, 13, 14} = 93445275001 := by decide
theorem nsq_1_5_6_7_8_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 13, 14} := by
  rw [nsq_1_5_6_7_8_11_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 13, 14, 15} = 1401119643001`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_13_14_15_val : factSum {1, 5, 6, 7, 8, 11, 13, 14, 15} = 1401119643001 := by decide
theorem nsq_1_5_6_7_8_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12} = 518964601`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_val : factSum {1, 5, 6, 7, 8, 11, 12} = 518964601 := by decide
theorem nsq_1_5_6_7_8_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12} := by
  rw [nsq_1_5_6_7_8_11_12_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 15} = 1308193332601`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_15_val : factSum {1, 5, 6, 7, 8, 11, 12, 15} = 1308193332601 := by decide
theorem nsq_1_5_6_7_8_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 15} := by
  rw [nsq_1_5_6_7_8_11_12_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 14} = 87697255801`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_14_val : factSum {1, 5, 6, 7, 8, 11, 12, 14} = 87697255801 := by decide
theorem nsq_1_5_6_7_8_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 14} := by
  rw [nsq_1_5_6_7_8_11_12_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 14, 15} = 1395371623801`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_14_15_val : factSum {1, 5, 6, 7, 8, 11, 12, 14, 15} = 1395371623801 := by decide
theorem nsq_1_5_6_7_8_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 14, 15} := by
  rw [nsq_1_5_6_7_8_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 13} = 6745985401`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_13_val : factSum {1, 5, 6, 7, 8, 11, 12, 13} = 6745985401 := by decide
theorem nsq_1_5_6_7_8_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 13} := by
  rw [nsq_1_5_6_7_8_11_12_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 13, 15} = 1314420353401`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_13_15_val : factSum {1, 5, 6, 7, 8, 11, 12, 13, 15} = 1314420353401 := by decide
theorem nsq_1_5_6_7_8_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 13, 15} := by
  rw [nsq_1_5_6_7_8_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 13, 14} = 93924276601`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_13_14_val : factSum {1, 5, 6, 7, 8, 11, 12, 13, 14} = 93924276601 := by decide
theorem nsq_1_5_6_7_8_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 13, 14} := by
  rw [nsq_1_5_6_7_8_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 11, 12, 13, 14, 15} = 1401598644601`, which is not a square. -/
theorem nsq_1_5_6_7_8_11_12_13_14_15_val : factSum {1, 5, 6, 7, 8, 11, 12, 13, 14, 15} = 1401598644601 := by decide
theorem nsq_1_5_6_7_8_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_11_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12} = 482676601`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_val : factSum {1, 5, 6, 7, 8, 10, 12} = 482676601 := by decide
theorem nsq_1_5_6_7_8_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12} := by
  rw [nsq_1_5_6_7_8_10_12_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 15} = 1308157044601`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_15_val : factSum {1, 5, 6, 7, 8, 10, 12, 15} = 1308157044601 := by decide
theorem nsq_1_5_6_7_8_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 15} := by
  rw [nsq_1_5_6_7_8_10_12_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 14} = 87660967801`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_14_val : factSum {1, 5, 6, 7, 8, 10, 12, 14} = 87660967801 := by decide
theorem nsq_1_5_6_7_8_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 14} := by
  rw [nsq_1_5_6_7_8_10_12_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 14, 15} = 1395335335801`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_14_15_val : factSum {1, 5, 6, 7, 8, 10, 12, 14, 15} = 1395335335801 := by decide
theorem nsq_1_5_6_7_8_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 14, 15} := by
  rw [nsq_1_5_6_7_8_10_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 13} = 6709697401`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_13_val : factSum {1, 5, 6, 7, 8, 10, 12, 13} = 6709697401 := by decide
theorem nsq_1_5_6_7_8_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 13} := by
  rw [nsq_1_5_6_7_8_10_12_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 13, 15} = 1314384065401`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_13_15_val : factSum {1, 5, 6, 7, 8, 10, 12, 13, 15} = 1314384065401 := by decide
theorem nsq_1_5_6_7_8_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 13, 15} := by
  rw [nsq_1_5_6_7_8_10_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 13, 14} = 93887988601`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_13_14_val : factSum {1, 5, 6, 7, 8, 10, 12, 13, 14} = 93887988601 := by decide
theorem nsq_1_5_6_7_8_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 13, 14} := by
  rw [nsq_1_5_6_7_8_10_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 10, 12, 13, 14, 15} = 1401562356601`, which is not a square. -/
theorem nsq_1_5_6_7_8_10_12_13_14_15_val : factSum {1, 5, 6, 7, 8, 10, 12, 13, 14, 15} = 1401562356601 := by decide
theorem nsq_1_5_6_7_8_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 10, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_10_12_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10} = 4037881`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_val : factSum {1, 5, 6, 7, 8, 9, 10} = 4037881 := by decide
theorem nsq_1_5_6_7_8_9_10 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10} := by
  rw [nsq_1_5_6_7_8_9_10_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 15} = 1307678405881`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 15} = 1307678405881 := by decide
theorem nsq_1_5_6_7_8_9_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 15} := by
  rw [nsq_1_5_6_7_8_9_10_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 14} = 87182329081`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_14_val : factSum {1, 5, 6, 7, 8, 9, 10, 14} = 87182329081 := by decide
theorem nsq_1_5_6_7_8_9_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 14} := by
  rw [nsq_1_5_6_7_8_9_10_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 14, 15} = 1394856697081`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_14_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 14, 15} = 1394856697081 := by decide
theorem nsq_1_5_6_7_8_9_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 14, 15} := by
  rw [nsq_1_5_6_7_8_9_10_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 13} = 6231058681`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_13_val : factSum {1, 5, 6, 7, 8, 9, 10, 13} = 6231058681 := by decide
theorem nsq_1_5_6_7_8_9_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 13} := by
  rw [nsq_1_5_6_7_8_9_10_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 13, 15} = 1313905426681`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_13_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 13, 15} = 1313905426681 := by decide
theorem nsq_1_5_6_7_8_9_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 13, 15} := by
  rw [nsq_1_5_6_7_8_9_10_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 13, 14} = 93409349881`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_13_14_val : factSum {1, 5, 6, 7, 8, 9, 10, 13, 14} = 93409349881 := by decide
theorem nsq_1_5_6_7_8_9_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 13, 14} := by
  rw [nsq_1_5_6_7_8_9_10_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 13, 14, 15} = 1401083717881`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_13_14_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 13, 14, 15} = 1401083717881 := by decide
theorem nsq_1_5_6_7_8_9_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_9_10_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11} = 43954681`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_val : factSum {1, 5, 6, 7, 8, 9, 10, 11} = 43954681 := by decide
theorem nsq_1_5_6_7_8_9_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11} := by
  rw [nsq_1_5_6_7_8_9_10_11_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 15} = 1307718322681`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 15} = 1307718322681 := by decide
theorem nsq_1_5_6_7_8_9_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 14} = 87222245881`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_14_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 14} = 87222245881 := by decide
theorem nsq_1_5_6_7_8_9_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 14} := by
  rw [nsq_1_5_6_7_8_9_10_11_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 14, 15} = 1394896613881`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_14_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 14, 15} = 1394896613881 := by decide
theorem nsq_1_5_6_7_8_9_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 14, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 13} = 6270975481`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_13_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 13} = 6270975481 := by decide
theorem nsq_1_5_6_7_8_9_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 13} := by
  rw [nsq_1_5_6_7_8_9_10_11_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 15} = 1313945343481`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_13_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 15} = 1313945343481 := by decide
theorem nsq_1_5_6_7_8_9_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 14} = 93449266681`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_13_14_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 14} = 93449266681 := by decide
theorem nsq_1_5_6_7_8_9_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 14} := by
  rw [nsq_1_5_6_7_8_9_10_11_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15} = 1401123634681`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_13_14_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15} = 1401123634681 := by decide
theorem nsq_1_5_6_7_8_9_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_13_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12} = 522956281`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12} = 522956281 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 15} = 1308197324281`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 15} = 1308197324281 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 14} = 87701247481`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_14_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 14} = 87701247481 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 14} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15} = 1395375615481`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_14_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15} = 1395375615481 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_14_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13} = 6749977081`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_13_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13} = 6749977081 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_13_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} = 1314424345081`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_13_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} = 1314424345081 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_13_15_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} = 93928268281`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_13_14_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} = 93928268281 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_13_14_val]
  decide

/-- `factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} = 1401602636281`, which is not a square. -/
theorem nsq_1_5_6_7_8_9_10_11_12_13_14_15_val : factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} = 1401602636281 := by decide
theorem nsq_1_5_6_7_8_9_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_5_6_7_8_9_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 4, 15} = 1307674368025`, which is not a square. -/
theorem nsq_1_4_15_val : factSum {1, 4, 15} = 1307674368025 := by decide
theorem nsq_1_4_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 15} := by
  rw [nsq_1_4_15_val]
  decide

/-- `factSum {1, 4, 14} = 87178291225`, which is not a square. -/
theorem nsq_1_4_14_val : factSum {1, 4, 14} = 87178291225 := by decide
theorem nsq_1_4_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 14} := by
  rw [nsq_1_4_14_val]
  decide

/-- `factSum {1, 4, 14, 15} = 1394852659225`, which is not a square. -/
theorem nsq_1_4_14_15_val : factSum {1, 4, 14, 15} = 1394852659225 := by decide
theorem nsq_1_4_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 14, 15} := by
  rw [nsq_1_4_14_15_val]
  decide

/-- `factSum {1, 4, 13} = 6227020825`, which is not a square. -/
theorem nsq_1_4_13_val : factSum {1, 4, 13} = 6227020825 := by decide
theorem nsq_1_4_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 13} := by
  rw [nsq_1_4_13_val]
  decide

/-- `factSum {1, 4, 13, 15} = 1313901388825`, which is not a square. -/
theorem nsq_1_4_13_15_val : factSum {1, 4, 13, 15} = 1313901388825 := by decide
theorem nsq_1_4_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 13, 15} := by
  rw [nsq_1_4_13_15_val]
  decide

/-- `factSum {1, 4, 13, 14} = 93405312025`, which is not a square. -/
theorem nsq_1_4_13_14_val : factSum {1, 4, 13, 14} = 93405312025 := by decide
theorem nsq_1_4_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 13, 14} := by
  rw [nsq_1_4_13_14_val]
  decide

/-- `factSum {1, 4, 13, 14, 15} = 1401079680025`, which is not a square. -/
theorem nsq_1_4_13_14_15_val : factSum {1, 4, 13, 14, 15} = 1401079680025 := by decide
theorem nsq_1_4_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 13, 14, 15} := by
  rw [nsq_1_4_13_14_15_val]
  decide

/-- `factSum {1, 4, 11} = 39916825`, which is not a square. -/
theorem nsq_1_4_11_val : factSum {1, 4, 11} = 39916825 := by decide
theorem nsq_1_4_11 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11} := by
  rw [nsq_1_4_11_val]
  decide

/-- `factSum {1, 4, 11, 15} = 1307714284825`, which is not a square. -/
theorem nsq_1_4_11_15_val : factSum {1, 4, 11, 15} = 1307714284825 := by decide
theorem nsq_1_4_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 15} := by
  rw [nsq_1_4_11_15_val]
  decide

/-- `factSum {1, 4, 11, 14} = 87218208025`, which is not a square. -/
theorem nsq_1_4_11_14_val : factSum {1, 4, 11, 14} = 87218208025 := by decide
theorem nsq_1_4_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 14} := by
  rw [nsq_1_4_11_14_val]
  decide

/-- `factSum {1, 4, 11, 14, 15} = 1394892576025`, which is not a square. -/
theorem nsq_1_4_11_14_15_val : factSum {1, 4, 11, 14, 15} = 1394892576025 := by decide
theorem nsq_1_4_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 14, 15} := by
  rw [nsq_1_4_11_14_15_val]
  decide

/-- `factSum {1, 4, 11, 13} = 6266937625`, which is not a square. -/
theorem nsq_1_4_11_13_val : factSum {1, 4, 11, 13} = 6266937625 := by decide
theorem nsq_1_4_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 13} := by
  rw [nsq_1_4_11_13_val]
  decide

/-- `factSum {1, 4, 11, 13, 15} = 1313941305625`, which is not a square. -/
theorem nsq_1_4_11_13_15_val : factSum {1, 4, 11, 13, 15} = 1313941305625 := by decide
theorem nsq_1_4_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 13, 15} := by
  rw [nsq_1_4_11_13_15_val]
  decide

/-- `factSum {1, 4, 11, 13, 14} = 93445228825`, which is not a square. -/
theorem nsq_1_4_11_13_14_val : factSum {1, 4, 11, 13, 14} = 93445228825 := by decide
theorem nsq_1_4_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 13, 14} := by
  rw [nsq_1_4_11_13_14_val]
  decide

/-- `factSum {1, 4, 11, 13, 14, 15} = 1401119596825`, which is not a square. -/
theorem nsq_1_4_11_13_14_15_val : factSum {1, 4, 11, 13, 14, 15} = 1401119596825 := by decide
theorem nsq_1_4_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 13, 14, 15} := by
  rw [nsq_1_4_11_13_14_15_val]
  decide

/-- `factSum {1, 4, 11, 12} = 518918425`, which is not a square. -/
theorem nsq_1_4_11_12_val : factSum {1, 4, 11, 12} = 518918425 := by decide
theorem nsq_1_4_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12} := by
  rw [nsq_1_4_11_12_val]
  decide

/-- `factSum {1, 4, 11, 12, 15} = 1308193286425`, which is not a square. -/
theorem nsq_1_4_11_12_15_val : factSum {1, 4, 11, 12, 15} = 1308193286425 := by decide
theorem nsq_1_4_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 15} := by
  rw [nsq_1_4_11_12_15_val]
  decide

/-- `factSum {1, 4, 11, 12, 14} = 87697209625`, which is not a square. -/
theorem nsq_1_4_11_12_14_val : factSum {1, 4, 11, 12, 14} = 87697209625 := by decide
theorem nsq_1_4_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 14} := by
  rw [nsq_1_4_11_12_14_val]
  decide

/-- `factSum {1, 4, 11, 12, 14, 15} = 1395371577625`, which is not a square. -/
theorem nsq_1_4_11_12_14_15_val : factSum {1, 4, 11, 12, 14, 15} = 1395371577625 := by decide
theorem nsq_1_4_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 14, 15} := by
  rw [nsq_1_4_11_12_14_15_val]
  decide

/-- `factSum {1, 4, 11, 12, 13} = 6745939225`, which is not a square. -/
theorem nsq_1_4_11_12_13_val : factSum {1, 4, 11, 12, 13} = 6745939225 := by decide
theorem nsq_1_4_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 13} := by
  rw [nsq_1_4_11_12_13_val]
  decide

/-- `factSum {1, 4, 11, 12, 13, 15} = 1314420307225`, which is not a square. -/
theorem nsq_1_4_11_12_13_15_val : factSum {1, 4, 11, 12, 13, 15} = 1314420307225 := by decide
theorem nsq_1_4_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 13, 15} := by
  rw [nsq_1_4_11_12_13_15_val]
  decide

/-- `factSum {1, 4, 11, 12, 13, 14} = 93924230425`, which is not a square. -/
theorem nsq_1_4_11_12_13_14_val : factSum {1, 4, 11, 12, 13, 14} = 93924230425 := by decide
theorem nsq_1_4_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 13, 14} := by
  rw [nsq_1_4_11_12_13_14_val]
  decide

/-- `factSum {1, 4, 11, 12, 13, 14, 15} = 1401598598425`, which is not a square. -/
theorem nsq_1_4_11_12_13_14_15_val : factSum {1, 4, 11, 12, 13, 14, 15} = 1401598598425 := by decide
theorem nsq_1_4_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 11, 12, 13, 14, 15} := by
  rw [nsq_1_4_11_12_13_14_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 15} = 1307674771225`, which is not a square. -/
theorem nsq_1_4_8_9_15_val : factSum {1, 4, 8, 9, 15} = 1307674771225 := by decide
theorem nsq_1_4_8_9_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 15} := by
  rw [nsq_1_4_8_9_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 14} = 87178694425`, which is not a square. -/
theorem nsq_1_4_8_9_14_val : factSum {1, 4, 8, 9, 14} = 87178694425 := by decide
theorem nsq_1_4_8_9_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 14} := by
  rw [nsq_1_4_8_9_14_val]
  decide

/-- `factSum {1, 4, 8, 9, 14, 15} = 1394853062425`, which is not a square. -/
theorem nsq_1_4_8_9_14_15_val : factSum {1, 4, 8, 9, 14, 15} = 1394853062425 := by decide
theorem nsq_1_4_8_9_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 14, 15} := by
  rw [nsq_1_4_8_9_14_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 13} = 6227424025`, which is not a square. -/
theorem nsq_1_4_8_9_13_val : factSum {1, 4, 8, 9, 13} = 6227424025 := by decide
theorem nsq_1_4_8_9_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 13} := by
  rw [nsq_1_4_8_9_13_val]
  decide

/-- `factSum {1, 4, 8, 9, 13, 15} = 1313901792025`, which is not a square. -/
theorem nsq_1_4_8_9_13_15_val : factSum {1, 4, 8, 9, 13, 15} = 1313901792025 := by decide
theorem nsq_1_4_8_9_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 13, 15} := by
  rw [nsq_1_4_8_9_13_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 13, 14} = 93405715225`, which is not a square. -/
theorem nsq_1_4_8_9_13_14_val : factSum {1, 4, 8, 9, 13, 14} = 93405715225 := by decide
theorem nsq_1_4_8_9_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 13, 14} := by
  rw [nsq_1_4_8_9_13_14_val]
  decide

/-- `factSum {1, 4, 8, 9, 13, 14, 15} = 1401080083225`, which is not a square. -/
theorem nsq_1_4_8_9_13_14_15_val : factSum {1, 4, 8, 9, 13, 14, 15} = 1401080083225 := by decide
theorem nsq_1_4_8_9_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 13, 14, 15} := by
  rw [nsq_1_4_8_9_13_14_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 12} = 479404825`, which is not a square. -/
theorem nsq_1_4_8_9_12_val : factSum {1, 4, 8, 9, 12} = 479404825 := by decide
theorem nsq_1_4_8_9_12 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12} := by
  rw [nsq_1_4_8_9_12_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 15} = 1308153772825`, which is not a square. -/
theorem nsq_1_4_8_9_12_15_val : factSum {1, 4, 8, 9, 12, 15} = 1308153772825 := by decide
theorem nsq_1_4_8_9_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 15} := by
  rw [nsq_1_4_8_9_12_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 14} = 87657696025`, which is not a square. -/
theorem nsq_1_4_8_9_12_14_val : factSum {1, 4, 8, 9, 12, 14} = 87657696025 := by decide
theorem nsq_1_4_8_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 14} := by
  rw [nsq_1_4_8_9_12_14_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 14, 15} = 1395332064025`, which is not a square. -/
theorem nsq_1_4_8_9_12_14_15_val : factSum {1, 4, 8, 9, 12, 14, 15} = 1395332064025 := by decide
theorem nsq_1_4_8_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 14, 15} := by
  rw [nsq_1_4_8_9_12_14_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 13} = 6706425625`, which is not a square. -/
theorem nsq_1_4_8_9_12_13_val : factSum {1, 4, 8, 9, 12, 13} = 6706425625 := by decide
theorem nsq_1_4_8_9_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 13} := by
  rw [nsq_1_4_8_9_12_13_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 13, 15} = 1314380793625`, which is not a square. -/
theorem nsq_1_4_8_9_12_13_15_val : factSum {1, 4, 8, 9, 12, 13, 15} = 1314380793625 := by decide
theorem nsq_1_4_8_9_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 13, 15} := by
  rw [nsq_1_4_8_9_12_13_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 13, 14} = 93884716825`, which is not a square. -/
theorem nsq_1_4_8_9_12_13_14_val : factSum {1, 4, 8, 9, 12, 13, 14} = 93884716825 := by decide
theorem nsq_1_4_8_9_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 13, 14} := by
  rw [nsq_1_4_8_9_12_13_14_val]
  decide

/-- `factSum {1, 4, 8, 9, 12, 13, 14, 15} = 1401559084825`, which is not a square. -/
theorem nsq_1_4_8_9_12_13_14_15_val : factSum {1, 4, 8, 9, 12, 13, 14, 15} = 1401559084825 := by decide
theorem nsq_1_4_8_9_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 12, 13, 14, 15} := by
  rw [nsq_1_4_8_9_12_13_14_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12} = 519321625`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_val : factSum {1, 4, 8, 9, 11, 12} = 519321625 := by decide
theorem nsq_1_4_8_9_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12} := by
  rw [nsq_1_4_8_9_11_12_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 15} = 1308193689625`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_15_val : factSum {1, 4, 8, 9, 11, 12, 15} = 1308193689625 := by decide
theorem nsq_1_4_8_9_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 15} := by
  rw [nsq_1_4_8_9_11_12_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 14} = 87697612825`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_14_val : factSum {1, 4, 8, 9, 11, 12, 14} = 87697612825 := by decide
theorem nsq_1_4_8_9_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 14} := by
  rw [nsq_1_4_8_9_11_12_14_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 14, 15} = 1395371980825`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_14_15_val : factSum {1, 4, 8, 9, 11, 12, 14, 15} = 1395371980825 := by decide
theorem nsq_1_4_8_9_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 14, 15} := by
  rw [nsq_1_4_8_9_11_12_14_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 13} = 6746342425`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_13_val : factSum {1, 4, 8, 9, 11, 12, 13} = 6746342425 := by decide
theorem nsq_1_4_8_9_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 13} := by
  rw [nsq_1_4_8_9_11_12_13_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 13, 15} = 1314420710425`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_13_15_val : factSum {1, 4, 8, 9, 11, 12, 13, 15} = 1314420710425 := by decide
theorem nsq_1_4_8_9_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 13, 15} := by
  rw [nsq_1_4_8_9_11_12_13_15_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 13, 14} = 93924633625`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_13_14_val : factSum {1, 4, 8, 9, 11, 12, 13, 14} = 93924633625 := by decide
theorem nsq_1_4_8_9_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 13, 14} := by
  rw [nsq_1_4_8_9_11_12_13_14_val]
  decide

/-- `factSum {1, 4, 8, 9, 11, 12, 13, 14, 15} = 1401599001625`, which is not a square. -/
theorem nsq_1_4_8_9_11_12_13_14_15_val : factSum {1, 4, 8, 9, 11, 12, 13, 14, 15} = 1401599001625 := by decide
theorem nsq_1_4_8_9_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 8, 9, 11, 12, 13, 14, 15} := by
  rw [nsq_1_4_8_9_11_12_13_14_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 15} = 1307674414225`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_15_val : factSum {1, 4, 5, 6, 7, 8, 15} = 1307674414225 := by decide
theorem nsq_1_4_5_6_7_8_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 15} := by
  rw [nsq_1_4_5_6_7_8_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 14} = 87178337425`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_14_val : factSum {1, 4, 5, 6, 7, 8, 14} = 87178337425 := by decide
theorem nsq_1_4_5_6_7_8_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 14} := by
  rw [nsq_1_4_5_6_7_8_14_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 14, 15} = 1394852705425`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_14_15_val : factSum {1, 4, 5, 6, 7, 8, 14, 15} = 1394852705425 := by decide
theorem nsq_1_4_5_6_7_8_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 14, 15} := by
  rw [nsq_1_4_5_6_7_8_14_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 13} = 6227067025`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_13_val : factSum {1, 4, 5, 6, 7, 8, 13} = 6227067025 := by decide
theorem nsq_1_4_5_6_7_8_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 13} := by
  rw [nsq_1_4_5_6_7_8_13_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 13, 15} = 1313901435025`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_13_15_val : factSum {1, 4, 5, 6, 7, 8, 13, 15} = 1313901435025 := by decide
theorem nsq_1_4_5_6_7_8_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 13, 15} := by
  rw [nsq_1_4_5_6_7_8_13_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 13, 14} = 93405358225`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_13_14_val : factSum {1, 4, 5, 6, 7, 8, 13, 14} = 93405358225 := by decide
theorem nsq_1_4_5_6_7_8_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 13, 14} := by
  rw [nsq_1_4_5_6_7_8_13_14_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 13, 14, 15} = 1401079726225`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_13_14_15_val : factSum {1, 4, 5, 6, 7, 8, 13, 14, 15} = 1401079726225 := by decide
theorem nsq_1_4_5_6_7_8_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 13, 14, 15} := by
  rw [nsq_1_4_5_6_7_8_13_14_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12} = 479047825`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_val : factSum {1, 4, 5, 6, 7, 8, 12} = 479047825 := by decide
theorem nsq_1_4_5_6_7_8_12 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12} := by
  rw [nsq_1_4_5_6_7_8_12_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 15} = 1308153415825`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_15_val : factSum {1, 4, 5, 6, 7, 8, 12, 15} = 1308153415825 := by decide
theorem nsq_1_4_5_6_7_8_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 15} := by
  rw [nsq_1_4_5_6_7_8_12_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 14} = 87657339025`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_14_val : factSum {1, 4, 5, 6, 7, 8, 12, 14} = 87657339025 := by decide
theorem nsq_1_4_5_6_7_8_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 14} := by
  rw [nsq_1_4_5_6_7_8_12_14_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 14, 15} = 1395331707025`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_14_15_val : factSum {1, 4, 5, 6, 7, 8, 12, 14, 15} = 1395331707025 := by decide
theorem nsq_1_4_5_6_7_8_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 14, 15} := by
  rw [nsq_1_4_5_6_7_8_12_14_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 13} = 6706068625`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_13_val : factSum {1, 4, 5, 6, 7, 8, 12, 13} = 6706068625 := by decide
theorem nsq_1_4_5_6_7_8_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 13} := by
  rw [nsq_1_4_5_6_7_8_12_13_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 13, 15} = 1314380436625`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_13_15_val : factSum {1, 4, 5, 6, 7, 8, 12, 13, 15} = 1314380436625 := by decide
theorem nsq_1_4_5_6_7_8_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 13, 15} := by
  rw [nsq_1_4_5_6_7_8_12_13_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 13, 14} = 93884359825`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_13_14_val : factSum {1, 4, 5, 6, 7, 8, 12, 13, 14} = 93884359825 := by decide
theorem nsq_1_4_5_6_7_8_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 13, 14} := by
  rw [nsq_1_4_5_6_7_8_12_13_14_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 12, 13, 14, 15} = 1401558727825`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_12_13_14_15_val : factSum {1, 4, 5, 6, 7, 8, 12, 13, 14, 15} = 1401558727825 := by decide
theorem nsq_1_4_5_6_7_8_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 12, 13, 14, 15} := by
  rw [nsq_1_4_5_6_7_8_12_13_14_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12} = 518964625`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_val : factSum {1, 4, 5, 6, 7, 8, 11, 12} = 518964625 := by decide
theorem nsq_1_4_5_6_7_8_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12} := by
  rw [nsq_1_4_5_6_7_8_11_12_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 15} = 1308193332625`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_15_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 15} = 1308193332625 := by decide
theorem nsq_1_4_5_6_7_8_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 15} := by
  rw [nsq_1_4_5_6_7_8_11_12_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 14} = 87697255825`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_14_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 14} = 87697255825 := by decide
theorem nsq_1_4_5_6_7_8_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 14} := by
  rw [nsq_1_4_5_6_7_8_11_12_14_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 14, 15} = 1395371623825`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_14_15_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 14, 15} = 1395371623825 := by decide
theorem nsq_1_4_5_6_7_8_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 14, 15} := by
  rw [nsq_1_4_5_6_7_8_11_12_14_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 13} = 6745985425`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_13_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 13} = 6745985425 := by decide
theorem nsq_1_4_5_6_7_8_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 13} := by
  rw [nsq_1_4_5_6_7_8_11_12_13_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 15} = 1314420353425`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_13_15_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 15} = 1314420353425 := by decide
theorem nsq_1_4_5_6_7_8_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 15} := by
  rw [nsq_1_4_5_6_7_8_11_12_13_15_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 14} = 93924276625`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_13_14_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 14} = 93924276625 := by decide
theorem nsq_1_4_5_6_7_8_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 14} := by
  rw [nsq_1_4_5_6_7_8_11_12_13_14_val]
  decide

/-- `factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15} = 1401598644625`, which is not a square. -/
theorem nsq_1_4_5_6_7_8_11_12_13_14_15_val : factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15} = 1401598644625 := by decide
theorem nsq_1_4_5_6_7_8_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15} := by
  rw [nsq_1_4_5_6_7_8_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 15} = 1307674368009`, which is not a square. -/
theorem nsq_1_2_3_15_val : factSum {1, 2, 3, 15} = 1307674368009 := by decide
theorem nsq_1_2_3_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 15} := by
  rw [nsq_1_2_3_15_val]
  decide

/-- `factSum {1, 2, 3, 14} = 87178291209`, which is not a square. -/
theorem nsq_1_2_3_14_val : factSum {1, 2, 3, 14} = 87178291209 := by decide
theorem nsq_1_2_3_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 14} := by
  rw [nsq_1_2_3_14_val]
  decide

/-- `factSum {1, 2, 3, 14, 15} = 1394852659209`, which is not a square. -/
theorem nsq_1_2_3_14_15_val : factSum {1, 2, 3, 14, 15} = 1394852659209 := by decide
theorem nsq_1_2_3_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 14, 15} := by
  rw [nsq_1_2_3_14_15_val]
  decide

/-- `factSum {1, 2, 3, 13} = 6227020809`, which is not a square. -/
theorem nsq_1_2_3_13_val : factSum {1, 2, 3, 13} = 6227020809 := by decide
theorem nsq_1_2_3_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 13} := by
  rw [nsq_1_2_3_13_val]
  decide

/-- `factSum {1, 2, 3, 13, 15} = 1313901388809`, which is not a square. -/
theorem nsq_1_2_3_13_15_val : factSum {1, 2, 3, 13, 15} = 1313901388809 := by decide
theorem nsq_1_2_3_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 13, 15} := by
  rw [nsq_1_2_3_13_15_val]
  decide

/-- `factSum {1, 2, 3, 13, 14} = 93405312009`, which is not a square. -/
theorem nsq_1_2_3_13_14_val : factSum {1, 2, 3, 13, 14} = 93405312009 := by decide
theorem nsq_1_2_3_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 13, 14} := by
  rw [nsq_1_2_3_13_14_val]
  decide

/-- `factSum {1, 2, 3, 13, 14, 15} = 1401079680009`, which is not a square. -/
theorem nsq_1_2_3_13_14_15_val : factSum {1, 2, 3, 13, 14, 15} = 1401079680009 := by decide
theorem nsq_1_2_3_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 13, 14, 15} := by
  rw [nsq_1_2_3_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 11} = 39916809`, which is not a square. -/
theorem nsq_1_2_3_11_val : factSum {1, 2, 3, 11} = 39916809 := by decide
theorem nsq_1_2_3_11 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11} := by
  rw [nsq_1_2_3_11_val]
  decide

/-- `factSum {1, 2, 3, 11, 15} = 1307714284809`, which is not a square. -/
theorem nsq_1_2_3_11_15_val : factSum {1, 2, 3, 11, 15} = 1307714284809 := by decide
theorem nsq_1_2_3_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 15} := by
  rw [nsq_1_2_3_11_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 14} = 87218208009`, which is not a square. -/
theorem nsq_1_2_3_11_14_val : factSum {1, 2, 3, 11, 14} = 87218208009 := by decide
theorem nsq_1_2_3_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 14} := by
  rw [nsq_1_2_3_11_14_val]
  decide

/-- `factSum {1, 2, 3, 11, 14, 15} = 1394892576009`, which is not a square. -/
theorem nsq_1_2_3_11_14_15_val : factSum {1, 2, 3, 11, 14, 15} = 1394892576009 := by decide
theorem nsq_1_2_3_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 14, 15} := by
  rw [nsq_1_2_3_11_14_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 13} = 6266937609`, which is not a square. -/
theorem nsq_1_2_3_11_13_val : factSum {1, 2, 3, 11, 13} = 6266937609 := by decide
theorem nsq_1_2_3_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 13} := by
  rw [nsq_1_2_3_11_13_val]
  decide

/-- `factSum {1, 2, 3, 11, 13, 15} = 1313941305609`, which is not a square. -/
theorem nsq_1_2_3_11_13_15_val : factSum {1, 2, 3, 11, 13, 15} = 1313941305609 := by decide
theorem nsq_1_2_3_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 13, 15} := by
  rw [nsq_1_2_3_11_13_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 13, 14} = 93445228809`, which is not a square. -/
theorem nsq_1_2_3_11_13_14_val : factSum {1, 2, 3, 11, 13, 14} = 93445228809 := by decide
theorem nsq_1_2_3_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 13, 14} := by
  rw [nsq_1_2_3_11_13_14_val]
  decide

/-- `factSum {1, 2, 3, 11, 13, 14, 15} = 1401119596809`, which is not a square. -/
theorem nsq_1_2_3_11_13_14_15_val : factSum {1, 2, 3, 11, 13, 14, 15} = 1401119596809 := by decide
theorem nsq_1_2_3_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 13, 14, 15} := by
  rw [nsq_1_2_3_11_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 12} = 518918409`, which is not a square. -/
theorem nsq_1_2_3_11_12_val : factSum {1, 2, 3, 11, 12} = 518918409 := by decide
theorem nsq_1_2_3_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12} := by
  rw [nsq_1_2_3_11_12_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 15} = 1308193286409`, which is not a square. -/
theorem nsq_1_2_3_11_12_15_val : factSum {1, 2, 3, 11, 12, 15} = 1308193286409 := by decide
theorem nsq_1_2_3_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 15} := by
  rw [nsq_1_2_3_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 14} = 87697209609`, which is not a square. -/
theorem nsq_1_2_3_11_12_14_val : factSum {1, 2, 3, 11, 12, 14} = 87697209609 := by decide
theorem nsq_1_2_3_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 14} := by
  rw [nsq_1_2_3_11_12_14_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 14, 15} = 1395371577609`, which is not a square. -/
theorem nsq_1_2_3_11_12_14_15_val : factSum {1, 2, 3, 11, 12, 14, 15} = 1395371577609 := by decide
theorem nsq_1_2_3_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 14, 15} := by
  rw [nsq_1_2_3_11_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 13} = 6745939209`, which is not a square. -/
theorem nsq_1_2_3_11_12_13_val : factSum {1, 2, 3, 11, 12, 13} = 6745939209 := by decide
theorem nsq_1_2_3_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 13} := by
  rw [nsq_1_2_3_11_12_13_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 13, 15} = 1314420307209`, which is not a square. -/
theorem nsq_1_2_3_11_12_13_15_val : factSum {1, 2, 3, 11, 12, 13, 15} = 1314420307209 := by decide
theorem nsq_1_2_3_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 13, 15} := by
  rw [nsq_1_2_3_11_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 13, 14} = 93924230409`, which is not a square. -/
theorem nsq_1_2_3_11_12_13_14_val : factSum {1, 2, 3, 11, 12, 13, 14} = 93924230409 := by decide
theorem nsq_1_2_3_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 11, 12, 13, 14, 15} = 1401598598409`, which is not a square. -/
theorem nsq_1_2_3_11_12_13_14_15_val : factSum {1, 2, 3, 11, 12, 13, 14, 15} = 1401598598409 := by decide
theorem nsq_1_2_3_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 11, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10} = 3991689`, which is not a square. -/
theorem nsq_1_2_3_9_10_val : factSum {1, 2, 3, 9, 10} = 3991689 := by decide
theorem nsq_1_2_3_9_10 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10} := by
  rw [nsq_1_2_3_9_10_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 15} = 1307678359689`, which is not a square. -/
theorem nsq_1_2_3_9_10_15_val : factSum {1, 2, 3, 9, 10, 15} = 1307678359689 := by decide
theorem nsq_1_2_3_9_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 15} := by
  rw [nsq_1_2_3_9_10_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 14} = 87182282889`, which is not a square. -/
theorem nsq_1_2_3_9_10_14_val : factSum {1, 2, 3, 9, 10, 14} = 87182282889 := by decide
theorem nsq_1_2_3_9_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 14} := by
  rw [nsq_1_2_3_9_10_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 14, 15} = 1394856650889`, which is not a square. -/
theorem nsq_1_2_3_9_10_14_15_val : factSum {1, 2, 3, 9, 10, 14, 15} = 1394856650889 := by decide
theorem nsq_1_2_3_9_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 14, 15} := by
  rw [nsq_1_2_3_9_10_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 13} = 6231012489`, which is not a square. -/
theorem nsq_1_2_3_9_10_13_val : factSum {1, 2, 3, 9, 10, 13} = 6231012489 := by decide
theorem nsq_1_2_3_9_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 13} := by
  rw [nsq_1_2_3_9_10_13_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 13, 15} = 1313905380489`, which is not a square. -/
theorem nsq_1_2_3_9_10_13_15_val : factSum {1, 2, 3, 9, 10, 13, 15} = 1313905380489 := by decide
theorem nsq_1_2_3_9_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 13, 15} := by
  rw [nsq_1_2_3_9_10_13_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 13, 14} = 93409303689`, which is not a square. -/
theorem nsq_1_2_3_9_10_13_14_val : factSum {1, 2, 3, 9, 10, 13, 14} = 93409303689 := by decide
theorem nsq_1_2_3_9_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 13, 14} := by
  rw [nsq_1_2_3_9_10_13_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 13, 14, 15} = 1401083671689`, which is not a square. -/
theorem nsq_1_2_3_9_10_13_14_15_val : factSum {1, 2, 3, 9, 10, 13, 14, 15} = 1401083671689 := by decide
theorem nsq_1_2_3_9_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 13, 14, 15} := by
  rw [nsq_1_2_3_9_10_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12} = 482993289`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_val : factSum {1, 2, 3, 9, 10, 12} = 482993289 := by decide
theorem nsq_1_2_3_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12} := by
  rw [nsq_1_2_3_9_10_12_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 15} = 1308157361289`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_15_val : factSum {1, 2, 3, 9, 10, 12, 15} = 1308157361289 := by decide
theorem nsq_1_2_3_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 15} := by
  rw [nsq_1_2_3_9_10_12_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 14} = 87661284489`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_14_val : factSum {1, 2, 3, 9, 10, 12, 14} = 87661284489 := by decide
theorem nsq_1_2_3_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 14} := by
  rw [nsq_1_2_3_9_10_12_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 14, 15} = 1395335652489`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_14_15_val : factSum {1, 2, 3, 9, 10, 12, 14, 15} = 1395335652489 := by decide
theorem nsq_1_2_3_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 14, 15} := by
  rw [nsq_1_2_3_9_10_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 13} = 6710014089`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_13_val : factSum {1, 2, 3, 9, 10, 12, 13} = 6710014089 := by decide
theorem nsq_1_2_3_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 13} := by
  rw [nsq_1_2_3_9_10_12_13_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 13, 15} = 1314384382089`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_13_15_val : factSum {1, 2, 3, 9, 10, 12, 13, 15} = 1314384382089 := by decide
theorem nsq_1_2_3_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 13, 15} := by
  rw [nsq_1_2_3_9_10_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 13, 14} = 93888305289`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_13_14_val : factSum {1, 2, 3, 9, 10, 12, 13, 14} = 93888305289 := by decide
theorem nsq_1_2_3_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 13, 14} := by
  rw [nsq_1_2_3_9_10_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 12, 13, 14, 15} = 1401562673289`, which is not a square. -/
theorem nsq_1_2_3_9_10_12_13_14_15_val : factSum {1, 2, 3, 9, 10, 12, 13, 14, 15} = 1401562673289 := by decide
theorem nsq_1_2_3_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_9_10_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11} = 43908489`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_val : factSum {1, 2, 3, 9, 10, 11} = 43908489 := by decide
theorem nsq_1_2_3_9_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11} := by
  rw [nsq_1_2_3_9_10_11_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 15} = 1307718276489`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_15_val : factSum {1, 2, 3, 9, 10, 11, 15} = 1307718276489 := by decide
theorem nsq_1_2_3_9_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 15} := by
  rw [nsq_1_2_3_9_10_11_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 14} = 87222199689`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_14_val : factSum {1, 2, 3, 9, 10, 11, 14} = 87222199689 := by decide
theorem nsq_1_2_3_9_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 14} := by
  rw [nsq_1_2_3_9_10_11_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 14, 15} = 1394896567689`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_14_15_val : factSum {1, 2, 3, 9, 10, 11, 14, 15} = 1394896567689 := by decide
theorem nsq_1_2_3_9_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 14, 15} := by
  rw [nsq_1_2_3_9_10_11_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 13} = 6270929289`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_13_val : factSum {1, 2, 3, 9, 10, 11, 13} = 6270929289 := by decide
theorem nsq_1_2_3_9_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 13} := by
  rw [nsq_1_2_3_9_10_11_13_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 13, 15} = 1313945297289`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_13_15_val : factSum {1, 2, 3, 9, 10, 11, 13, 15} = 1313945297289 := by decide
theorem nsq_1_2_3_9_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 13, 15} := by
  rw [nsq_1_2_3_9_10_11_13_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 13, 14} = 93449220489`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_13_14_val : factSum {1, 2, 3, 9, 10, 11, 13, 14} = 93449220489 := by decide
theorem nsq_1_2_3_9_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 13, 14} := by
  rw [nsq_1_2_3_9_10_11_13_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 13, 14, 15} = 1401123588489`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_13_14_15_val : factSum {1, 2, 3, 9, 10, 11, 13, 14, 15} = 1401123588489 := by decide
theorem nsq_1_2_3_9_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 13, 14, 15} := by
  rw [nsq_1_2_3_9_10_11_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12} = 522910089`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_val : factSum {1, 2, 3, 9, 10, 11, 12} = 522910089 := by decide
theorem nsq_1_2_3_9_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12} := by
  rw [nsq_1_2_3_9_10_11_12_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 15} = 1308197278089`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_15_val : factSum {1, 2, 3, 9, 10, 11, 12, 15} = 1308197278089 := by decide
theorem nsq_1_2_3_9_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 15} := by
  rw [nsq_1_2_3_9_10_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 14} = 87701201289`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_14_val : factSum {1, 2, 3, 9, 10, 11, 12, 14} = 87701201289 := by decide
theorem nsq_1_2_3_9_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 14} := by
  rw [nsq_1_2_3_9_10_11_12_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 14, 15} = 1395375569289`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_14_15_val : factSum {1, 2, 3, 9, 10, 11, 12, 14, 15} = 1395375569289 := by decide
theorem nsq_1_2_3_9_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 14, 15} := by
  rw [nsq_1_2_3_9_10_11_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 13} = 6749930889`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_13_val : factSum {1, 2, 3, 9, 10, 11, 12, 13} = 6749930889 := by decide
theorem nsq_1_2_3_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 13} := by
  rw [nsq_1_2_3_9_10_11_12_13_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 13, 15} = 1314424298889`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_13_15_val : factSum {1, 2, 3, 9, 10, 11, 12, 13, 15} = 1314424298889 := by decide
theorem nsq_1_2_3_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_1_2_3_9_10_11_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 13, 14} = 93928222089`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_13_14_val : factSum {1, 2, 3, 9, 10, 11, 12, 13, 14} = 93928222089 := by decide
theorem nsq_1_2_3_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_9_10_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 9, 10, 11, 12, 13, 14, 15} = 1401602590089`, which is not a square. -/
theorem nsq_1_2_3_9_10_11_12_13_14_15_val : factSum {1, 2, 3, 9, 10, 11, 12, 13, 14, 15} = 1401602590089 := by decide
theorem nsq_1_2_3_9_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 9, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_9_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 15} = 1307674413369`, which is not a square. -/
theorem nsq_1_2_3_7_8_15_val : factSum {1, 2, 3, 7, 8, 15} = 1307674413369 := by decide
theorem nsq_1_2_3_7_8_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 15} := by
  rw [nsq_1_2_3_7_8_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 14} = 87178336569`, which is not a square. -/
theorem nsq_1_2_3_7_8_14_val : factSum {1, 2, 3, 7, 8, 14} = 87178336569 := by decide
theorem nsq_1_2_3_7_8_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 14} := by
  rw [nsq_1_2_3_7_8_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 14, 15} = 1394852704569`, which is not a square. -/
theorem nsq_1_2_3_7_8_14_15_val : factSum {1, 2, 3, 7, 8, 14, 15} = 1394852704569 := by decide
theorem nsq_1_2_3_7_8_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 14, 15} := by
  rw [nsq_1_2_3_7_8_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 13} = 6227066169`, which is not a square. -/
theorem nsq_1_2_3_7_8_13_val : factSum {1, 2, 3, 7, 8, 13} = 6227066169 := by decide
theorem nsq_1_2_3_7_8_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 13} := by
  rw [nsq_1_2_3_7_8_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 13, 15} = 1313901434169`, which is not a square. -/
theorem nsq_1_2_3_7_8_13_15_val : factSum {1, 2, 3, 7, 8, 13, 15} = 1313901434169 := by decide
theorem nsq_1_2_3_7_8_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 13, 15} := by
  rw [nsq_1_2_3_7_8_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 13, 14} = 93405357369`, which is not a square. -/
theorem nsq_1_2_3_7_8_13_14_val : factSum {1, 2, 3, 7, 8, 13, 14} = 93405357369 := by decide
theorem nsq_1_2_3_7_8_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 13, 14} := by
  rw [nsq_1_2_3_7_8_13_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 13, 14, 15} = 1401079725369`, which is not a square. -/
theorem nsq_1_2_3_7_8_13_14_15_val : factSum {1, 2, 3, 7, 8, 13, 14, 15} = 1401079725369 := by decide
theorem nsq_1_2_3_7_8_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 13, 14, 15} := by
  rw [nsq_1_2_3_7_8_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11} = 39962169`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_val : factSum {1, 2, 3, 7, 8, 11} = 39962169 := by decide
theorem nsq_1_2_3_7_8_11 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11} := by
  rw [nsq_1_2_3_7_8_11_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 15} = 1307714330169`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_15_val : factSum {1, 2, 3, 7, 8, 11, 15} = 1307714330169 := by decide
theorem nsq_1_2_3_7_8_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 15} := by
  rw [nsq_1_2_3_7_8_11_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 14} = 87218253369`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_14_val : factSum {1, 2, 3, 7, 8, 11, 14} = 87218253369 := by decide
theorem nsq_1_2_3_7_8_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 14} := by
  rw [nsq_1_2_3_7_8_11_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 14, 15} = 1394892621369`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_14_15_val : factSum {1, 2, 3, 7, 8, 11, 14, 15} = 1394892621369 := by decide
theorem nsq_1_2_3_7_8_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 14, 15} := by
  rw [nsq_1_2_3_7_8_11_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 13} = 6266982969`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_13_val : factSum {1, 2, 3, 7, 8, 11, 13} = 6266982969 := by decide
theorem nsq_1_2_3_7_8_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 13} := by
  rw [nsq_1_2_3_7_8_11_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 13, 15} = 1313941350969`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_13_15_val : factSum {1, 2, 3, 7, 8, 11, 13, 15} = 1313941350969 := by decide
theorem nsq_1_2_3_7_8_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 13, 15} := by
  rw [nsq_1_2_3_7_8_11_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 13, 14} = 93445274169`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_13_14_val : factSum {1, 2, 3, 7, 8, 11, 13, 14} = 93445274169 := by decide
theorem nsq_1_2_3_7_8_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 13, 14} := by
  rw [nsq_1_2_3_7_8_11_13_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 13, 14, 15} = 1401119642169`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_13_14_15_val : factSum {1, 2, 3, 7, 8, 11, 13, 14, 15} = 1401119642169 := by decide
theorem nsq_1_2_3_7_8_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 13, 14, 15} := by
  rw [nsq_1_2_3_7_8_11_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12} = 518963769`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_val : factSum {1, 2, 3, 7, 8, 11, 12} = 518963769 := by decide
theorem nsq_1_2_3_7_8_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12} := by
  rw [nsq_1_2_3_7_8_11_12_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 15} = 1308193331769`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_15_val : factSum {1, 2, 3, 7, 8, 11, 12, 15} = 1308193331769 := by decide
theorem nsq_1_2_3_7_8_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 15} := by
  rw [nsq_1_2_3_7_8_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 14} = 87697254969`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_14_val : factSum {1, 2, 3, 7, 8, 11, 12, 14} = 87697254969 := by decide
theorem nsq_1_2_3_7_8_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 14} := by
  rw [nsq_1_2_3_7_8_11_12_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 14, 15} = 1395371622969`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_14_15_val : factSum {1, 2, 3, 7, 8, 11, 12, 14, 15} = 1395371622969 := by decide
theorem nsq_1_2_3_7_8_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 14, 15} := by
  rw [nsq_1_2_3_7_8_11_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 13} = 6745984569`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_13_val : factSum {1, 2, 3, 7, 8, 11, 12, 13} = 6745984569 := by decide
theorem nsq_1_2_3_7_8_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 13} := by
  rw [nsq_1_2_3_7_8_11_12_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 13, 15} = 1314420352569`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_13_15_val : factSum {1, 2, 3, 7, 8, 11, 12, 13, 15} = 1314420352569 := by decide
theorem nsq_1_2_3_7_8_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 13, 15} := by
  rw [nsq_1_2_3_7_8_11_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 13, 14} = 93924275769`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_13_14_val : factSum {1, 2, 3, 7, 8, 11, 12, 13, 14} = 93924275769 := by decide
theorem nsq_1_2_3_7_8_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_7_8_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 11, 12, 13, 14, 15} = 1401598643769`, which is not a square. -/
theorem nsq_1_2_3_7_8_11_12_13_14_15_val : factSum {1, 2, 3, 7, 8, 11, 12, 13, 14, 15} = 1401598643769 := by decide
theorem nsq_1_2_3_7_8_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 11, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_7_8_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12} = 482675769`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_val : factSum {1, 2, 3, 7, 8, 10, 12} = 482675769 := by decide
theorem nsq_1_2_3_7_8_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12} := by
  rw [nsq_1_2_3_7_8_10_12_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 15} = 1308157043769`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_15_val : factSum {1, 2, 3, 7, 8, 10, 12, 15} = 1308157043769 := by decide
theorem nsq_1_2_3_7_8_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 15} := by
  rw [nsq_1_2_3_7_8_10_12_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 14} = 87660966969`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_14_val : factSum {1, 2, 3, 7, 8, 10, 12, 14} = 87660966969 := by decide
theorem nsq_1_2_3_7_8_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 14} := by
  rw [nsq_1_2_3_7_8_10_12_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 14, 15} = 1395335334969`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_14_15_val : factSum {1, 2, 3, 7, 8, 10, 12, 14, 15} = 1395335334969 := by decide
theorem nsq_1_2_3_7_8_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 14, 15} := by
  rw [nsq_1_2_3_7_8_10_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 13} = 6709696569`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_13_val : factSum {1, 2, 3, 7, 8, 10, 12, 13} = 6709696569 := by decide
theorem nsq_1_2_3_7_8_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 13} := by
  rw [nsq_1_2_3_7_8_10_12_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 13, 15} = 1314384064569`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_13_15_val : factSum {1, 2, 3, 7, 8, 10, 12, 13, 15} = 1314384064569 := by decide
theorem nsq_1_2_3_7_8_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 13, 15} := by
  rw [nsq_1_2_3_7_8_10_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 13, 14} = 93887987769`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_13_14_val : factSum {1, 2, 3, 7, 8, 10, 12, 13, 14} = 93887987769 := by decide
theorem nsq_1_2_3_7_8_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 13, 14} := by
  rw [nsq_1_2_3_7_8_10_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 10, 12, 13, 14, 15} = 1401562355769`, which is not a square. -/
theorem nsq_1_2_3_7_8_10_12_13_14_15_val : factSum {1, 2, 3, 7, 8, 10, 12, 13, 14, 15} = 1401562355769 := by decide
theorem nsq_1_2_3_7_8_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 10, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_7_8_10_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10} = 4037049`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_val : factSum {1, 2, 3, 7, 8, 9, 10} = 4037049 := by decide
theorem nsq_1_2_3_7_8_9_10 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10} := by
  rw [nsq_1_2_3_7_8_9_10_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 15} = 1307678405049`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 15} = 1307678405049 := by decide
theorem nsq_1_2_3_7_8_9_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 15} := by
  rw [nsq_1_2_3_7_8_9_10_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 14} = 87182328249`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_14_val : factSum {1, 2, 3, 7, 8, 9, 10, 14} = 87182328249 := by decide
theorem nsq_1_2_3_7_8_9_10_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 14} := by
  rw [nsq_1_2_3_7_8_9_10_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 14, 15} = 1394856696249`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_14_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 14, 15} = 1394856696249 := by decide
theorem nsq_1_2_3_7_8_9_10_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 14, 15} := by
  rw [nsq_1_2_3_7_8_9_10_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 13} = 6231057849`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_13_val : factSum {1, 2, 3, 7, 8, 9, 10, 13} = 6231057849 := by decide
theorem nsq_1_2_3_7_8_9_10_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 13} := by
  rw [nsq_1_2_3_7_8_9_10_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 13, 15} = 1313905425849`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_13_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 13, 15} = 1313905425849 := by decide
theorem nsq_1_2_3_7_8_9_10_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 13, 15} := by
  rw [nsq_1_2_3_7_8_9_10_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 13, 14} = 93409349049`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_13_14_val : factSum {1, 2, 3, 7, 8, 9, 10, 13, 14} = 93409349049 := by decide
theorem nsq_1_2_3_7_8_9_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 13, 14} := by
  rw [nsq_1_2_3_7_8_9_10_13_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 13, 14, 15} = 1401083717049`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_13_14_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 13, 14, 15} = 1401083717049 := by decide
theorem nsq_1_2_3_7_8_9_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 13, 14, 15} := by
  rw [nsq_1_2_3_7_8_9_10_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11} = 43953849`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_val : factSum {1, 2, 3, 7, 8, 9, 10, 11} = 43953849 := by decide
theorem nsq_1_2_3_7_8_9_10_11 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11} := by
  rw [nsq_1_2_3_7_8_9_10_11_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 15} = 1307718321849`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 15} = 1307718321849 := by decide
theorem nsq_1_2_3_7_8_9_10_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 14} = 87222245049`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_14_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 14} = 87222245049 := by decide
theorem nsq_1_2_3_7_8_9_10_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 14} := by
  rw [nsq_1_2_3_7_8_9_10_11_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 14, 15} = 1394896613049`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_14_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 14, 15} = 1394896613049 := by decide
theorem nsq_1_2_3_7_8_9_10_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 14, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 13} = 6270974649`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_13_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 13} = 6270974649 := by decide
theorem nsq_1_2_3_7_8_9_10_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 13} := by
  rw [nsq_1_2_3_7_8_9_10_11_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 15} = 1313945342649`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_13_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 15} = 1313945342649 := by decide
theorem nsq_1_2_3_7_8_9_10_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 14} = 93449265849`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_13_14_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 14} = 93449265849 := by decide
theorem nsq_1_2_3_7_8_9_10_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 14} := by
  rw [nsq_1_2_3_7_8_9_10_11_13_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 14, 15} = 1401123633849`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_13_14_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 14, 15} = 1401123633849 := by decide
theorem nsq_1_2_3_7_8_9_10_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 13, 14, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12} = 522955449`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12} = 522955449 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 15} = 1308197323449`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 15} = 1308197323449 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 14} = 87701246649`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_14_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 14} = 87701246649 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 14} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_14_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15} = 1395375614649`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_14_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15} = 1395375614649 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13} = 6749976249`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_13_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13} = 6749976249 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_13_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15} = 1314424344249`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_13_15_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15} = 1314424344249 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14} = 93928267449`, which is not a square. -/
theorem nsq_1_2_3_7_8_9_10_11_12_13_14_val : factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14} = 93928267449 := by decide
theorem nsq_1_2_3_7_8_9_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_7_8_9_10_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 15} = 1307674368729`, which is not a square. -/
theorem nsq_1_2_3_6_15_val : factSum {1, 2, 3, 6, 15} = 1307674368729 := by decide
theorem nsq_1_2_3_6_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 15} := by
  rw [nsq_1_2_3_6_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 13, 14} = 93405312729`, which is not a square. -/
theorem nsq_1_2_3_6_13_14_val : factSum {1, 2, 3, 6, 13, 14} = 93405312729 := by decide
theorem nsq_1_2_3_6_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 13, 14} := by
  rw [nsq_1_2_3_6_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 13, 14, 15} = 1401079680729`, which is not a square. -/
theorem nsq_1_2_3_6_13_14_15_val : factSum {1, 2, 3, 6, 13, 14, 15} = 1401079680729 := by decide
theorem nsq_1_2_3_6_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 13, 14, 15} := by
  rw [nsq_1_2_3_6_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 12, 14} = 87657293529`, which is not a square. -/
theorem nsq_1_2_3_6_12_14_val : factSum {1, 2, 3, 6, 12, 14} = 87657293529 := by decide
theorem nsq_1_2_3_6_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 12, 14} := by
  rw [nsq_1_2_3_6_12_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 12, 14, 15} = 1395331661529`, which is not a square. -/
theorem nsq_1_2_3_6_12_14_15_val : factSum {1, 2, 3, 6, 12, 14, 15} = 1395331661529 := by decide
theorem nsq_1_2_3_6_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 12, 14, 15} := by
  rw [nsq_1_2_3_6_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12} = 518919129`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_val : factSum {1, 2, 3, 6, 11, 12} = 518919129 := by decide
theorem nsq_1_2_3_6_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12} := by
  rw [nsq_1_2_3_6_11_12_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 15} = 1308193287129`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_15_val : factSum {1, 2, 3, 6, 11, 12, 15} = 1308193287129 := by decide
theorem nsq_1_2_3_6_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 15} := by
  rw [nsq_1_2_3_6_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 14} = 87697210329`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_14_val : factSum {1, 2, 3, 6, 11, 12, 14} = 87697210329 := by decide
theorem nsq_1_2_3_6_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 14} := by
  rw [nsq_1_2_3_6_11_12_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 14, 15} = 1395371578329`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_14_15_val : factSum {1, 2, 3, 6, 11, 12, 14, 15} = 1395371578329 := by decide
theorem nsq_1_2_3_6_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 14, 15} := by
  rw [nsq_1_2_3_6_11_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 13} = 6745939929`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_13_val : factSum {1, 2, 3, 6, 11, 12, 13} = 6745939929 := by decide
theorem nsq_1_2_3_6_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 13} := by
  rw [nsq_1_2_3_6_11_12_13_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 13, 15} = 1314420307929`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_13_15_val : factSum {1, 2, 3, 6, 11, 12, 13, 15} = 1314420307929 := by decide
theorem nsq_1_2_3_6_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 13, 15} := by
  rw [nsq_1_2_3_6_11_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 13, 14} = 93924231129`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_13_14_val : factSum {1, 2, 3, 6, 11, 12, 13, 14} = 93924231129 := by decide
theorem nsq_1_2_3_6_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_6_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 11, 12, 13, 14, 15} = 1401598599129`, which is not a square. -/
theorem nsq_1_2_3_6_11_12_13_14_15_val : factSum {1, 2, 3, 6, 11, 12, 13, 14, 15} = 1401598599129 := by decide
theorem nsq_1_2_3_6_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 11, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_6_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 15} = 1307674731609`, which is not a square. -/
theorem nsq_1_2_3_6_9_15_val : factSum {1, 2, 3, 6, 9, 15} = 1307674731609 := by decide
theorem nsq_1_2_3_6_9_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 15} := by
  rw [nsq_1_2_3_6_9_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 14} = 87178654809`, which is not a square. -/
theorem nsq_1_2_3_6_9_14_val : factSum {1, 2, 3, 6, 9, 14} = 87178654809 := by decide
theorem nsq_1_2_3_6_9_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 14} := by
  rw [nsq_1_2_3_6_9_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 14, 15} = 1394853022809`, which is not a square. -/
theorem nsq_1_2_3_6_9_14_15_val : factSum {1, 2, 3, 6, 9, 14, 15} = 1394853022809 := by decide
theorem nsq_1_2_3_6_9_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 14, 15} := by
  rw [nsq_1_2_3_6_9_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 13} = 6227384409`, which is not a square. -/
theorem nsq_1_2_3_6_9_13_val : factSum {1, 2, 3, 6, 9, 13} = 6227384409 := by decide
theorem nsq_1_2_3_6_9_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 13} := by
  rw [nsq_1_2_3_6_9_13_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 13, 15} = 1313901752409`, which is not a square. -/
theorem nsq_1_2_3_6_9_13_15_val : factSum {1, 2, 3, 6, 9, 13, 15} = 1313901752409 := by decide
theorem nsq_1_2_3_6_9_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 13, 15} := by
  rw [nsq_1_2_3_6_9_13_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 13, 14} = 93405675609`, which is not a square. -/
theorem nsq_1_2_3_6_9_13_14_val : factSum {1, 2, 3, 6, 9, 13, 14} = 93405675609 := by decide
theorem nsq_1_2_3_6_9_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 13, 14} := by
  rw [nsq_1_2_3_6_9_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 13, 14, 15} = 1401080043609`, which is not a square. -/
theorem nsq_1_2_3_6_9_13_14_15_val : factSum {1, 2, 3, 6, 9, 13, 14, 15} = 1401080043609 := by decide
theorem nsq_1_2_3_6_9_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 13, 14, 15} := by
  rw [nsq_1_2_3_6_9_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 11, 13} = 6267301209`, which is not a square. -/
theorem nsq_1_2_3_6_9_11_13_val : factSum {1, 2, 3, 6, 9, 11, 13} = 6267301209 := by decide
theorem nsq_1_2_3_6_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 11, 13} := by
  rw [nsq_1_2_3_6_9_11_13_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 11, 13, 15} = 1313941669209`, which is not a square. -/
theorem nsq_1_2_3_6_9_11_13_15_val : factSum {1, 2, 3, 6, 9, 11, 13, 15} = 1313941669209 := by decide
theorem nsq_1_2_3_6_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 11, 13, 15} := by
  rw [nsq_1_2_3_6_9_11_13_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 11, 12} = 519282009`, which is not a square. -/
theorem nsq_1_2_3_6_9_11_12_val : factSum {1, 2, 3, 6, 9, 11, 12} = 519282009 := by decide
theorem nsq_1_2_3_6_9_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 11, 12} := by
  rw [nsq_1_2_3_6_9_11_12_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 11, 12, 15} = 1308193650009`, which is not a square. -/
theorem nsq_1_2_3_6_9_11_12_15_val : factSum {1, 2, 3, 6, 9, 11, 12, 15} = 1308193650009 := by decide
theorem nsq_1_2_3_6_9_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 11, 12, 15} := by
  rw [nsq_1_2_3_6_9_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 11, 12, 13, 14} = 93924594009`, which is not a square. -/
theorem nsq_1_2_3_6_9_11_12_13_14_val : factSum {1, 2, 3, 6, 9, 11, 12, 13, 14} = 93924594009 := by decide
theorem nsq_1_2_3_6_9_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_6_9_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 11, 12, 13, 14, 15} = 1401598962009`, which is not a square. -/
theorem nsq_1_2_3_6_9_11_12_13_14_15_val : factSum {1, 2, 3, 6, 9, 11, 12, 13, 14, 15} = 1401598962009 := by decide
theorem nsq_1_2_3_6_9_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 11, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_6_9_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12} = 482994009`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_val : factSum {1, 2, 3, 6, 9, 10, 12} = 482994009 := by decide
theorem nsq_1_2_3_6_9_10_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12} := by
  rw [nsq_1_2_3_6_9_10_12_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 15} = 1308157362009`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_15_val : factSum {1, 2, 3, 6, 9, 10, 12, 15} = 1308157362009 := by decide
theorem nsq_1_2_3_6_9_10_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 15} := by
  rw [nsq_1_2_3_6_9_10_12_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 14} = 87661285209`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_14_val : factSum {1, 2, 3, 6, 9, 10, 12, 14} = 87661285209 := by decide
theorem nsq_1_2_3_6_9_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 14} := by
  rw [nsq_1_2_3_6_9_10_12_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 14, 15} = 1395335653209`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_14_15_val : factSum {1, 2, 3, 6, 9, 10, 12, 14, 15} = 1395335653209 := by decide
theorem nsq_1_2_3_6_9_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 14, 15} := by
  rw [nsq_1_2_3_6_9_10_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 13} = 6710014809`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_13_val : factSum {1, 2, 3, 6, 9, 10, 12, 13} = 6710014809 := by decide
theorem nsq_1_2_3_6_9_10_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 13} := by
  rw [nsq_1_2_3_6_9_10_12_13_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 13, 15} = 1314384382809`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_13_15_val : factSum {1, 2, 3, 6, 9, 10, 12, 13, 15} = 1314384382809 := by decide
theorem nsq_1_2_3_6_9_10_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 13, 15} := by
  rw [nsq_1_2_3_6_9_10_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 13, 14} = 93888306009`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_13_14_val : factSum {1, 2, 3, 6, 9, 10, 12, 13, 14} = 93888306009 := by decide
theorem nsq_1_2_3_6_9_10_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 13, 14} := by
  rw [nsq_1_2_3_6_9_10_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 9, 10, 12, 13, 14, 15} = 1401562674009`, which is not a square. -/
theorem nsq_1_2_3_6_9_10_12_13_14_15_val : factSum {1, 2, 3, 6, 9, 10, 12, 13, 14, 15} = 1401562674009 := by decide
theorem nsq_1_2_3_6_9_10_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 9, 10, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_6_9_10_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 15} = 1307678042889`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 15} = 1307678042889 := by decide
theorem nsq_1_2_3_6_7_8_10_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 15} := by
  rw [nsq_1_2_3_6_7_8_10_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 13, 14} = 93408986889`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_13_14_val : factSum {1, 2, 3, 6, 7, 8, 10, 13, 14} = 93408986889 := by decide
theorem nsq_1_2_3_6_7_8_10_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 13, 14} := by
  rw [nsq_1_2_3_6_7_8_10_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 13, 14, 15} = 1401083354889`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_13_14_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 13, 14, 15} = 1401083354889 := by decide
theorem nsq_1_2_3_6_7_8_10_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 13, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_10_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 12, 14} = 87660967689`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_12_14_val : factSum {1, 2, 3, 6, 7, 8, 10, 12, 14} = 87660967689 := by decide
theorem nsq_1_2_3_6_7_8_10_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 12, 14} := by
  rw [nsq_1_2_3_6_7_8_10_12_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 12, 14, 15} = 1395335335689`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_12_14_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 12, 14, 15} = 1395335335689 := by decide
theorem nsq_1_2_3_6_7_8_10_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 12, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_10_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12} = 522593289`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12} = 522593289 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 15} = 1308196961289`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 15} = 1308196961289 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 15} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 14} = 87700884489`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_14_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 14} = 87700884489 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 14} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15} = 1395375252489`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_14_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15} = 1395375252489 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13} = 6749614089`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_13_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13} = 6749614089 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_13_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 15} = 1314423982089`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_13_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 15} = 1314423982089 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 15} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_13_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14} = 93927905289`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_13_14_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14} = 93927905289 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15} = 1401602273289`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_10_11_12_13_14_15_val : factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15} = 1401602273289 := by decide
theorem nsq_1_2_3_6_7_8_10_11_12_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_10_11_12_13_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 12, 14} = 87657701769`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_12_14_val : factSum {1, 2, 3, 6, 7, 8, 9, 12, 14} = 87657701769 := by decide
theorem nsq_1_2_3_6_7_8_9_12_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 12, 14} := by
  rw [nsq_1_2_3_6_7_8_9_12_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 12, 14, 15} = 1395332069769`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_12_14_15_val : factSum {1, 2, 3, 6, 7, 8, 9, 12, 14, 15} = 1395332069769 := by decide
theorem nsq_1_2_3_6_7_8_9_12_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 12, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_9_12_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11} = 40325769`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_val : factSum {1, 2, 3, 6, 7, 8, 9, 11} = 40325769 := by decide
theorem nsq_1_2_3_6_7_8_9_11 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11} := by
  rw [nsq_1_2_3_6_7_8_9_11_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 15} = 1307714693769`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_15_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 15} = 1307714693769 := by decide
theorem nsq_1_2_3_6_7_8_9_11_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 15} := by
  rw [nsq_1_2_3_6_7_8_9_11_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 14} = 87218616969`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_14_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 14} = 87218616969 := by decide
theorem nsq_1_2_3_6_7_8_9_11_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 14} := by
  rw [nsq_1_2_3_6_7_8_9_11_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 14, 15} = 1394892984969`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_14_15_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 14, 15} = 1394892984969 := by decide
theorem nsq_1_2_3_6_7_8_9_11_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_9_11_14_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 13} = 6267346569`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_13_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 13} = 6267346569 := by decide
theorem nsq_1_2_3_6_7_8_9_11_13 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 13} := by
  rw [nsq_1_2_3_6_7_8_9_11_13_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 15} = 1313941714569`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_13_15_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 15} = 1313941714569 := by decide
theorem nsq_1_2_3_6_7_8_9_11_13_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 15} := by
  rw [nsq_1_2_3_6_7_8_9_11_13_15_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 14} = 93445637769`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_13_14_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 14} = 93445637769 := by decide
theorem nsq_1_2_3_6_7_8_9_11_13_14 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 14} := by
  rw [nsq_1_2_3_6_7_8_9_11_13_14_val]
  decide

/-- `factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 14, 15} = 1401120005769`, which is not a square. -/
theorem nsq_1_2_3_6_7_8_9_11_13_14_15_val : factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 14, 15} = 1401120005769 := by decide
theorem nsq_1_2_3_6_7_8_9_11_13_14_15 : ¬ ∃ x, x ^ 2 = factSum {1, 2, 3, 6, 7, 8, 9, 11, 13, 14, 15} := by
  rw [nsq_1_2_3_6_7_8_9_11_13_14_15_val]
  decide

end Erdos1108