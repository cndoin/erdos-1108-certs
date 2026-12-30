module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- Local estimate at a prime of the modulus. If the largest order
is shared by the upper block and the total, the prime disappears
from the primitive radical. -/
def BlockCost (d c j b e u f : ℕ) : Prop :=
  c*e + f ≤ d*(u-j) + c*b + (if b = u ∧ e = u then 2*d else 0)

def fourUpper (j : ℕ) := if j ≤ 2 then 13-3*j else 0
def fiveTotal (j : ℕ) := if j ≤ 3 then 21-5*j else 0
def cubeTotal (j : ℕ) := if j ≤ 3 then 12-3*j else if j = 5 then 2 else 1
def cubeUpper (j : ℕ) := if j ≤ 3 then 15-4*j else
  if j ≤ 13 then 1+4*((3-j%3)%3) else 1

theorem four_upper_cost {j b e u : ℕ} (hj : 0 < j) (hb : j ≤ b) (hu : b ≤ u)
    (he : e ≤ u) (hr : j ≤ 2 → 4 ≤ b) :
    BlockCost 3 1 j b e u (fourUpper j) := by
  unfold BlockCost fourUpper
  split_ifs <;> omega

theorem five_total_cost {j b e u : ℕ} (hj : 0 < j) (hb : j ≤ b) (hu : b ≤ u)
    (he : e ≤ u) (h : j ≤ 3 → e = 0 ∨ 5 ≤ e) (hr : 3 ≤ b) :
    BlockCost 5 2 j b e u (fiveTotal j) := by
  unfold BlockCost fiveTotal
  split_ifs <;> omega

theorem cube_total_cost {j b e u : ℕ} (hj : 0 < j) (hb : j ≤ b) (hu : b ≤ u)
    (he : e ≤ u) (h : j ≤ 5 → 3 ∣ e) (hr : 3 ≤ b) :
    BlockCost 3 1 j b e u (cubeTotal j) := by
  unfold BlockCost cubeTotal
  split_ifs <;> omega

theorem cube_upper_cost {j b e u : ℕ} (hj : 0 < j) (hb : j ≤ b) (hu : b ≤ u)
    (he : e ≤ u) (h : j ≤ 3 → e = 0 ∨ 3 ≤ e) (hr : j ≤ 13 → 3 ∣ b) :
    BlockCost 4 1 j b e u (cubeUpper j) := by
  unfold BlockCost cubeUpper
  split_ifs <;> omega

def coeffNum (w : ℕ → ℕ) : ℕ :=
  (∑ j ∈ Icc 1 13, w j * (360360 / (j*(j+1)))) + w 14 * (360360/14)

theorem mixed_coefficients :
    (∀ j ∈ Icc 1 13, j*(j+1) ∣ (360360 : ℕ)) ∧ 14 ∣ (360360 : ℕ) ∧
    (∀ j : ℕ, 14 ≤ j → fourUpper j = 0 ∧ fiveTotal j = 0 ∧
          cubeTotal j = 1 ∧ cubeUpper j = 1) ∧
    100*coeffNum fourUpper > 201*3*360360 ∧
    100*coeffNum fiveTotal > 201*5*360360 ∧
    100*coeffNum cubeTotal > 201*3*360360 ∧
    100*coeffNum cubeUpper > 201*4*360360 := by
  refine ⟨by decide +kernel, by decide, ?_, by decide +kernel⟩
  intro j hj
  unfold fourUpper fiveTotal cubeTotal cubeUpper
  split_ifs <;> omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.four_upper_cost
#print axioms Erdos1108.Spectral.five_total_cost
#print axioms Erdos1108.Spectral.cube_total_cost
#print axioms Erdos1108.Spectral.cube_upper_cost
#print axioms Erdos1108.Spectral.mixed_coefficients
