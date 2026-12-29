module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- Indices are the orders in the modulus, upper block, full sum
and least common multiple, in that order. The term for b=e=u
returns the radical cost when the prime disappears on reduction. -/
def Balance (d c j b e u f : ℕ) : Prop :=
  c*e + f + (if j = 0 then 2*d else 0) ≤
    d*(u-j) + c*b + (if b = u ∧ e = u then 2*d else 0)
    + (if j = 0 ∧ u = 1 ∧ e = 0 then d else 0)
    + (if j = 1 ∧ b = 1 then 2*d else 0)

def fullWeight (j : ℕ) : ℕ :=
  if j = 1 then 33 else min (10*j) (3*max 1 (13-j))

def powerWeight (j : ℕ) : ℕ :=
  if j = 0 ∨ 36 ≤ j then 0 else if j = 1 then 10 else
  if j%12 = 0 then 4 else min (3*(j%12)) (12-j%12)

theorem full_balance {j b e u : ℕ} (hj : j ≤ b) (hb : b ≤ u) (he : e ≤ u)
    (h : e = 0 ∨ 13 ≤ e) : Balance 13 10 j b e u (fullWeight j) := by
  unfold Balance fullWeight
  split_ifs <;> omega

theorem power_balance {j b e u : ℕ} (hj : j ≤ b) (hb : b ≤ u) (he : e ≤ u)
    (h : 12 ∣ e) : Balance 4 3 j b e u (powerWeight j) := by
  unfold Balance powerWeight
  split_ifs <;> omega

theorem full_coefficient :
    (∀ j ∈ Icc 1 12, j*(j+1) ∣ (360360 : ℕ)) ∧
    (∀ j : ℕ, 13 ≤ j → fullWeight j = 3) ∧
    13 ∣ (360360 : ℕ) ∧
    (∑ j ∈ Icc 1 12, fullWeight j * (360360 / (j*(j+1)))) + 3*(360360/13) =
      9377901 ∧ 1000*9377901 > 2001*13*(360360 : ℕ) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro j hj
  unfold fullWeight
  split_ifs <;> omega

theorem power_coefficient :
    (∀ j ∈ Icc 1 35, j*(j+1) ∣ (144403552893600 : ℕ)) ∧
    (∑ j ∈ Icc 1 35, powerWeight j * (144403552893600 / (j*(j+1)))) =
      1157127241915161 ∧
    1000*1157127241915161 > 2003*4*(144403552893600 : ℕ) := by
  decide +kernel

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.full_balance
#print axioms Erdos1108.Spectral.power_balance
#print axioms Erdos1108.Spectral.full_coefficient
#print axioms Erdos1108.Spectral.power_coefficient
