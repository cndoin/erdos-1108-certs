module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos1108.Spectral
open Finset

/-- Local cost, in units of one quarter of log p. -/
def cutCost (j : ℕ) : ℕ := min (3*j + if j = 1 then 4 else 0) (24-j)

/-- Either a prime is absent from a 24-full sum, or its order exceeds
that of the modulus by an amount paid for by the numerator. The bonus
when j = 1 and e = 0 is collected from the upper block. -/
theorem cut_cost (j e : ℕ) (he : e = 0 ∨ 24 ≤ e) :
    cutCost j + (if j = 0 ∧ 0 < e then 8 else 0) ≤
    3*(j-e) + (e-j) + (if j = 1 ∧ e = 0 then 4 else 0) := by
  unfold cutCost
  split_ifs <;> omega

/-- Exact summation with all denominators cleared by lcm(1,...,24).
This includes the division checks in every interval. -/
theorem cut_threshold :
    (∀ j ∈ Icc 1 23, j*(j+1) ∣ (5354228880 : ℕ)) ∧
    (∑ j ∈ Icc 1 23, cutCost j * (5354228880 / (j*(j+1)))) = 42962556459 ∧
    1000*42962556459 > 2006*4*(5354228880 : ℕ) := by
  decide +kernel

/-- Without using any information about order-one primes of the upper
block below the cut, use 48 and weight 19/24. -/
def bareCost (j : ℕ) : ℕ := min (19*j) (5*(48-j))

theorem bare_cost (j e : ℕ) (he : e = 0 ∨ 48 ≤ e) :
    bareCost j + (if j = 0 ∧ 0 < e then 48 else 0) ≤
    19*(j-e) + 5*(e-j) := by
  unfold bareCost
  split_ifs <;> omega

theorem bare_threshold :
    (∀ j ∈ Icc 1 47, j*(j+1) ∣ (442720643463713815200 : ℕ)) ∧
    (∑ j ∈ Icc 1 47, bareCost j * (442720643463713815200 / (j*(j+1)))) =
      21251145269865897057275 ∧
    100000*21251145269865897057275 > 200005*24*(442720643463713815200 : ℕ) := by
  decide +kernel

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.cut_cost
#print axioms Erdos1108.Spectral.cut_threshold
#print axioms Erdos1108.Spectral.bare_cost
#print axioms Erdos1108.Spectral.bare_threshold
