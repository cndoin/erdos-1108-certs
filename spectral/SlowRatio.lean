module
public import ComparableTail
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1108.Spectral

/-- Lattice dimensions are normalized by the unit simplex volume.
Both the merged and unmerged cases allow a strict size margin. -/
theorem slow_ratio_budget {a b g h q : ℝ} {d : ℕ} (hd : d = 2 ∨ d = 3)
    (ha : a ≤ 3003^d) (hb : b ≤ 3303^d) (hg : 3199^d ≤ g) (hh : 3124^d ≤ h)
    (hq : 3 ≤ q) :
    (b-a < 2*(g-a) ∧ (3200:ℝ) < 3000 + 300*(3/4)) ∧
    (b-a < q*(h-a) ∧ (3125:ℝ) < 3000 + 300*(1/2)) := by
  rcases hd with rfl | rfl
  · have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ h-a by linarith only [hh,ha])
    constructor <;> constructor <;> linarith only [ha,hb,hg,hh,hm]
  · have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ h-a by linarith only [hh,ha])
    constructor <;> constructor <;> linarith only [ha,hb,hg,hh,hm]

/-- Two exactly tied terms on a rational line have distinct orders
whenever the integer floor comparison differs from the limiting slope. -/
theorem projection_orders {i j k i' j' k' u v l B M L : ℤ}
    (hi : i'-i = -l*L) (hj : j'-j = -l*u) (hk : k'-k = l*v)
    (hl : l ≠ 0) (he : v*M-u*B ≠ L) :
    i'+j'*B+k'*M ≠ i+j*B+k*M := by
  have hh : i'+j'*B+k'*M - (i+j*B+k*M) = l*(v*M-u*B-L) := by
    have ha : i' = i + -l*L := by omega
    have hb : j' = j + -l*u := by omega
    have hc : k' = k + l*v := by omega
    rw [ha,hb,hc]
    ring
  exact sub_ne_zero.mp (hh.symm ▸ mul_ne_zero hl (sub_ne_zero.mpr he))

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.slow_ratio_budget
#print axioms Erdos1108.Spectral.projection_orders
