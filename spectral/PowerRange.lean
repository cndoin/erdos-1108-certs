module
public import SlowRatio
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1108.Spectral

/-- Lattice dimensions are normalized by the unit simplex volume.
Both the merged and unmerged cases allow a strict size margin. -/
theorem power_range_budget {a b g h q : ℝ} {d : ℕ} (hd : d = 2 ∨ d = 3)
    (ha : a ≤ 3003^d) (hb : b ≤ 4203^d) (hg : 3749^d ≤ g) (hh : 3504^d ≤ h)
    (hq : 3 ≤ q) :
    (b-a < 2*(g-a) ∧ (40:ℝ)*3750 < 39*(3000 + 1200*(3/4))) ∧
    (b-a < q*(h-a) ∧ (40:ℝ)*3505 < 39*(3000 + 1200*(1/2))) := by
  rcases hd with rfl | rfl
  · have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ h-a by linarith only [hh,ha])
    constructor <;> constructor <;> linarith only [ha,hb,hg,hh,hm]
  · have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ h-a by linarith only [hh,ha])
    constructor <;> constructor <;> linarith only [ha,hb,hg,hh,hm]

/-- One of the two available floor values avoids zero modulo L. -/
theorem floor_alternative {L v : ℤ} (m n u : ℤ) (hv : ¬L ∣ v) :
    ¬L ∣ v*n-u*m ∨ ¬L ∣ v*(n+1)-u*m := by
  by_cases h : L ∣ v*n-u*m
  · right
    intro hh
    apply hv
    convert dvd_sub hh h using 1
    ring
  · exact Or.inl h

/-- Once the second and third exponent difference is a nonzero small
multiple of (-u,v), the first exponents can be arbitrary. -/
theorem separate_orders {i j k i' j' k' u v l L m n : ℤ}
    (hp : Prime L) (hl : ¬L ∣ l) (he : ¬L ∣ v*n-u*m)
    (hj : j'-j = -l*u) (hk : k'-k = l*v) :
    L*i'+j'*m+k'*n ≠ L*i+j*m+k*n := by
  intro h
  have hb : j' = j + -l*u := by omega
  have hc : k' = k + l*v := by omega
  rw [hb,hc] at h
  have hm : L ∣ l*(v*n-u*m) := by
    refine ⟨i-i',?_⟩
    linarith only [h]
  exact he ((hp.dvd_or_dvd hm).resolve_left hl)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.power_range_budget
#print axioms Erdos1108.Spectral.floor_alternative
#print axioms Erdos1108.Spectral.separate_orders
