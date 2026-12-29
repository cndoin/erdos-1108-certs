module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section
namespace Erdos1108.Spectral

/-- Uniqueness of normalized roots in a truncated ring. For formal sums
modulo a positive weight cutoff the map is the constant coefficient. Every
element of its kernel is nilpotent, even without a uniform nilpotence index. -/
theorem normalized_cut_root {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hn : ∀ a, f a = 0 → IsNilpotent a)
    (q : ℕ) (hq : IsUnit (q : R)) (x y : R)
    (hx : f x = 1) (hy : f y = 1) (he : x ^ q = y ^ q) : x = y := by
  let d := ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)
  have hd : f (d - (q : R)) = 0 := by
    simp [d, map_sum, hx, hy]
  have hu : IsUnit d := by
    simpa using (hn _ hd).isUnit_add_right_of_commute hq (Commute.all _ _)
  have hz : d * (x - y) = d * 0 := by
    rw [mul_zero]
    exact (geom_sum₂_mul x y q).trans (sub_eq_zero.mpr he)
  exact sub_eq_zero.mp (hu.mul_left_cancel hz)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.normalized_cut_root
