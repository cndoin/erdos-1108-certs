module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Polynomial

/-- If the vertical rise is 1 modulo the horizontal run then a
single edge has no internal lattice point. -/
theorem primitive_edge {n a b k : ℤ} (ha : 0 < a) (hb : a < n) :
    n*b ≠ a*(1+2*n*k) := by
  intro h
  have ht : n ∣ a := ⟨b-2*a*k,by linarith only [h]⟩
  have hu := Int.natAbs_le_of_dvd_ne_zero ht ha.ne'
  omega

/-- Two three-point edges with horizontal midpoints force even
total rise, regardless of the signs of the individual rises. -/
theorem odd_edge {a b c d x y u v : ℤ} (ha : 0 < a) (hc : 0 < c)
    (h1 : b*x = a*y) (h2 : d*u = c*v) (ho : ¬2 ∣ y+v) :
    b ≠ 2*a ∨ d ≠ 2*c := by
  by_contra! h
  apply ho
  have he : y = 2*x := by
    apply mul_left_cancel₀ ha.ne'
    rw [h.1] at h1
    linarith only [h1]
  have hf : v = 2*u := by
    apply mul_left_cancel₀ hc.ne'
    rw [h.2] at h2
    linarith only [h2]
  exact ⟨x+u,by rw [he,hf]; ring⟩

/-- After subtracting the possible double roots on a non-midpoint
trinomial edge the root count is at least the smaller gap. -/
theorem edge_width {a b : ℕ} (ha : 0 < a) (hb : a < b) (hne : b ≠ 2*a) :
    min a (b-a) ≤ b-2*Nat.gcd a b := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hl : g ∣ a := Nat.gcd_dvd_left _ _
  have hr : g ∣ b-a := Nat.dvd_sub (Nat.gcd_dvd_right _ _) hl
  have aux : ∀ j : ℕ, 0 < j → g ∣ j → j = g ∨ 2*g ≤ j := by
    intro j hj hd
    obtain ⟨t,rfl⟩ := hd
    have ht : t ≠ 0 := fun hh => by simp [hh] at hj
    by_cases he : t = 1
    · exact Or.inl (by rw [he,mul_one])
    · exact Or.inr (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))
  have := aux a ha hl
  have := aux (b-a) (by omega) hr
  change min a (b-a) ≤ b-2*g
  omega

/-- A product with multiplicities two and three has no simple
root, including after any specialization of its coefficients. -/
theorem mixed_multiple {K : Type} [Field K] {f g : K[X]} {x : K}
    (h : (f^2*g^3).eval x = 0) : (derivative (f^2*g^3)).eval x = 0 := by
  rw [eval_mul,eval_pow,eval_pow] at h
  rw [derivative_mul,derivative_pow,derivative_pow]
  rcases mul_eq_zero.mp h with hf|hg
  · simp [show f.eval x = 0 from Classical.byContradiction fun hn => pow_ne_zero 2 hn hf]
  · simp [show g.eval x = 0 from Classical.byContradiction fun hn => pow_ne_zero 3 hn hg]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.primitive_edge
#print axioms Erdos1108.Spectral.odd_edge
#print axioms Erdos1108.Spectral.edge_width
#print axioms Erdos1108.Spectral.mixed_multiple
