module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1108.Spectral

/-- Reduction for a nonzero shift. We do not assume c is a square. -/
theorem multiple_to_neighbors {N c y : ℕ} (hN : 0 < N)
    (div : (4*c)^3 ∣ N) (eq : N + c = y^2) :
    ∃ x : ℕ, 0 < x ∧ N = 4*c * (x * (x+1)) := by
  obtain ⟨u, hu⟩ := div
  let d := (4*c)^2*u
  have hd : N = 4*c*d := by rw [hu]; unfold d; ring
  have hg : Nat.Coprime (4*d+1) c := by
    have h : c ∣ 4*d := ⟨64*c*u, by unfold d; ring⟩
    obtain ⟨r,hr⟩ := h
    rw [hr]
    simp
  have hf : (4*d+1)*c = y^2 := by rw [← eq, hd]; ring
  have hunit : IsUnit (GCDMonoid.gcd (4*d+1) c) := by
    change IsUnit (Nat.gcd (4*d+1) c)
    rw [hg.gcd_eq_one]
    exact isUnit_one
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hunit hf
  have hv1 : v = 2*(v/2)+1 := by
    have hmod : v^2 % 2 = 1 := by rw [← hv]; omega
    rw [sq, Nat.mul_mod] at hmod
    by_cases hh : v%2 = 0
    · simp [hh] at hmod
    · omega
  let x := v/2
  have hv2 : (2*x+1)^2 = 4*(x*(x+1))+1 := by ring
  have hx : d = x*(x+1) := by
    have := hv.trans ((congrArg (fun z : ℕ => z^2) hv1).trans hv2)
    omega
  refine ⟨x, ?_, hd.trans (by rw [hx])⟩
  by_contra! h
  have hx0 : x = 0 := by omega
  rw [hx0] at hx
  simp [hx] at hd
  omega

theorem shift_to_neighbors {n c y : ℕ}
    (div : (4*c)^3 ∣ n.factorial) (eq : n.factorial + c = y^2) :
    ∃ x : ℕ, 0 < x ∧ n.factorial = 4*c * (x * (x+1)) :=
  multiple_to_neighbors (Nat.factorial_pos n) div eq

/-- Three copies of c! and one copy of 8! fit inside (3c+8)!.
The spare factor gives 4^3 even if c is a power of two. -/
theorem cube_scale_dvd {n c : ℕ} (hc : 0 < c) (h : 3*c+8 ≤ n) :
    (4*c)^3 ∣ n.factorial := by
  have h1 : c ∣ c.factorial := Nat.dvd_factorial hc le_rfl
  have h2 := (mul_dvd_mul h1 h1).trans (Nat.factorial_mul_factorial_dvd_factorial_add c c)
  have h3 := (mul_dvd_mul h2 h1).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add (c+c) c)
  have h4 := (mul_dvd_mul (by decide : 4^3 ∣ Nat.factorial 8) h3).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add 8 (c+c+c))
  rw [mul_pow, pow_succ c 2, sq c]
  exact h4.trans (Nat.factorial_dvd_factorial (by omega))

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.multiple_to_neighbors
#print axioms Erdos1108.Spectral.shift_to_neighbors
#print axioms Erdos1108.Spectral.cube_scale_dvd
