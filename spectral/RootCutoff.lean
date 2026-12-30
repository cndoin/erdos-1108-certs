module
public import ShiftHeight
import all ShiftEndpoint
import BrocardBound
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Real

theorem cube_square_scale {n u : ℕ} (hu : 0 < u) (hs : 6*u+8 ≤ n) :
    (4*u^2)^3 ∣ n.factorial := by
  have h1 : u ∣ u.factorial := Nat.dvd_factorial hu le_rfl
  have h2 : u^2 ∣ (u+u).factorial := by
    rw [sq]
    exact (mul_dvd_mul h1 h1).trans (Nat.factorial_mul_factorial_dvd_factorial_add u u)
  have h4 := (mul_dvd_mul h2 h2).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add (u+u) (u+u))
  have h6 := (mul_dvd_mul h4 h2).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add (u+u+(u+u)) (u+u))
  have hd := (mul_dvd_mul (by decide : 4^3 ∣ Nat.factorial 8) h6).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add 8 (u+u+(u+u)+(u+u)))
  rw [mul_pow, pow_succ (u^2) 2, sq (u^2)]
  exact hd.trans (Nat.factorial_dvd_factorial (by omega))

/-- An effective cutoff linear in the root of a square shift. -/
theorem square_root_cutoff {n u y : ℕ} (hu : 0 < u) (he : n.factorial+u^2 = y^2) :
    n < 1000000 ∨ n < 6*u+8 := by
  by_contra! h
  have hb := bound_of_pair (pair_of_global brocard_global) h.1 (pow_pos hu 2)
    (by decide : 0 < 1) (cube_square_scale hu h.2)
    (by simpa using he : n.factorial*1 + u^2 = y^2)
  rw [Nat.cast_one, log_one,show 4*u^2 = (2*u)^2 by ring, Nat.cast_pow,Real.log_pow] at hb
  have hv := Real.log_le_log (by positivity : (0:ℝ) < ((2*u:ℕ):ℝ))
    (by exact_mod_cast (show 2*u ≤ n+1 by omega) : ((2*u:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ))
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast h.1
  have ht := mul_le_mul_of_nonneg_right (log_index h.1) (Nat.cast_nonneg n)
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [hn',ht,hb,hv,log_succ_bound n]

/-- Every positive square shift in the [1,32] prefix table lies in this range. -/
theorem prefix_table_cutoff {n u y : ℕ} (hu : 0 < u) (hmax : u ≤ 1183893)
    (he : n.factorial+u^2 = y^2) : n < 7103366 := by
  have := square_root_cutoff hu he
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.cube_square_scale
#print axioms Erdos1108.Spectral.square_root_cutoff
#print axioms Erdos1108.Spectral.prefix_table_cutoff
