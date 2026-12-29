module
public import TruncatedHeight
import all ArbitraryShift
import all ShiftEndpoint
import BrocardBound
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- A multiplicity bound outside the primes up to N and the primes of w. -/
def LargeFull (N w k F : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → N < p → ¬p ∣ w → p ∣ F → k ≤ F.factorization p

/-- One side is powerful and the other is 3-full, away from the exception set. -/
def JointFull (N w c : ℕ) : Prop :=
  (LargeFull N w 2 c ∧ LargeFull N w 3 (N.factorial+c)) ∨
  (LargeFull N w 2 (N.factorial+c) ∧ LargeFull N w 3 c)

private theorem strip_small {N w k d T : ℕ} (hT : 0 < T) (hd : 0 < d)
    (hdn : d ∣ N.factorial) (hf : LargeFull N w k (d*T)) (p : Nat.Primes)
    (hp : ¬p.val ∣ primorial N * w) (ht : p.val ∣ T) : k ≤ T.factorization p.val := by
  have hlarge : N < p.val := by
    by_contra! h
    exact hp (dvd_mul_of_dvd_left (p.property.dvd_primorial_iff.mpr h) w)
  have hw : ¬p.val ∣ w := fun h => hp (dvd_mul_of_dvd_right h _)
  have hnd : ¬p.val ∣ d := fun h =>
    (not_le.mpr hlarge) (p.property.dvd_factorial.mp (h.trans hdn))
  have hh := hf _ p.property hlarge hw (dvd_mul_of_dvd_right ht _)
  rwa [Nat.factorization_mul hd.ne' hT.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hh

private theorem after_split {N A J C d w : ℕ} (h : PrimitiveSum A J C)
    (hw : 0 < w) (hd : 0 < d) (he : N.factorial = d*A)
    (hj : LargeFull N w 2 (d*J)) (hc : LargeFull N w 3 (d*C))
    (ht : max A (max J C) ≤ 2*A) :
    0.092 * log A < 3.598 * N + 2.592 * log w + 82 := by
  have hpr : 0 < primorial N := primorial_pos N
  have hdn : d ∣ N.factorial := ⟨_,he⟩
  have hb := truncated_height brocard_global h (Nat.mul_pos hpr hw) (by
    intro p hp
    refine ⟨?_,?_,strip_small h.c_pos hd hdn hc p hp⟩
    · intro hpa
      have hn : p.val ∣ N.factorial := he.symm ▸ dvd_mul_of_dvd_right hpa d
      exact hp (dvd_mul_of_dvd_left
        (p.property.dvd_primorial_iff.mpr (p.property.dvd_factorial.mp hn)) w)
    · intro hone
      have hdiv : p.val ∣ J := by
        by_contra hh
        rw [Nat.factorization_eq_zero_of_not_dvd hh] at hone
        omega
      have := strip_small h.b_pos hd hdn hj p hp hdiv
      omega)
  have ha := h.a_pos
  have hu : logHt A J C ≤ log 2 + log A := by
    have hpos : 0 < max A (max J C) := ha.trans_le (le_max_left ..)
    have hl := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < (max A (max J C):ℕ))
      (by exact_mod_cast ht : ((max A (max J C):ℕ):ℝ) ≤ 2*(A:ℝ))
    rwa [Real.log_mul (by norm_num) (by positivity)] at hl
  have ha0 := Real.log_nonneg (by exact_mod_cast ha : (1:ℝ) ≤ A)
  have hu' : max (logHt A J C/3) 10 ≤ log A / 3 + log 2 / 3 + 10 := by
    exact max_le (by linarith only [hu]) (by linarith only [ha0, Real.log_two_gt_d9])
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hb
  linarith only [hb,hu',log_primorial N,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) N]

/-- A factorial cannot be far from a simultaneous 2-full and 3-full pair
unless most of the factorial cancels against the lower sum. -/
theorem joint_factor {N c w : ℕ} (hc : 0 < c) (hle : c ≤ N.factorial)
    (hw : 0 < w) (hj : JointFull N w c) :
    ∃ A : ℕ, 0 < A ∧ N.factorial ∣ A*c ∧
      0.092 * log A < 3.598 * N + 2.592 * log w + 82 := by
  obtain ⟨d,A,B,hd,ha,hB,he,hc',hcop⟩ := remove_gcd (Nat.factorial_pos N) hc
  have ht : B ≤ A := by
    rw [he,hc'] at hle
    exact Nat.le_of_mul_le_mul_left hle hd
  refine ⟨A,ha,⟨B,?_⟩,?_⟩
  · rw [hc',he]
    ring
  unfold JointFull at hj
  rw [he,hc',← Nat.mul_add] at hj
  rcases hj with h | h
  · have hprim : PrimitiveSum A B (A+B) :=
      ⟨ha,hB,by omega,hcop,(Nat.coprime_add_self_left.mpr hcop).symm,
        Nat.coprime_self_add_right.mpr hcop,Or.inr (Or.inr rfl)⟩
    exact after_split hprim hw hd he h.1 h.2 (by omega)
  · have hprim : PrimitiveSum A (A+B) B :=
      ⟨ha,by omega,hB,Nat.coprime_self_add_right.mpr hcop,
        Nat.coprime_add_self_left.mpr hcop,hcop,Or.inr (Or.inl rfl)⟩
    exact after_split hprim hw hd he h.1 h.2 (by omega)

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.joint_factor
