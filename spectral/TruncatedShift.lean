module
public import TruncatedHeight
public import Mathlib.NumberTheory.Primorial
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
    (hdn : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * w → ¬p.val ∣ d) (hf : LargeFull N w k (d*T)) (p : Nat.Primes)
    (hp : ¬p.val ∣ primorial N * w) (ht : p.val ∣ T) : k ≤ T.factorization p.val := by
  have hlarge : N < p.val := by
    by_contra! h
    exact hp (dvd_mul_of_dvd_left (p.property.dvd_primorial_iff.mpr h) w)
  have hw : ¬p.val ∣ w := fun h => hp (dvd_mul_of_dvd_right h _)
  have hnd : ¬p.val ∣ d := hdn p hp
  have hh := hf _ p.property hlarge hw (dvd_mul_of_dvd_right ht _)
  rwa [Nat.factorization_mul hd.ne' hT.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hh

private theorem after_split {N A J C d w R : ℕ} (h : PrimitiveSum A J C)
    (hw : 0 < w) (hd : 0 < d) (hr : 0 < R)
    (he : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * w → ¬p.val ∣ d*A)
    (hj : LargeFull N w 2 (d*J)) (hc : LargeFull N w 3 (d*C))
    (ht : max A (max J C) ≤ 2*R*A) :
    0.092 * log A < 3.598 * N + 2.592 * log w + 82 + log R := by
  have hpr : 0 < primorial N := primorial_pos N
  have hdn : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * w → ¬p.val ∣ d :=
    fun p hp hd' => he p hp (dvd_mul_of_dvd_left hd' _)
  have hb := truncated_height brocard_global h (Nat.mul_pos hpr hw) (by
    intro p hp
    refine ⟨?_,?_,strip_small h.c_pos hd hdn hc p hp⟩
    · intro hpa
      exact he p hp (dvd_mul_of_dvd_right hpa _)
    · intro hone
      have hdiv : p.val ∣ J := by
        by_contra hh
        rw [Nat.factorization_eq_zero_of_not_dvd hh] at hone
        omega
      have := strip_small h.b_pos hd hdn hj p hp hdiv
      omega)
  have ha := h.a_pos
  have hu : logHt A J C ≤ log 2 + log R + log A := by
    have hpos : 0 < max A (max J C) := ha.trans_le (le_max_left ..)
    have hl := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < (max A (max J C):ℕ))
      (by exact_mod_cast ht : ((max A (max J C):ℕ):ℝ) ≤ 2*R*(A:ℝ))
    rwa [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at hl
  have ha0 := Real.log_nonneg (by exact_mod_cast ha : (1:ℝ) ≤ A)
  have hr0 := Real.log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ R)
  have hu' : max (logHt A J C/3) 10 ≤ log A / 3 + log 2 / 3 + log R / 3 + 10 := by
    exact max_le (by linarith only [hu]) (by linarith only [ha0,hr0,Real.log_two_gt_d9])
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hb
  linarith only [hb,hu',log_primorial N,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) N]

/-- Two integers of controlled height whose difference is supported on
the exceptional primes. -/
theorem supported_pair {N c X R w : ℕ} (hc : 0 < c) (hX : 0 < X)
    (hr : 0 < R) (hle : X+c ≤ 2*R*X) (hw : 0 < w)
    (hs : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * w → ¬p.val ∣ X)
    (hj : (LargeFull N w 2 c ∧ LargeFull N w 3 (X+c)) ∨
          (LargeFull N w 2 (X+c) ∧ LargeFull N w 3 c)) :
    ∃ A : ℕ, 0 < A ∧ X ∣ A*c ∧
      0.092 * log A < 3.598 * N + 2.592 * log w + 82 + log R := by
  obtain ⟨d,A,B,hd,ha,hB,he,hc',hcop⟩ := remove_gcd hX hc
  have ht : A+B ≤ 2*R*A := by
    rw [he,hc',← Nat.mul_add] at hle
    apply Nat.le_of_mul_le_mul_left _ hd
    convert hle using 1
    ring
  rw [he] at hs
  refine ⟨A,ha,⟨B,?_⟩,?_⟩
  · rw [hc',he]
    ring
  rw [he,hc',← Nat.mul_add] at hj
  rcases hj with h | h
  · have hprim : PrimitiveSum A B (A+B) :=
      ⟨ha,hB,by omega,hcop,(Nat.coprime_add_self_left.mpr hcop).symm,
        Nat.coprime_self_add_right.mpr hcop,Or.inr (Or.inr rfl)⟩
    exact after_split hprim hw hd hr hs h.1 h.2 (by omega)
  · have hprim : PrimitiveSum A (A+B) B :=
      ⟨ha,by omega,hB,Nat.coprime_self_add_right.mpr hcop,
        Nat.coprime_add_self_left.mpr hcop,hcop,Or.inr (Or.inl rfl)⟩
    exact after_split hprim hw hd hr hs h.1 h.2 (by omega)

/-- A factorial cannot be far from a simultaneous 2-full and 3-full pair
unless most of the factorial cancels against the lower sum. -/
theorem joint_factor {N c w : ℕ} (hc : 0 < c) (hle : c ≤ N.factorial)
    (hw : 0 < w) (hj : JointFull N w c) :
    ∃ A : ℕ, 0 < A ∧ N.factorial ∣ A*c ∧
      0.092 * log A < 3.598 * N + 2.592 * log w + 82 := by
  have hs : ∀ p : Nat.Primes, ¬p.val ∣ primorial N * w → ¬p.val ∣ N.factorial :=
    fun p hp h => hp (dvd_mul_of_dvd_left
      (p.property.dvd_primorial_iff.mpr (p.property.dvd_factorial.mp h)) w)
  have ht := supported_pair hc (Nat.factorial_pos N) (by decide : 0 < 1) (by omega) hw hs hj
  simpa using ht

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.joint_factor
