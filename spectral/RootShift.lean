module
public import RootHeight
import all ArbitraryShift
import all ShiftEndpoint
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private theorem on_root {A J n Q d y k : ℕ} (hq : 0 < Q)
    (he : n.factorial * Q = d*A) (hy : 0 < y) (hk : 2 ≤ k)
    (hpow : d*J = y^k) (p : Nat.Primes) (hj : 0 < J.factorization p.val) :
    1 ≤ (primorial n * Q).factorization p.val ∨
      2 ≤ J.factorization p.val ∧ 1 ≤ y.factorization p.val := by
  by_cases pd : p.val ∣ d
  · left
    apply p.property.factorization_pos_of_dvd (mul_ne_zero (primorial_ne_zero n) hq.ne')
    have ht : p.val ∣ n.factorial * Q := he.symm ▸ dvd_mul_of_dvd_left pd A
    rcases p.property.dvd_mul.mp ht with hf | hq'
    · exact dvd_mul_of_dvd_left
        (p.property.dvd_primorial_iff.mpr ((p.property.dvd_factorial).mp hf)) _
    · exact dvd_mul_of_dvd_right hq' _
  right
  have hdj : d*J ≠ 0 := hpow.symm ▸ pow_ne_zero k hy.ne'
  obtain ⟨hd,hJ⟩ := mul_ne_zero_iff.mp hdj
  have hf := congrArg (fun a : ℕ => a.factorization p.val) hpow
  simp only [Nat.factorization_mul hd hJ, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd pd, zero_add] at hf
  have hb : 1 ≤ y.factorization p.val := by
    by_contra! h
    rw [show y.factorization p.val = 0 by omega, mul_zero] at hf
    omega
  exact ⟨hf.symm ▸ le_trans hk (Nat.le_mul_of_pos_right k hb),hb⟩

/-- No bound on the shift. The extra logarithm is the root, not the full power. -/
theorem root_shift_of_global (hg : Global Shape.Local) {n c Q y k : ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hq : 0 < Q) (hk : 2 ≤ k)
    (hp : n.factorial*Q+c = y^k) :
    (0.392 * log n - 3.77) * n < 2.035 * log Q + 2 * log c + 0.93 * log y := by
  have hy : 0 < y := by
    by_contra! h
    rw [show y = 0 by omega, zero_pow (by omega : k ≠ 0)] at hp
    omega
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hF : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hwlog := Real.log_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ y)
  have hclog := Real.log_nonneg (by exact_mod_cast hc : (1:ℝ) ≤ c)
  have hqlog := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ Q)
  by_cases hca : n.factorial*Q ≤ c
  · have hl := Real.log_le_log (mul_pos hF (by exact_mod_cast hq : (0:ℝ) < Q))
      (by exact_mod_cast hca : (n.factorial:ℝ)*Q ≤ c)
    rw [Real.log_mul hF.ne' (by positivity)] at hl
    linarith only [hl,hclog,hqlog,hwlog,hn',fact_log n]
  obtain ⟨d,A,C,hd,ha,hC,he,hec,hcop⟩ :=
    remove_gcd (Nat.mul_pos (Nat.factorial_pos n) hq) hc
  have hle : C ≤ A := by
    rw [he,hec] at hca
    exact Nat.le_of_mul_le_mul_left (by omega) hd
  have hprim : PrimitiveSum A (A+C) C :=
    ⟨ha,by omega,hC,Nat.coprime_self_add_right.mpr hcop,
      Nat.coprime_add_self_left.mpr hcop,hcop,Or.inr (Or.inl rfl)⟩
  rw [he, hec, ← Nat.mul_add] at hp
  have hb := root_height hg hprim (support hq he) (on_root hq he hy hk hp)
  rw [logHt,max_eq_left (show C ≤ A+C by omega),max_eq_right (show A ≤ A+C by omega)] at hb
  have hj : (0:ℝ) < ((A+C:ℕ):ℝ) := by positivity
  have hl := Real.log_le_log hj (by exact_mod_cast
    (show A+C ≤ 2*A by omega) : ((A+C:ℕ):ℝ) ≤ 2*A)
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have hmax : max (log ((A+C:ℕ):ℝ) / 3) 10 ≤ log ((A+C:ℕ):ℝ) / 3 + 10 := by
    have hpos := Real.log_nonneg (by exact_mod_cast (show 1 ≤ A+C by omega) :
      (1:ℝ) ≤ ((A+C:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hpos])
  have hf := congrArg (fun t : ℕ => log (t:ℝ)) he
  simp only [Nat.cast_mul] at hf
  rw [Real.log_mul hF.ne' (by positivity),Real.log_mul (by positivity) (by positivity)] at hf
  have he' := congrArg (fun t : ℕ => log (t:ℝ)) hec
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at he'
  have hpri : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [Nat.cast_mul,Real.log_mul hpri.ne' (by positivity)] at hb
  have hdlog := Real.log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
  linarith only [hb,hf,he',hl,hmax,hdlog,hn',fact_log n,log_primorial n,Real.log_two_lt_d9]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.root_shift_of_global
