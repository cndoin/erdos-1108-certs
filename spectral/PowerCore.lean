module
public import ShiftCore
import all ShiftEndpoint

@[expose] public section
namespace Erdos1108.Spectral
open Real

/-- A one-sided height estimate. Only the successor is required to be powerful. -/
def PowerfulEstimate : Prop :=
  ∀ {n c Q A : ℕ}, 30 ≤ n → 0 < c → 0 < Q → 0 < A →
    c^3 ∣ n.factorial → n.factorial * Q = c * A →
    (∀ p : ℕ, p.Prime → p ∣ A+1 → 2 ≤ (A+1).factorization p) →
    0.364 * log A ≤ max (log ((A+1:ℕ):ℝ) / 3) 10 + 3 +
      0.864 * log ((primorial n * Q:ℕ):ℝ) + 1.092 * log 3

theorem powerful_successor {c N : ℕ} (hc : 0 < c) (hn : 0 < N)
    (hd : c^3 ∣ N) (hp : ∀ p : ℕ, p.Prime → p ∣ N+c → p^2 ∣ N+c) :
    ∃ A : ℕ, 0 < A ∧ N = c*A ∧
      ∀ p : ℕ, p.Prime → p ∣ A+1 → 2 ≤ (A+1).factorization p := by
  obtain ⟨b,hb⟩ := hd
  let A := c^2*b
  have ha : N = c*A := by rw [hb]; unfold A; ring
  refine ⟨A, Nat.pos_of_ne_zero (fun e => ?_), ha, ?_⟩
  · rw [e, mul_zero] at ha
    omega
  intro p hpr hdiv
  have hcd : c ∣ A := dvd_mul_of_dvd_left (dvd_pow_self c (by decide : 2 ≠ 0)) b
  have hpc : ¬ p ∣ c := by
    intro h
    exact hpr.not_dvd_one ((Nat.dvd_add_right (h.trans hcd)).mp hdiv)
  have hN : N+c = c*(A+1) := by rw [ha]; ring
  rw [hN] at hp
  have h := hp p hpr (dvd_mul_of_dvd_right hdiv c)
  have hle := (hpr.pow_dvd_iff_le_factorization
    (mul_ne_zero hc.ne' (Nat.succ_ne_zero A))).mp h
  rwa [Nat.factorization_mul hc.ne' (Nat.succ_ne_zero A), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpc, zero_add] at hle

theorem powerful_growth_of_estimate (h : PowerfulEstimate) {n c Q : ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hq : 0 < Q)
    (hs : 3*c+8 ≤ n)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n.factorial * Q + c → p^2 ∣ n.factorial * Q + c) :
    (0.092 * log n - 3.7) * n < 2.5 * log Q := by
  have hd : c^3 ∣ n.factorial :=
    (pow_dvd_pow_of_dvd (dvd_mul_left c 4) 3).trans (cube_scale_dvd hc hs)
  obtain ⟨A,ha,he,hfull⟩ := powerful_successor hc (Nat.mul_pos (Nat.factorial_pos n) hq)
    (dvd_mul_of_dvd_left hd Q) hp
  have hb := h (by omega) hc hq ha hd he hfull
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hj : (0:ℝ) < ((A+1:ℕ):ℝ) := by positivity
  have hprim : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hf := congrArg (fun t : ℕ => log (t:ℝ)) he
  simp only [Nat.cast_mul] at hf
  rw [Real.log_mul hfac.ne' (by positivity), Real.log_mul (by positivity) ha'.ne'] at hf
  rw [Nat.cast_mul, Real.log_mul hprim.ne' (by positivity)] at hb
  have hmax : max (log ((A+1:ℕ):ℝ) / 3) 10 ≤ log ((A+1:ℕ):ℝ) / 3 + 10 := by
    have hpos := Real.log_nonneg (by exact_mod_cast Nat.succ_pos A : (1:ℝ) ≤ ((A+1:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hpos])
  have hg := Real.log_le_log hj
    (by exact_mod_cast (show A+1 ≤ 2*A by omega) : ((A+1:ℕ):ℝ) ≤ 2*A)
  rw [Real.log_mul (by norm_num) ha'.ne'] at hg
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hcl := Real.log_le_log (by exact_mod_cast hc : (0:ℝ) < c)
    (by exact_mod_cast (show c ≤ 4*c by omega) : (c:ℝ) ≤ ((4*c:ℕ):ℝ))
  linarith only [hb,hf,hg,hmax,hcl,hn',small_scale hn hc hs, fact_log n, log_primorial n,
    Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem powerful_cutoff_of_estimate (h : PowerfulEstimate) {n c : ℕ} (hc : 0 < c)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n.factorial + c → p^2 ∣ n.factorial + c) :
    n < 10^18 ∨ n < 3*c+8 := by
  by_contra! hbig
  have hn : 1000000 ≤ n := by omega
  have hg := powerful_growth_of_estimate h hn hc (by decide : 0 < 1) hbig.2 (by simpa using hp)
  rw [Nat.cast_one, log_one, mul_zero] at hg
  have hl : (1000000:ℝ)^3 ≤ n := by
    exact_mod_cast (show 1000000^3 ≤ n by omega)
  have hlog := Real.log_le_log (by norm_num) hl
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hr : 0 < 0.092 * log n - 3.7 := by linarith only [log_million.1,hlog]
  exact (not_lt_of_ge (mul_nonneg hr.le (Nat.cast_nonneg n))) hg

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.powerful_successor
#print axioms Erdos1108.Spectral.powerful_growth_of_estimate
#print axioms Erdos1108.Spectral.powerful_cutoff_of_estimate
