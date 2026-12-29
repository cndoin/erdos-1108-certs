/-
Adapted from BrocardEndpoint.lean by Florent Tariolle, copyright 2026.
Apache-2.0, see LICENSE and NOTICE in this directory.
Extended to variable K and Q. Replaced the numerical tactic with log bounds in Mathlib.
-/
module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1108.Spectral
open Real

private theorem log_million : 13.8 ≤ log 1000000 ∧ log 1000000 ≤ 14 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2^20 / 1000000)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 1000000)
    (by norm_num : (1000000:ℝ) ≤ 2^20)
  rw [Real.log_pow] at h'
  norm_num at h h'
  constructor <;> linarith only [h,h',Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem log_index {n : ℕ} (hn : 1000000 ≤ n) : 13.8 ≤ log n :=
  log_million.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private theorem log_succ_bound (n : ℕ) : log ((n+1:ℕ):ℝ) ≤ 0.001*n + 14 := by
  have hv : 0 < ((n+1:ℕ):ℝ) := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hv (by norm_num : (0:ℝ) < 1000000))
  rw [Real.log_div hv.ne' (by norm_num), Nat.cast_add, Nat.cast_one] at ht
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [ht, log_million.2, Nat.cast_nonneg (α := ℝ) n]

theorem small_scale {n c : ℕ} (hn : 1000000 ≤ n) (hc : 0 < c) (h : 3*c+8 ≤ n) :
    20 * log ((4*c:ℕ):ℝ) ≤ n := by
  have hle : ((4*c:ℕ):ℝ) ≤ 2 * ((n+1:ℕ):ℝ) := by exact_mod_cast (show 4*c ≤ 2*(n+1) by omega)
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hn',hlog,Real.log_two_lt_d9,log_succ_bound n]

private theorem fact_log (n : ℕ) :
    (n:ℝ) * (log (n:ℝ) - 1) ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hv : 0 < (n:ℝ) + 1 := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hv hn')
    rw [Real.log_div hv.ne' hn'.ne'] at hb
    have hd := mul_le_mul_of_nonneg_right hb hn'.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne'] at hd
    rw [Nat.cast_succ]
    linarith only [hd, ih]

private theorem log_primorial (n : ℕ) :
    log (primorial n) ≤ 1.388 * n := by
  have hp : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hc : (primorial n:ℝ) ≤ (4:ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 4 ≤ (1.388 : ℝ) := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  rw [mul_comm (1.388:ℝ)]
  exact hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))

private theorem log_binomial (n : ℕ) :
    log ((n.choose (n/2) * (n+1):ℕ):ℝ) ≤ 0.695 * n + 14 := by
  have hp : (0:ℝ) < n.choose (n/2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hc : (n.choose (n/2):ℝ) ≤ (2:ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 2 ≤ (0.694 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have h2 := hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
  rw [Nat.cast_mul, Real.log_mul hp.ne' (by positivity)]
  linarith only [h2, log_succ_bound n]

/-- The additive cost of K is retained for use when c grows with n. -/
theorem multiplier_bound {n K Q x : ℕ} (hn : 1000000 ≤ n)
    (hx : 0 < x) (hk : 0 < K) (hq : 0 < Q)
    (he : n.factorial * Q = K * (x*(x+1)))
    (cost : 0.464 * (log x + log ((x+1:ℕ):ℝ)) ≤
      2 * (max (log ((x+1:ℕ):ℝ) / 3) 10 + 2.333) +
      0.928 * log ((primorial n * Q:ℕ):ℝ) +
      0.536 * log ((n.choose (n/2) * (n+1) * Q : ℕ):ℝ) + 1.392 * log 3) :
    (0.392 * log n - 5.375) * n < 4 * log Q + 0.392 * log K := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  have hj : (0:ℝ) < ((x+1:ℕ):ℝ) := by positivity
  have hb : (0:ℝ) < n.choose (n/2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hprim : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hf := congrArg (fun t : ℕ => log (t:ℝ)) he
  simp only [Nat.cast_mul] at hf
  rw [Real.log_mul hfac.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hp.ne' hj.ne'] at hf
  rw [Nat.cast_mul (primorial n) Q, Real.log_mul hprim.ne' (by positivity),
    Nat.cast_mul (n.choose (n/2)*(n+1)) Q,
    Real.log_mul (by rw [Nat.cast_mul]; positivity) (by positivity)] at cost
  have hmax : max (log ((x+1:ℕ):ℝ) / 3) 10 ≤ log ((x+1:ℕ):ℝ) / 3 + 10 := by
    have hpos := Real.log_nonneg (by exact_mod_cast Nat.succ_pos x : (1:ℝ) ≤ ((x+1:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hpos])
  have hg := Real.log_le_log hj
    (by exact_mod_cast (show x+1 ≤ 2*x by omega) : ((x+1:ℕ):ℝ) ≤ 2*x)
  rw [Real.log_mul (by norm_num) hp.ne'] at hg
  linarith only [hn',hf,hmax,hg,Real.log_two_lt_d9, fact_log n, log_primorial n,
    log_binomial n, cost, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.log_index
#print axioms Erdos1108.Spectral.small_scale
#print axioms Erdos1108.Spectral.multiplier_bound
