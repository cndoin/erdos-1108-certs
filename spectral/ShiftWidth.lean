module
public import ShiftCore
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

private theorem factorial_series {N : ℕ} (h : 1 ≤ N) :
    ∑ i ∈ range (N+1), i.factorial ≤ 2*N.factorial := by
  induction N, h using Nat.le_induction with
  | base => decide
  | succ N h ih =>
    rw [sum_range_succ]
    have hm : 2*N.factorial ≤ (N+1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem normalize_suffix {n N : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hne : S.Nonempty) (hs : ∀ i ∈ S, n ≤ i ∧ i ≤ N) :
    ∃ Q : ℕ, 0 < Q ∧ (∑ i ∈ S, i.factorial) = n.factorial * Q ∧ Q ≤ 2 * N^(N-n) := by
  obtain ⟨i,hi⟩ := hne
  have hnN := (hs i hi).1.trans (hs i hi).2
  have hp : 0 < ∑ j ∈ S, j.factorial :=
    sum_pos (fun j _ => Nat.factorial_pos j) ⟨i,hi⟩
  have hd : n.factorial ∣ ∑ j ∈ S, j.factorial :=
    Finset.dvd_sum (fun j hj => Nat.factorial_dvd_factorial (hs j hj).1)
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q, ?_, hQ, ?_⟩
  · by_contra! h
    rw [hQ, Nat.eq_zero_of_le_zero h, mul_zero] at hp
    omega
  have hsub : S ⊆ range (N+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hs j hj).2)
  have hfac := Nat.factorial_mul_descFactorial (Nat.sub_le N n)
  rw [Nat.sub_sub_self hnN] at hfac
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  calc
    n.factorial * Q = ∑ j ∈ S, j.factorial := hQ.symm
    _ ≤ ∑ j ∈ range (N+1), j.factorial :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2*N.factorial := factorial_series (hn.trans hnN)
    _ = n.factorial * (2 * N.descFactorial (N-n)) := by rw [← hfac]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow N (N-n)))

theorem width_of_pair (h : PairEstimate) {n N c y : ℕ} {S : Finset ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hs : 3*c+8 ≤ n)
    (hne : S.Nonempty) (hr : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (he : (∑ i ∈ S, i.factorial) + c = y^2) :
    (0.392 * log n - 5.4) * n < 4 * (log 2 + ((N-n:ℕ):ℝ) * log N) := by
  obtain ⟨i,hi⟩ := hne
  have hnN := (hr i hi).1.trans (hr i hi).2
  have hN : 0 < N := by omega
  obtain ⟨Q,hq,hf,hu⟩ := normalize_suffix (by omega : 1 ≤ n) ⟨i,hi⟩ hr
  rw [hf] at he
  apply (growth_of_pair h hn hc hq hs he).trans_le
  have hu' : (Q:ℝ) ≤ 2 * (N:ℝ)^(N-n) := by exact_mod_cast hu
  have hl := Real.log_le_log (by positivity) hu'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

private theorem narrow {n N : ℕ} (hn : 1000000 ≤ n) (h : n ≤ N)
    (hnr : 100*N ≤ 109*n) :
    log N ≤ log n + 0.1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  have hnr' : 100*(N:ℝ) ≤ 109*(n:ℝ) := by exact_mod_cast hnr
  have ht : (N:ℝ)/n ≤ 1.1 := (div_le_iff₀ hp).mpr (by linarith only [hnr',hp])
  linarith only [ht,hlog]

/-- At a million the guaranteed relative gap is already positive.
The same argument gives nine percent once log n reaches 170. -/
theorem gaps_of_pair (h : PairEstimate) {n N c y : ℕ} {S : Finset ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hs : 3*c+8 ≤ n)
    (hne : S.Nonempty) (hr : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (he : (∑ i ∈ S, i.factorial) + c = y^2) :
    10001*n < 10000*N ∧ (170 ≤ log n → 109*n < 100*N) := by
  obtain ⟨i,hi⟩ := hne
  have hnN := (hr i hi).1.trans (hr i hi).2
  by_cases hbig : 109*n < 100*N
  · exact ⟨by omega, fun _ => hbig⟩
  have hl := width_of_pair h hn hc hs ⟨i,hi⟩ hr he
  have hupper := narrow hn hnN (by omega)
  have hlog : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h9 : ((N-n:ℕ):ℝ) ≤ 0.09 * n := by
    have : 100 * ((N-n:ℕ):ℝ) ≤ 9 * n := by exact_mod_cast (show 100*(N-n) ≤ 9*n by omega)
    linarith only [this]
  constructor
  · by_contra! hclose
    have h1 : ((N-n:ℕ):ℝ) ≤ 0.0001 * n := by
      have : 10000 * ((N-n:ℕ):ℝ) ≤ n := by exact_mod_cast (show 10000*(N-n) ≤ n by omega)
      linarith only [this]
    have hu := mul_le_mul h1 hupper hlog (by positivity)
    linarith only [hl,hu,hn',Real.log_two_lt_d9,mul_le_mul_of_nonneg_right (log_index hn) hnn]
  · intro h170
    have hu := mul_le_mul h9 hupper hlog (by positivity)
    linarith only [hl,hu,hn',Real.log_two_lt_d9,mul_le_mul_of_nonneg_right h170 hnn]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.normalize_suffix
#print axioms Erdos1108.Spectral.width_of_pair
#print axioms Erdos1108.Spectral.gaps_of_pair
