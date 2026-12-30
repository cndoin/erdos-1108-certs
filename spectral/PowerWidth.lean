module
public import PowerCore
public import ShiftWidth
import all ShiftWidth
import all ShiftEndpoint

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

/-- Use exactly the prime-factor predicate in Erdos1108Certs.Core.IsPowerful. -/
theorem powerful_indices_of_estimate (h : PowerfulEstimate) {c : ℕ} (hc : 0 < c) :
    Set.Finite {n : ℕ | ∀ p ∈ (n.factorial+c).primeFactors, p^2 ∣ n.factorial+c} := by
  apply (Set.finite_Iio (max (10^18) (3*c+8))).subset
  intro n hp
  change n < max (10^18) (3*c+8)
  apply lt_max_iff.mpr
  exact powerful_cutoff_of_estimate h hc (fun p hpr hd =>
    hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩))

theorem power_width_of_estimate (h : PowerfulEstimate) {n N c : ℕ} {S : Finset ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hs : 3*c+8 ≤ n)
    (hne : S.Nonempty) (hr : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (hp : ∀ p ∈ ((∑ i ∈ S, i.factorial)+c).primeFactors, p^2 ∣ (∑ i ∈ S, i.factorial)+c) :
    (0.092 * log n - 3.7) * n < 2.5 * (log 2 + ((N-n:ℕ):ℝ) * log N) := by
  obtain ⟨i,hi⟩ := hne
  have hnN := (hr i hi).1.trans (hr i hi).2
  have hN : 0 < N := by omega
  obtain ⟨Q,hq,hf,hu⟩ := normalize_suffix (by omega : 1 ≤ n) ⟨i,hi⟩ hr
  rw [hf] at hp
  have hg := powerful_growth_of_estimate h hn hc hq hs (fun p hpr hd =>
    hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩))
  apply hg.trans_le
  have hu' : (Q:ℝ) ≤ 2 * (N:ℝ)^(N-n) := by exact_mod_cast hu
  have hl := Real.log_le_log (by positivity) hu'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

theorem power_gaps_of_estimate (h : PowerfulEstimate) {n N c : ℕ} {S : Finset ℕ}
    (hbig : 10^18 ≤ n) (hc : 0 < c) (hs : 3*c+8 ≤ n)
    (hne : S.Nonempty) (hr : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (hp : ∀ p ∈ ((∑ i ∈ S, i.factorial)+c).primeFactors, p^2 ∣ (∑ i ∈ S, i.factorial)+c) :
    1001*n < 1000*N ∧ (220 ≤ log n → 103*n < 100*N) := by
  have hn : 1000000 ≤ n := by omega
  obtain ⟨i,hi⟩ := hne
  have hnN := (hr i hi).1.trans (hr i hi).2
  by_cases hlge : 103*n < 100*N
  · exact ⟨by omega, fun _ => hlge⟩
  have hl := power_width_of_estimate h hn hc hs ⟨i,hi⟩ hr hp
  have hupper := narrow hn hnN (by omega)
  have hlog : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  constructor
  · by_contra! hclose
    have h1 : ((N-n:ℕ):ℝ) ≤ 0.001 * n := by
      have : 1000 * ((N-n:ℕ):ℝ) ≤ n := by exact_mod_cast (show 1000*(N-n) ≤ n by omega)
      linarith only [this]
    have hu := mul_le_mul h1 hupper hlog (by positivity)
    have h3 : (1000000:ℝ)^3 ≤ n := by exact_mod_cast (show 1000000^3 ≤ n by omega)
    have h4 := Real.log_le_log (by norm_num) h3
    rw [Real.log_pow] at h4
    norm_num at h4
    have h5 : 41.4 ≤ log n := by linarith only [log_million.1,h4]
    linarith only [hl,hu,hn',Real.log_two_lt_d9,mul_le_mul_of_nonneg_right h5 hnn]
  · intro h220
    have h3 : ((N-n:ℕ):ℝ) ≤ 0.03 * n := by
      have : 100 * ((N-n:ℕ):ℝ) ≤ 3 * n := by exact_mod_cast (show 100*(N-n) ≤ 3*n by omega)
      linarith only [this]
    have hu := mul_le_mul h3 hupper hlog (by positivity)
    linarith only [hl,hu,hn',Real.log_two_lt_d9,mul_le_mul_of_nonneg_right h220 hnn]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.powerful_indices_of_estimate
#print axioms Erdos1108.Spectral.power_width_of_estimate
#print axioms Erdos1108.Spectral.power_gaps_of_estimate
