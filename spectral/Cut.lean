module
public import ArbitraryShift
import all ShiftWidth
import all ShiftEndpoint
import BrocardBound

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

/-- Split a sum into a nonempty low part and a nonempty high part.
There is no bound on the number of summands in either part. -/
theorem cut_bound {m n N : ℕ} {P S : Finset ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hn : 1000000 ≤ n)
    (hP : P.Nonempty) (hlo : ∀ i ∈ P, i ≤ m)
    (hS : S.Nonempty) (hhi : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (hp : ∀ p ∈ (∑ i ∈ P ∪ S, i.factorial).primeFactors, p^2 ∣ ∑ i ∈ P ∪ S, i.factorial) :
    (0.092 * log n - 3.69) * n <
      4.5 * log 2 + (2*(m:ℝ) + 2.5*((N-n:ℕ):ℝ))*log N := by
  have hdis : Disjoint P S := by
    apply disjoint_left.mpr
    intro i hi hj
    have := hlo i hi
    have := (hhi i hj).1
    omega
  obtain ⟨i,hi⟩ := hS
  have hnN := (hhi i hi).1.trans (hhi i hi).2
  have hN : 0 < N := by omega
  let c := ∑ j ∈ P, j.factorial
  have hc : 0 < c := sum_pos (fun j _ => Nat.factorial_pos j) hP
  have hsub : P ⊆ range (m+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hlo j hj))
  have huc : c ≤ 2*N^m := calc
    c ≤ ∑ j ∈ range (m+1), j.factorial :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2*m.factorial := factorial_series hm
    _ ≤ 2*N^m := Nat.mul_le_mul_left 2
      ((Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) m))
  obtain ⟨Q,hq,hf,hu⟩ := normalize_suffix (by omega : 1 ≤ n) ⟨i,hi⟩ hhi
  rw [sum_union hdis,hf,Nat.add_comm] at hp
  have hw : Covers 1 (n.factorial*Q + c) := fun p h => Or.inl (hp p h)
  have hb := arbitrary_shift_of_global brocard_global hn hc hq (by decide) hw
  rw [Nat.cast_one,log_one] at hb
  have aux {a b : ℕ} (ha : 0 < a) (hle : a ≤ 2*N^b) :
      log a ≤ log 2 + b*log N := by
    have hu' : (a:ℝ) ≤ 2 * (N:ℝ)^b := by exact_mod_cast hle
    have hl := Real.log_le_log (by positivity) hu'
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  linarith only [hb,aux hc huc,aux hq hu]

theorem cut_gap {m n N : ℕ} {P S : Finset ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hn : 1000000 ≤ n) (hl : 310 ≤ log n)
    (hP : P.Nonempty) (hlo : ∀ i ∈ P, i ≤ m)
    (hS : S.Nonempty) (hhi : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (hp : ∀ p ∈ (∑ i ∈ P ∪ S, i.factorial).primeFactors, p^2 ∣ ∑ i ∈ P ∪ S, i.factorial) :
    4*n < 100*m + 125*(N-n) := by
  by_contra! h
  obtain ⟨i,hi⟩ := hS
  have hnN := (hhi i hi).1.trans (hhi i hi).2
  have hu := narrow hn hnN (by omega)
  have hc : 100*(m:ℝ) + 125*((N-n:ℕ):ℝ) ≤ 4*n := by exact_mod_cast h
  have hb : 2*(m:ℝ) + 2.5*((N-n:ℕ):ℝ) ≤ 0.08*n := by linarith only [hc]
  have hlog : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have ht := mul_le_mul hb hu hlog (by positivity)
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hlow := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)
  have hx := cut_bound hm hmn hn hP hlo ⟨i,hi⟩ hhi hp
  linarith only [hx,ht,hn',hlow,Real.log_two_lt_d9]

/-- When the upper block consists only of the largest index. -/
theorem penultimate_gap {m N : ℕ} {P : Finset ℕ}
    (hm : 1 ≤ m) (hmN : m < N) (hn : 1000000 ≤ N) (hl : 310 ≤ log N)
    (hP : P.Nonempty) (hlo : ∀ i ∈ P, i ≤ m)
    (hp : ∀ p ∈ (∑ i ∈ P ∪ {N}, i.factorial).primeFactors,
      p^2 ∣ ∑ i ∈ P ∪ {N}, i.factorial) : N < 25*m := by
  have hb := cut_gap (N:=N) hm hmN hn hl hP hlo (singleton_nonempty N)
    (by simp) hp
  omega

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.cut_bound
#print axioms Erdos1108.Spectral.cut_gap
#print axioms Erdos1108.Spectral.penultimate_gap
