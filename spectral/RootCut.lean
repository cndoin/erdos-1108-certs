module
public import RootShift
import all ShiftWidth
import all ShiftEndpoint
import BrocardBound

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

theorem root_shift {n c Q y k : ℕ}
    (hn : 1000000 ≤ n) (hc : 0 < c) (hq : 0 < Q) (hk : 2 ≤ k)
    (hp : n.factorial*Q+c = y^k) :
    (0.392 * log n - 3.77) * n < 2.035 * log Q + 2 * log c + 0.93 * log y :=
  root_shift_of_global brocard_global hn hc hq hk hp

/-- Split a sum into a nonempty low part and a nonempty high part.
There is no bound on the number of summands in either part. -/
theorem root_cut {m n N y k : ℕ} {P S : Finset ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hn : 1000000 ≤ n)
    (hP : P.Nonempty) (hlo : ∀ i ∈ P, i ≤ m)
    (hS : S.Nonempty) (hhi : ∀ i ∈ S, n ≤ i ∧ i ≤ N)
    (hk : 2 ≤ k) (hp : ∑ i ∈ P ∪ S, i.factorial = y^k) :
    (0.392 * log n - 3.77) * n <
      4.035 * log 2 + (2*(m:ℝ) + 2.035*((N-n:ℕ):ℝ))*log N + 0.93*log y := by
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
  have hb := root_shift hn hc hq hk hp
  have aux {a b : ℕ} (ha : 0 < a) (hle : a ≤ 2*N^b) :
      log a ≤ log 2 + b*log N := by
    have hu' : (a:ℝ) ≤ 2 * (N:ℝ)^b := by exact_mod_cast hle
    have hl := Real.log_le_log (by positivity) hu'
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  linarith only [hb,aux hc huc,aux hq hu]

/-- A bound for the final gap depending on the full exponent. -/
theorem root_penultimate {m N y k : ℕ} {P : Finset ℕ}
    (hm : 1 ≤ m) (hmN : m < N) (hn : 1000000 ≤ N) (hl : 310 ≤ log N)
    (hP : P.Nonempty) (hlo : ∀ i ∈ P, i ≤ m)
    (hk : 2 ≤ k) (hp : ∑ i ∈ P ∪ {N}, i.factorial = y^k) :
    379*k*N < 2000*k*m + 930*N := by
  have hb := root_cut (N:=N) hm hmN hn hP hlo (singleton_nonempty N)
    (by simp) hk hp
  rw [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero] at hb
  have hsub : P ∪ {N} ⊆ range (N+1) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h | h
    · have := hlo i h
      omega
    · simp only [mem_singleton] at h
      omega
  have hh : 0 < y^k := by
    rw [← hp]
    exact sum_pos (fun i _ => Nat.factorial_pos i) (hP.mono subset_union_left)
  have hu : y^k ≤ 2*N^N := calc
    y^k = ∑ i ∈ P ∪ {N}, i.factorial := hp.symm
    _ ≤ ∑ i ∈ range (N+1), i.factorial :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2*N.factorial := factorial_series (by omega)
    _ ≤ 2*N^N := Nat.mul_le_mul_left 2 (Nat.factorial_le_pow N)
  have hy := Real.log_le_log (show (0:ℝ) < (y:ℝ)^k by exact_mod_cast hh)
    (show (y:ℝ)^k ≤ 2*(N:ℝ)^N by exact_mod_cast hu)
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hy
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1000000:ℝ) ≤ N := by exact_mod_cast hn
  have h1 := mul_lt_mul_of_pos_right hb (by linarith : (0:ℝ) < k)
  have h2 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (k*N))
  push_cast at h2
  by_contra! h
  have h3 : 2000*(k:ℝ)*m + 930*N ≤ 379*(k:ℝ)*N := by exact_mod_cast h
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ log N)
  have h5 := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg k)
  have h6 := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg k)
  linarith only [h1,h2,h4,h5,h6,hy,hk',Real.log_two_lt_d9]

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.root_shift
#print axioms Erdos1108.Spectral.root_cut
#print axioms Erdos1108.Spectral.root_penultimate
