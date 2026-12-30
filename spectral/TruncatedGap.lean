module
public import TruncatedShift
import all ShiftEndpoint
import all ShiftWidth
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

private theorem lower_log {b N : ℕ} (hb : 1 ≤ b) (hN : 1 ≤ N) :
    b * log N - N ≤ log (b.factorial:ℝ) := by
  have hx : (0:ℝ) < b := by exact_mod_cast hb
  have hy : (0:ℝ) < N := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at hh
  linarith only [hh,fact_log b]

/-- The low part P is positive. The part T between b and N can be zero. -/
theorem joint_gap {N m b w P T : ℕ} (hn : 2000 ≤ N) (hmb : m < b) (hbn : b ≤ N)
    (hp : 0 < P) (hu : P ≤ 2*N^m) (hd : b.factorial ∣ T)
    (hle : P+T ≤ N.factorial) (hw : 0 < w) (hj : JointFull N w (P+T)) :
    ((b-m:ℕ):ℝ) * log N < 41*N + 29*log w := by
  obtain ⟨A,ha,hdiv,hlog⟩ := joint_factor (by omega : 0 < P+T) hle hw hj
  have hd' := (Nat.factorial_dvd_factorial hbn).trans hdiv
  rw [Nat.mul_add] at hd'
  have hb := (Nat.dvd_add_left (dvd_mul_of_dvd_right hd A)).mp hd'
  have hpos := Nat.factorial_pos b
  have h1 := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < b.factorial)
    (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos ha hp) hb :
      (b.factorial:ℝ) ≤ (A:ℝ) * P)
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  have h2 := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < P)
    (by exact_mod_cast hu : (P:ℝ) ≤ 2*(N:ℝ)^m)
  rw [Real.log_mul (by norm_num) (by positivity),log_pow] at h2
  have h3 : (2000:ℝ) ≤ N := by exact_mod_cast hn
  have h4 := Real.log_nonneg (by exact_mod_cast hw : (1:ℝ) ≤ w)
  have h5 := lower_log (b:=b) (N:=N) (by omega) (by omega)
  rw [Nat.cast_sub hmb.le]
  linarith only [h1,h2,h3,h4,h5,hlog,Real.log_two_lt_d9]

/-- Every gap in the support, including the gap up to the last index.
The two hypotheses on prime orders concern the complete sum and the sum
obtained by deleting N!. There is no bound on the number of indices. -/
theorem joint_gap_set {N m b w : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hmb : m < b) (hbn : b ≤ N)
    (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hgap : ∀ i ∈ S, i ≤ m ∨ b ≤ i)
    (hw : 0 < w) (hj : JointFull N w (∑ i ∈ S, i.factorial)) :
    ((b-m:ℕ):ℝ) * log N < 41*N + 29*log w := by
  let L := S.filter (fun i => i ≤ m)
  let H := S.filter (fun i => ¬i ≤ m)
  have hP : 0 < ∑ i ∈ L, i.factorial := sum_pos (fun i _ => Nat.factorial_pos i)
    ⟨m,mem_filter.mpr ⟨hs,le_rfl⟩⟩
  have hsub : L ⊆ range (m+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have hu : ∑ i ∈ L, i.factorial ≤ 2*N^m := calc
    _ ≤ ∑ i ∈ range (m+1), i.factorial :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2*m.factorial := factorial_series hm
    _ ≤ 2*N^m := Nat.mul_le_mul_left 2
      ((Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) m))
  have hd : b.factorial ∣ ∑ i ∈ H, i.factorial := by
    apply dvd_sum
    intro i hi
    have hh := mem_filter.mp hi
    exact Nat.factorial_dvd_factorial ((hgap i hh.1).resolve_left hh.2)
  have he : (∑ i ∈ L, i.factorial) + (∑ i ∈ H, i.factorial) =
      ∑ i ∈ S, i.factorial := sum_filter_add_sum_filter_not S _ _
  have hle : ∑ i ∈ S, i.factorial ≤ N.factorial := by
    have hsv : S ⊆ range (N-1+1) := by
      intro i hi
      rw [mem_range]
      have := ht i hi
      omega
    calc
      _ ≤ ∑ i ∈ range (N-1+1), i.factorial :=
        sum_le_sum_of_subset_of_nonneg hsv (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2*(N-1).factorial := factorial_series (by omega)
      _ ≤ N*(N-1).factorial := Nat.mul_le_mul_right _ (by omega)
      _ = N.factorial := by
        conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ N by omega), Nat.factorial_succ]
        rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
  exact joint_gap hn hmb hbn hP hu hd (he.symm ▸ hle) hw (he.symm ▸ hj)

private theorem large_power {z k N w : ℕ} (hz : 0 < z) (hk : 3 ≤ k) :
    LargeFull N w 3 (z^k) := by
  intro p hp _ _ h
  have hdiv := hp.dvd_of_dvd_pow h
  have he := hp.factorization_pos_of_dvd hz.ne' hdiv
  rw [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul]
  exact hk.trans (Nat.le_mul_of_pos_right _ he)

private theorem large_powerful {z N w : ℕ} (hz : 0 < z)
    (h : ∀ p ∈ z.primeFactors, p^2 ∣ z) : LargeFull N w 2 z := by
  intro p hp _ _ hd
  exact (hp.pow_dvd_iff_le_factorization hz.ne').mp
    (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hz.ne'⟩))

/-- If the full sum is a power of exponent at least three and the prefix
is powerful, every internal gap is small. -/
theorem high_power_gaps {N m b y k : ℕ} {S : Finset ℕ}
    (hn : 2000 ≤ N) (hm : 1 ≤ m) (hmb : m < b) (hbn : b ≤ N)
    (hs : m ∈ S) (ht : ∀ i ∈ S, i < N)
    (hgap : ∀ i ∈ S, i ≤ m ∨ b ≤ i)
    (hp : ∀ p ∈ (∑ i ∈ S, i.factorial).primeFactors, p^2 ∣ ∑ i ∈ S, i.factorial)
    (hk : 3 ≤ k) (he : N.factorial + (∑ i ∈ S, i.factorial) = y^k) :
    ((b-m:ℕ):ℝ) * log N < 41*N := by
  have hc : 0 < ∑ i ∈ S, i.factorial :=
    sum_pos (fun i _ => Nat.factorial_pos i) ⟨m,hs⟩
  have hy : 0 < y := by
    by_contra! h
    rw [show y = 0 by omega,zero_pow (by omega : k ≠ 0)] at he
    omega
  have hj : JointFull N 1 (∑ i ∈ S, i.factorial) := by
    refine Or.inl ⟨large_powerful hc hp,?_⟩
    rw [he]
    exact large_power hy hk
  have hh := joint_gap_set hn hm hmb hbn hs ht hgap (by decide) hj
  simpa using hh

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.joint_gap
#print axioms Erdos1108.Spectral.joint_gap_set
#print axioms Erdos1108.Spectral.high_power_gaps
