module
public import PowerWidth
import all ShiftWidth
import all ShiftEndpoint

@[expose] public section
namespace Erdos1108.Spectral
open Real Finset

/-- c may vary up to a fixed bound C or satisfy a linear bound in n.
The set S has no prescribed cardinality. -/
def clusterValues (C r : ℕ) (P : ℕ → Prop) : Set ℕ :=
  {v | P v ∧ ∃ (n N c : ℕ) (S : Finset ℕ), 0 < n ∧ 0 < c ∧ (c ≤ C ∨ 3*c+8 ≤ n) ∧
    S.Nonempty ∧ (∀ i ∈ S, n ≤ i ∧ i ≤ N) ∧ 100*N ≤ r*n ∧
    v = (∑ i ∈ S, i.factorial)+c}

private theorem finite_from_gap {r : ℕ} (hr : r ≤ 200) (C : ℕ) (P : ℕ → Prop)
    (gap : ∀ {n N c : ℕ} {S : Finset ℕ},
      10^18 ≤ n → 220 ≤ log n → 0 < c → 3*c+8 ≤ n →
      S.Nonempty → (∀ i ∈ S, n ≤ i ∧ i ≤ N) →
      P ((∑ i ∈ S, i.factorial)+c) → r*n < 100*N) :
    (clusterValues C r P).Finite := by
  let B := 2*(10^96+3*C+8)
  apply (Set.finite_Iic (2*B.factorial + B)).subset
  rintro v ⟨hv,n,N,c,S,hn,hc,hc',hne,hs,hw,rfl⟩
  have hsmall : n < 10^96+3*C+8 := by
    by_contra! h
    have hlog : 220 ≤ log n := by
      have h16 : (1000000:ℝ)^16 ≤ n := by exact_mod_cast (show 1000000^16 ≤ n by omega)
      have hl := Real.log_le_log (by norm_num) h16
      rw [Real.log_pow] at hl
      norm_num at hl
      linarith only [hl,log_million.1]
    exact (not_lt_of_ge hw) (gap (by omega) hlog hc (by omega) hne hs hv)
  have hN : N ≤ B := by
    have h2 := Nat.mul_le_mul_right n hr
    unfold B
    omega
  have hsub : S ⊆ range (B+1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((hs j hj).2.trans hN))
  exact Nat.add_le_add
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans
      (factorial_series (N := B) (by unfold B; omega)))
    (by unfold B; omega)

theorem square_cluster_of_pair (h : PairEstimate) (C : ℕ) :
    (clusterValues C 109 (fun v => ∃ y : ℕ, v = y^2)).Finite := by
  apply finite_from_gap (by decide)
  rintro n N c S hn hl hc hs hne hr ⟨y,he⟩
  exact (gaps_of_pair h (by omega) hc hs hne hr he).2 (by linarith only [hl])

theorem powerful_cluster_of_estimate (h : PowerfulEstimate) (C : ℕ) :
    (clusterValues C 103 (fun v => ∀ p ∈ v.primeFactors, p^2 ∣ v)).Finite := by
  apply finite_from_gap (by decide)
  intro n N c S hn hl hc hs hne hr hp
  exact (power_gaps_of_estimate h hn hc hs hne hr hp).2 hl

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.square_cluster_of_pair
#print axioms Erdos1108.Spectral.powerful_cluster_of_estimate
