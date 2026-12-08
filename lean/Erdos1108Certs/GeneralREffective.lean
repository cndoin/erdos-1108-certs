import Erdos1108Certs.AnalyticBridge

namespace Erdos1108

open scoped BigOperators

private theorem fact_min_dvd_factSum {S : Finset ℕ} (hS : S.Nonempty) :
    (S.min' hS).factorial ∣ factSum S := by
  unfold factSum
  exact Finset.dvd_sum fun s hs => Nat.factorial_dvd_factorial (Finset.min'_le S s hs)

private theorem fact_min_dvd_filter_factSum {S : Finset ℕ} (hS : S.Nonempty) (m : ℕ) :
    (S.min' hS).factorial ∣ factSum (S.filter (· ≤ m)) := by
  unfold factSum
  refine Finset.dvd_sum fun s hs => ?_
  exact Nat.factorial_dvd_factorial (Finset.min'_le S s (Finset.mem_filter.mp hs).1)

private theorem not_pow_two_dvd_fact_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n < 2 * p → ¬ p ^ 2 ∣ n.factorial
  | 0, _ => by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    simp only [Nat.factorial_zero] at hle
    nlinarith [hp.two_le]
  | n + 1, hlt => by
    have ih := not_pow_two_dvd_fact_of_lt hp n (by omega)
    intro h2
    rw [Nat.factorial_succ] at h2
    by_cases hpd : p ∣ n + 1
    · have heq : n + 1 = p := by
        rcases hpd with ⟨c, hc⟩
        have hc_pos : 1 ≤ c := by
          by_contra h0
          have hc0 : c = 0 := by omega
          rw [hc0, mul_zero] at hc
          omega
        have hc_lt : c < 2 := by nlinarith
        have hc1 : c = 1 := by omega
        rw [hc1, mul_one] at hc
        exact hc
      rw [heq, pow_two] at h2
      have hdvd_n : p ∣ n.factorial := (mul_dvd_mul_iff_left hp.ne_zero).mp h2
      have hle : p ≤ n := hp.dvd_factorial.mp hdvd_n
      omega
    · have hcop : Nat.Coprime (p ^ 2) (n + 1) :=
        ((hp.coprime_iff_not_dvd).mpr hpd).pow_left 2
      exact ih (hcop.dvd_of_dvd_mul_left h2)

private theorem prime_val_one_of_range {p n : ℕ} (hp : p.Prime) (hle : p ≤ n) (hlt : n < 2 * p) :
    n.factorial.factorization p = 1 := by
  have hdvd : p ∣ n.factorial := hp.dvd_factorial.mpr hle
  have hndvd : ¬ p ^ 2 ∣ n.factorial := not_pow_two_dvd_fact_of_lt hp n hlt
  have hge1 : 1 ≤ n.factorial.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp (by simpa [pow_one] using hdvd)
  have hlt2 : ¬ 2 ≤ n.factorial.factorization p := fun h =>
    hndvd ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr h)
  omega

/-- **General `r`-Term Prime-Locking Induction Engine:**
Let `S` be ANY nonempty finite set with `IsPowerful (factSum S)` and `n1 = S.min' hS ≥ 2`.
Split `S` at threshold `m ≥ n1` into prefix `S_le = S.filter (· ≤ m)` and tail `S_gt = S.filter (m < ·)`.
If a prime `p ≤ n1` satisfies `m < 2 * p` and `¬ p ∣ (factSum S_le / n1!)`, then the next element
`S_gt.min'` MUST satisfy `S_gt.min' < 2 * p`. -/
theorem general_r_next_term_bound {S : Finset ℕ} (hS : S.Nonempty) {m p : ℕ}
    (hp : p.Prime) (hpm : p ≤ S.min' hS) (hm2p : m < 2 * p) (hm_ge : S.min' hS ≤ m)
    (hndvd : ¬ p ∣ (factSum (S.filter (· ≤ m)) / (S.min' hS).factorial))
    (hpow : IsPowerful (factSum S))
    (hgt : (S.filter (m < ·)).Nonempty) :
    (S.filter (m < ·)).min' hgt < 2 * p := by
  by_contra hge
  have hge2p : 2 * p ≤ (S.filter (m < ·)).min' hgt := by omega
  set S_le := S.filter (· ≤ m)
  set S_gt := S.filter (m < ·)
  have hpart : factSum S = factSum S_le + factSum S_gt := by
    unfold factSum
    have hsum := Finset.sum_filter_add_sum_filter_not S (fun x => x ≤ m) Nat.factorial
    have heq : S.filter (fun x => ¬ x ≤ m) = S_gt := by
      ext x
      simp only [S_gt, Finset.mem_filter, not_le]
    rw [heq] at hsum
    exact hsum.symm
  have hgt_dvd : p ^ 2 ∣ factSum S_gt := by
    unfold factSum
    refine Finset.dvd_sum fun t ht => ?_
    have ht_ge : 2 * p ≤ t := le_trans hge2p (Finset.min'_le S_gt t ht)
    have hp2_dvd : p ^ 2 ∣ (2 * p).factorial := by
      have hp_ge2 : 2 ≤ p := hp.two_le
      have h1 : p ∣ p.factorial := hp.dvd_factorial.mpr le_rfl
      have h2 : p ∣ 2 * p := dvd_mul_left p 2
      have hmul : 2 * p = (2 * p - 1) + 1 := by omega
      have hle : p ≤ 2 * p - 1 := by omega
      rw [pow_two, hmul, Nat.factorial_succ, ← hmul]
      exact mul_dvd_mul h2 (dvd_trans h1 (Nat.factorial_dvd_factorial hle))
    exact dvd_trans hp2_dvd (Nat.factorial_dvd_factorial ht_ge)
  have hmin_mem : S.min' hS ∈ S_le := Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, hm_ge⟩
  have hle_pos : 0 < factSum S_le := factSum_pos ⟨S.min' hS, hmin_mem⟩
  have hfdvd : (S.min' hS).factorial ∣ factSum S_le := fact_min_dvd_filter_factSum hS m
  set A := factSum S_le / (S.min' hS).factorial
  have hA_mul : (S.min' hS).factorial * A = factSum S_le := Nat.mul_div_cancel' hfdvd
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd hle_pos hfdvd) (Nat.factorial_pos _)
  have hv_min : (S.min' hS).factorial.factorization p = 1 :=
    prime_val_one_of_range hp hpm (lt_of_le_of_lt hm_ge hm2p)
  have hv_A : A.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have hv_le : (factSum S_le).factorization p = 1 := by
    rw [← hA_mul, Nat.factorization_mul (Nat.factorial_ne_zero _) hA_pos.ne', Finsupp.add_apply,
      hv_min, hv_A, add_zero]
  have hp_le : p ∣ factSum S_le := by
    have := (hp.pow_dvd_iff_le_factorization hle_pos.ne').mpr (by omega : 1 ≤ (factSum S_le).factorization p)
    simpa using this
  have hp2_nle : ¬ p ^ 2 ∣ factSum S_le := by
    intro h2
    have := (hp.pow_dvd_iff_le_factorization hle_pos.ne').mp h2
    omega
  have hp_S : p ∣ factSum S := hpart ▸ dvd_add hp_le (dvd_trans (by rw [pow_two]; exact dvd_mul_left p p) hgt_dvd)
  have hp2_nS : ¬ p ^ 2 ∣ factSum S := by
    intro h2
    rw [hpart] at h2
    exact hp2_nle ((Nat.dvd_add_left hgt_dvd).mp h2)
  have hS_ne : factSum S ≠ 0 := (factSum_pos hS).ne'
  have hp_mem : p ∈ (factSum S).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_S, hS_ne⟩
  exact hp2_nS (hpow p hp_mem)

/-- **General `r`-Term Final Cofactor Divisibility:**
For ANY nonempty finite `S` with `IsPowerful (factSum S)`, every prime `q` with
`S.max' hS / 2 < q ≤ S.min' hS` (equivalently `q ≤ S.min' hS` and `S.max' hS < 2 * q`)
MUST divide the normalized cofactor `factSum S / (S.min' hS)!`. -/
theorem general_r_prime_dvd_final_cofactor {S : Finset ℕ} (hS : S.Nonempty) {q : ℕ}
    (hq : q.Prime) (hq_le : q ≤ S.min' hS) (hmax_lt : S.max' hS < 2 * q)
    (hpow : IsPowerful (factSum S)) :
    q ∣ (factSum S / (S.min' hS).factorial) := by
  by_contra hndvd
  have hfdvd : (S.min' hS).factorial ∣ factSum S := fact_min_dvd_factSum hS
  set A := factSum S / (S.min' hS).factorial
  have hA_mul : (S.min' hS).factorial * A = factSum S := Nat.mul_div_cancel' hfdvd
  have hS_pos : 0 < factSum S := factSum_pos hS
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd hS_pos hfdvd) (Nat.factorial_pos _)
  have hmin_le_max : S.min' hS ≤ S.max' hS := Finset.min'_le S _ (Finset.max'_mem S hS)
  have hv_min : (S.min' hS).factorial.factorization q = 1 :=
    prime_val_one_of_range hq hq_le (lt_of_le_of_lt hmin_le_max hmax_lt)
  have hv_A : A.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  have hv_S : (factSum S).factorization q = 1 := by
    rw [← hA_mul, Nat.factorization_mul (Nat.factorial_ne_zero _) hA_pos.ne', Finsupp.add_apply,
      hv_min, hv_A, add_zero]
  exact not_powerful_of_factorization_eq_one hq hv_S hpow

private theorem fact_le_fact_mul_pow' (a : ℕ) :
    ∀ k : ℕ, (a + k).factorial ≤ a.factorial * (a + k) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := fact_le_fact_mul_pow' a k
    calc
      (a + (k + 1)).factorial = (a + k + 1) * (a + k).factorial := by
        rw [← Nat.add_assoc, Nat.factorial_succ]
      _ ≤ (a + k + 1) * (a.factorial * (a + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + k + 1) * (a.factorial * (a + k + 1) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
      _ = a.factorial * (a + (k + 1)) ^ (k + 1) := by
        rw [← Nat.add_assoc, pow_succ']; ring

/-- Exact logarithmic upper bound on the general `r`-term normalized cofactor `factSum S / (min S)!`. -/
theorem general_r_log_cofactor_le {S : Finset ℕ} (hS : S.Nonempty) (hmin : 2 ≤ S.min' hS) :
    Real.log ((factSum S / (S.min' hS).factorial : ℕ) : ℝ) ≤
      ((S.max' hS - S.min' hS : ℕ) : ℝ) * Real.log (S.max' hS : ℝ) + Real.log (S.card : ℝ) := by
  set n1 := S.min' hS
  set nr := S.max' hS
  have h1r : n1 ≤ nr := Finset.min'_le S nr (Finset.max'_mem S hS)
  have hsum_le : factSum S ≤ S.card * nr.factorial := by
    unfold factSum
    calc
      ∑ s ∈ S, s.factorial ≤ ∑ _s ∈ S, nr.factorial :=
        Finset.sum_le_sum fun s hs => Nat.factorial_dvd_factorial (Finset.le_max' S s hs) |>
          Nat.le_of_dvd (Nat.factorial_pos nr)
      _ = S.card * nr.factorial := by rw [Finset.sum_const, smul_eq_mul]
  have hnr_le : nr.factorial ≤ n1.factorial * nr ^ (nr - n1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1r
    have h := fact_le_fact_mul_pow' n1 k
    rw [← hk] at h
    have hsub : nr - n1 = k := by omega
    rwa [hsub]
  have hdiv_le : factSum S / n1.factorial ≤ S.card * nr ^ (nr - n1) := by
    have hfdvd : n1.factorial ∣ factSum S := fact_min_dvd_factSum hS
    have hmul_eq : n1.factorial * (factSum S / n1.factorial) = factSum S :=
      Nat.mul_div_cancel' hfdvd
    have hbound : n1.factorial * (factSum S / n1.factorial) ≤
        n1.factorial * (S.card * nr ^ (nr - n1)) := by
      rw [hmul_eq]
      calc
        factSum S ≤ S.card * nr.factorial := hsum_le
        _ ≤ S.card * (n1.factorial * nr ^ (nr - n1)) := Nat.mul_le_mul_left _ hnr_le
        _ = n1.factorial * (S.card * nr ^ (nr - n1)) := by ring
    exact Nat.le_of_mul_le_mul_left hbound (Nat.factorial_pos n1)
  have hA_pos : 0 < factSum S / n1.factorial :=
    Nat.div_pos (Nat.le_of_dvd (factSum_pos hS) (fact_min_dvd_factSum hS)) (Nat.factorial_pos n1)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hnr_pos : (0 : ℝ) < (nr : ℝ) := by exact_mod_cast (show 0 < nr by omega)
  calc
    Real.log ((factSum S / n1.factorial : ℕ) : ℝ)
        ≤ Real.log ((S.card * nr ^ (nr - n1) : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hA_pos) (Nat.cast_le.mpr hdiv_le)
    _ = Real.log ((S.card : ℝ) * (nr : ℝ) ^ (nr - n1)) := by push_cast; rfl
    _ = Real.log (S.card : ℝ) + Real.log ((nr : ℝ) ^ (nr - n1)) :=
          Real.log_mul hcard_pos.ne' (pow_ne_zero _ hnr_pos.ne')
    _ = ((nr - n1 : ℕ) : ℝ) * Real.log (nr : ℝ) + Real.log (S.card : ℝ) := by
          rw [Real.log_pow]; ring

/-- **End-to-End General `r`-Term Chebyshev Gap Contradiction:**
For ANY nonempty finite `S` of arbitrary cardinality `r = S.card` with `2 ≤ min S` and
`max S / 2 ≤ min S`, if `(max S - min S) log(max S) + log(S.card) < ϑ(min S) - ϑ(max S / 2)`,
then `factSum S` is NOT powerful. -/
theorem general_r_not_powerful_of_theta_gt {S : Finset ℕ} (hS : S.Nonempty)
    (hmin : 2 ≤ S.min' hS) (hmax_half : S.max' hS / 2 ≤ S.min' hS)
    (hgap : ((S.max' hS - S.min' hS : ℕ) : ℝ) * Real.log (S.max' hS : ℝ) + Real.log (S.card : ℝ) <
      chebyshevTheta (S.min' hS) - chebyshevTheta (S.max' hS / 2)) :
    ¬ IsPowerful (factSum S) := by
  intro hpow
  have hA_pos : 0 < factSum S / (S.min' hS).factorial :=
    Nat.div_pos (Nat.le_of_dvd (factSum_pos hS) (fact_min_dvd_factSum hS)) (Nat.factorial_pos _)
  have hle1 : chebyshevTheta (S.min' hS) - chebyshevTheta (S.max' hS / 2) ≤
      Real.log ((factSum S / (S.min' hS).factorial : ℕ) : ℝ) := by
    refine chebyshevTheta_sub_le_log_of_dvd hmax_half hA_pos ?_
    intro q hq hgt hq_le
    exact general_r_prime_dvd_final_cofactor hS hq hq_le (by omega) hpow
  have hle2 := general_r_log_cofactor_le hS hmin
  linarith

end Erdos1108
