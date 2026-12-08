import Erdos1108Certs.EffectiveTwoThree

namespace Erdos1108

open scoped BigOperators

/-- Integer-cutoff Chebyshev function `ϑ(n) = ∑_{p ≤ n prime} log p`, aligned with
`PrimeNumberTheoremAnd.Chebyshev.theta` on natural numbers. -/
noncomputable def chebyshevTheta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)

private theorem prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {A : ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hdvd : ∀ q ∈ S, q ∣ A) :
    (∏ q ∈ S, q) ∣ A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ A := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ q ∈ s, q) ∣ A :=
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
         (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact (Nat.coprime_primes ha_prime hq_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Unconditional Chebyshev-to-cofactor bridge: if every prime `q ∈ (y, n1]` divides a positive
integer `A`, then `ϑ(n1) - ϑ(y) ≤ log A`. -/
theorem chebyshevTheta_sub_le_log_of_dvd {y n1 A : ℕ} (hy : y ≤ n1) (hA : 0 < A)
    (hdvd : ∀ q, q.Prime → y < q → q ≤ n1 → q ∣ A) :
    chebyshevTheta n1 - chebyshevTheta y ≤ Real.log (A : ℝ) := by
  set S1 := (Finset.Icc 1 y).filter Nat.Prime
  set S2 := (Finset.Ioc y n1).filter Nat.Prime
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hq1 hq2
    omega
  have hunion : (Finset.Icc 1 n1).filter Nat.Prime = S1 ∪ S2 := by
    ext q
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hqy : q ≤ y
      · exact Or.inl ⟨⟨h1, hqy⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hy⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdiff : chebyshevTheta n1 - chebyshevTheta y = ∑ q ∈ S2, Real.log (q : ℝ) := by
    unfold chebyshevTheta
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have hpos_mem : ∀ q ∈ S2, (q : ℝ) ≠ 0 := by
    intro q hq
    have hp : q.Prime := (Finset.mem_filter.mp hq).2
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← Real.log_prod hpos_mem, ← Nat.cast_prod]
  have hprod_dvd : (∏ q ∈ S2, q) ∣ A := by
    refine prod_primes_dvd_of_forall_dvd ?_ ?_
    · intro q hq; exact (Finset.mem_filter.mp hq).2
    · intro q hq
      have ⟨hmem, hp⟩ := Finset.mem_filter.mp hq
      have ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
      exact hdvd q hp hgt hle
  have hprod_pos : 0 < ∏ q ∈ S2, q := by
    refine Finset.prod_pos fun q hq => ?_
    exact (Finset.mem_filter.mp hq).2.pos
  have hle : (∏ q ∈ S2, q) ≤ A := Nat.le_of_dvd hA hprod_dvd
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hle)

private theorem fact_le_fact_mul_pow (a : ℕ) :
    ∀ k : ℕ, (a + k).factorial ≤ a.factorial * (a + k) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := fact_le_fact_mul_pow a k
    calc
      (a + (k + 1)).factorial = (a + k + 1) * (a + k).factorial := by
        rw [← Nat.add_assoc, Nat.factorial_succ]
      _ ≤ (a + k + 1) * (a.factorial * (a + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + k + 1) * (a.factorial * (a + k + 1) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
      _ = a.factorial * (a + (k + 1)) ^ (k + 1) := by
        rw [← Nat.add_assoc, pow_succ']; ring

private theorem fact_div_le_pow {a b : ℕ} (hab : a ≤ b) :
    b.factorial / a.factorial ≤ b ^ (b - a) := by
  have hdvd : a.factorial ∣ b.factorial := Nat.factorial_dvd_factorial hab
  have hmul : a.factorial * (b.factorial / a.factorial) = b.factorial := Nat.mul_div_cancel' hdvd
  suffices h : b.factorial ≤ a.factorial * b ^ (b - a) by
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ h) (Nat.factorial_pos a)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa only [Nat.add_sub_cancel_left] using fact_le_fact_mul_pow a k

/-- Exact logarithmic upper bound on the normalized two-term cofactor `A2 = 1 + n2! / n1!`. -/
theorem log_cofactor_A2_le {n1 n2 : ℕ} (h1 : 2 ≤ n1) (h12 : n1 < n2) :
    Real.log ((1 + n2.factorial / n1.factorial : ℕ) : ℝ) ≤
      ((n2 - n1 : ℕ) : ℝ) * Real.log (n2 : ℝ) + Real.log 2 := by
  have hdiv : n2.factorial / n1.factorial ≤ n2 ^ (n2 - n1) := fact_div_le_pow h12.le
  have hpow_pos : 1 ≤ n2 ^ (n2 - n1) := Nat.one_le_pow _ _ (by omega)
  have hle : 1 + n2.factorial / n1.factorial ≤ 2 * n2 ^ (n2 - n1) := by omega
  have hpos1 : (0 : ℝ) < ((1 + n2.factorial / n1.factorial : ℕ) : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast (show 0 < n2 by omega)
  calc
    Real.log ((1 + n2.factorial / n1.factorial : ℕ) : ℝ)
        ≤ Real.log ((2 * n2 ^ (n2 - n1) : ℕ) : ℝ) :=
          Real.log_le_log hpos1 (Nat.cast_le.mpr hle)
    _ = Real.log (2 * (n2 : ℝ) ^ (n2 - n1)) := by push_cast; rfl
    _ = Real.log 2 + Real.log ((n2 : ℝ) ^ (n2 - n1)) :=
          Real.log_mul (by norm_num) (pow_ne_zero _ hn2_pos.ne')
    _ = ((n2 - n1 : ℕ) : ℝ) * Real.log (n2 : ℝ) + Real.log 2 := by
          rw [Real.log_pow]; ring

/-- Exact logarithmic upper bound on the normalized three-term cofactor
`A3 = 1 + n2! / n1! + n3! / n1!`. -/
theorem log_cofactor_A3_le {n1 n2 n3 : ℕ} (h1 : 2 ≤ n1) (h12 : n1 < n2) (h23 : n2 < n3) :
    Real.log ((1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial : ℕ) : ℝ) ≤
      ((n3 - n1 : ℕ) : ℝ) * Real.log (n3 : ℝ) + Real.log 3 := by
  have hdiv3 : n3.factorial / n1.factorial ≤ n3 ^ (n3 - n1) := fact_div_le_pow (h12.trans h23).le
  have hdiv2 : n2.factorial / n1.factorial ≤ n3.factorial / n1.factorial :=
    Nat.div_le_div_right (Nat.factorial_dvd_factorial h23.le |> Nat.le_of_dvd (Nat.factorial_pos n3))
  have hpow_pos : 1 ≤ n3 ^ (n3 - n1) := Nat.one_le_pow _ _ (by omega)
  have hle : 1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial ≤ 3 * n3 ^ (n3 - n1) := by omega
  have hpos1 : (0 : ℝ) < ((1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial : ℕ) : ℝ) := by
    positivity
  have hn3_pos : (0 : ℝ) < (n3 : ℝ) := by exact_mod_cast (show 0 < n3 by omega)
  calc
    Real.log ((1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial : ℕ) : ℝ)
        ≤ Real.log ((3 * n3 ^ (n3 - n1) : ℕ) : ℝ) :=
          Real.log_le_log hpos1 (Nat.cast_le.mpr hle)
    _ = Real.log (3 * (n3 : ℝ) ^ (n3 - n1)) := by push_cast; rfl
    _ = Real.log 3 + Real.log ((n3 : ℝ) ^ (n3 - n1)) :=
          Real.log_mul (by norm_num) (pow_ne_zero _ hn3_pos.ne')
    _ = ((n3 - n1 : ℕ) : ℝ) * Real.log (n3 : ℝ) + Real.log 3 := by
          rw [Real.log_pow]; ring

/-- End-to-end Lean 4 analytic bridge for Theorem 4 (`r = 2`):
any explicit Chebyshev gap `ϑ(n1) - ϑ(n2/2) > (n2 - n1) log n2 + log 2`
immediately rules out `IsPowerful (n1! + n2!)`. -/
theorem two_term_not_powerful_of_theta_gt {n1 n2 : ℕ} (h1 : 2 ≤ n1) (h12 : n1 < n2)
    (h2n1 : n2 / 2 ≤ n1)
    (hgap : ((n2 - n1 : ℕ) : ℝ) * Real.log (n2 : ℝ) + Real.log 2 <
      chebyshevTheta n1 - chebyshevTheta (n2 / 2)) :
    ¬ IsPowerful (n1.factorial + n2.factorial) := by
  intro hpow
  have hle1 : chebyshevTheta n1 - chebyshevTheta (n2 / 2) ≤
      Real.log ((1 + n2.factorial / n1.factorial : ℕ) : ℝ) := by
    refine chebyshevTheta_sub_le_log_of_dvd h2n1 (Nat.add_pos_left Nat.one_pos _) ?_
    intro q hq hgt hqn1
    exact two_term_prime_dvd_cofactor h1 h12 hq hqn1 (by omega) hpow
  have hle2 := log_cofactor_A2_le h1 h12
  linarith

/-- End-to-end Lean 4 analytic bridge for Theorem 5 (`r = 3`):
any explicit Chebyshev gap `ϑ(n1) - ϑ(n3/2) > (n3 - n1) log n3 + log 3`
immediately rules out `IsPowerful (n1! + n2! + n3!)`. -/
theorem three_term_not_powerful_of_theta_gt {n1 n2 n3 : ℕ} (h1 : 2 ≤ n1) (h12 : n1 < n2)
    (h23 : n2 < n3) (h3n1 : n3 / 2 ≤ n1)
    (hgap : ((n3 - n1 : ℕ) : ℝ) * Real.log (n3 : ℝ) + Real.log 3 <
      chebyshevTheta n1 - chebyshevTheta (n3 / 2)) :
    ¬ IsPowerful (n1.factorial + n2.factorial + n3.factorial) := by
  intro hpow
  have hle1 : chebyshevTheta n1 - chebyshevTheta (n3 / 2) ≤
      Real.log ((1 + n2.factorial / n1.factorial + n3.factorial / n1.factorial : ℕ) : ℝ) := by
    refine chebyshevTheta_sub_le_log_of_dvd h3n1 (Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _) ?_
    intro q hq hgt hqn1
    exact three_term_prime_dvd_cofactor h1 h12 h23 hq hqn1 (by omega) hpow
  have hle2 := log_cofactor_A3_le h1 h12 h23
  linarith

/-- Paper 2 (v3) Lemma 2.1 explicit phase-contraction bound:
for every integer `q ≥ 2` and `1 ≤ r ≤ q - 1`, `2 |cos(π r / q)| ≤ 2 - 4 / q^2`. -/
theorem two_mul_abs_cos_le_two_sub_four_div_sq {q r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r)
    (hr2 : r ≤ q - 1) :
    2 * |Real.cos (Real.pi * (r : ℝ) / (q : ℝ))| ≤ 2 - 4 / (q : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set a : ℕ := min r (q - r)
  have ha1 : 1 ≤ a := by omega
  have ha2 : 2 * a ≤ q := by omega
  have hcos_abs : |Real.cos (Real.pi * (r : ℝ) / (q : ℝ))| =
      Real.cos (Real.pi * (a : ℝ) / (q : ℝ)) := by
    have ha_nonneg : 0 ≤ Real.pi * (a : ℝ) / (q : ℝ) := by positivity
    have ha_le : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
      have h2a : (2 : ℝ) * (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha2
      nlinarith [Real.pi_pos]
    have hcos_nonneg : 0 ≤ Real.cos (Real.pi * (a : ℝ) / (q : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha_le⟩
    by_cases hle : r ≤ q - r
    · have ha_eq : a = r := min_eq_left hle
      rw [ha_eq] at hcos_nonneg ⊢
      exact abs_of_nonneg hcos_nonneg
    · have ha_eq : a = q - r := min_eq_right (by omega)
      have hsub : Real.pi * (r : ℝ) / (q : ℝ) = Real.pi - Real.pi * (a : ℝ) / (q : ℝ) := by
        have hcast : (a : ℝ) = (q : ℝ) - (r : ℝ) := by
          rw [ha_eq]; exact Nat.cast_sub (by omega)
        rw [hcast]
        field_simp
        ring
      rw [hsub, Real.cos_pi_sub, abs_neg, abs_of_nonneg hcos_nonneg]
  rw [hcos_abs]
  have hpi_q_le : Real.pi / (q : ℝ) ≤ Real.pi * (a : ℝ) / (q : ℝ) := by
    have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hmul : Real.pi * 1 ≤ Real.pi * (a : ℝ) := mul_le_mul_of_nonneg_left ha_r Real.pi_pos.le
    simpa using div_le_div_of_nonneg_right hmul hq_pos.le
  have ha_le_pi : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hq_pos]
    have haq : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show a ≤ q by omega)
    nlinarith [Real.pi_pos]
  have hcos_mono : Real.cos (Real.pi * (a : ℝ) / (q : ℝ)) ≤ Real.cos (Real.pi / (q : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ha_le_pi hpi_q_le
  have hhalf_le : Real.pi / (2 * (q : ℝ)) ≤ Real.pi / 2 := by
    have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hjordan : (1 : ℝ) / (q : ℝ) ≤ Real.sin (Real.pi / (2 * (q : ℝ))) := by
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi / (2 * (q : ℝ))) hhalf_le
    have heq : 2 / Real.pi * (Real.pi / (2 * (q : ℝ))) = 1 / (q : ℝ) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rwa [heq] at h
  have hsq : (1 / (q : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (2 * (q : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjordan 2
  have hdouble : Real.cos (Real.pi / (q : ℝ)) = 1 - 2 * Real.sin (Real.pi / (2 * (q : ℝ))) ^ 2 := by
    have h2 : Real.pi / (q : ℝ) = 2 * (Real.pi / (2 * (q : ℝ))) := by field_simp
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (q : ℝ)))]
  have h1q2 : (1 / (q : ℝ)) ^ 2 = 1 / (q : ℝ) ^ 2 := by ring
  have h4q2 : 4 * (1 / (q : ℝ) ^ 2) = 4 / (q : ℝ) ^ 2 := by ring
  rw [h1q2] at hsq
  linarith

/-- Paper 2 (v3) Lemma 2.2 exponential contraction induction:
if `S 0 = 1` and `S (L + 1) ≤ (1 - d / b) * S L` with `d ≤ b` and `0 < b`,
then `S L ≤ exp(-d * L / b)` for every `L : ℕ`. -/
theorem jensen_contraction_iter {S : ℕ → ℝ} {b d : ℝ} (hb : 0 < b) (hdb : d ≤ b)
    (hS0 : S 0 = 1) (hrec : ∀ L, S (L + 1) ≤ (1 - d / b) * S L) (L : ℕ) :
    S L ≤ Real.exp (-(d * (L : ℝ)) / b) := by
  have hstep_le : 1 - d / b ≤ Real.exp (-(d / b)) := by
    have h := Real.add_one_le_exp (-(d / b))
    linarith
  have hfac_nonneg : 0 ≤ 1 - d / b := by
    rw [sub_nonneg, div_le_one hb]
    exact hdb
  induction L with
  | zero =>
    simp [hS0]
  | succ L ih =>
    have h1 : S (L + 1) ≤ (1 - d / b) * Real.exp (-(d * (L : ℝ)) / b) :=
      (hrec L).trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)
    have h2 : (1 - d / b) * Real.exp (-(d * (L : ℝ)) / b) ≤
        Real.exp (-(d / b)) * Real.exp (-(d * (L : ℝ)) / b) :=
      mul_le_mul_of_nonneg_right hstep_le (Real.exp_pos _).le
    have hexp : Real.exp (-(d / b)) * Real.exp (-(d * (L : ℝ)) / b) =
        Real.exp (-(d * ((L + 1 : ℕ) : ℝ)) / b) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    exact (h1.trans h2).trans_eq hexp

end Erdos1108
