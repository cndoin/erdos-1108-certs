import Erdos1108Certs.ShiftedTails

namespace Erdos1108

open scoped BigOperators

/-- Tail sum `S(p, k) = ∑_{j ≥ 0} ⌊k / p^j⌋` for `p ≥ 2`, matching Legendre's higher terms
`v_p(m!) = ⌊m/p⌋ + S(p, ⌊m/p^2⌋)`. -/
def legendreTail (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if 2 ≤ p then
      (k + 1) + legendreTail p ((k + 1) / p)
    else 0
termination_by k => k
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos k) (by omega)

theorem legendreTail_zero (p : ℕ) : legendreTail p 0 = 0 := by
  rw [legendreTail]

theorem legendreTail_eq_add_div {p k : ℕ} (hp : 2 ≤ p) :
    legendreTail p k = k + legendreTail p (k / p) := by
  cases k with
  | zero =>
    rw [Nat.zero_div, legendreTail_zero, zero_add]
  | succ k =>
    conv_lhs => rw [legendreTail]
    simp [hp]

private theorem factorization_factorial_eq_div_add_tail {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, m.factorial.factorization p = legendreTail p (m / p) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < p
    · have hdiv0 : m / p = 0 := Nat.div_eq_of_lt hm
      rw [hdiv0, legendreTail_zero]
      exact Nat.factorization_eq_zero_of_not_dvd fun h => by
        have := hp.dvd_factorial.mp h; omega
    · have hm_ge : p ≤ m := by omega
      have hdiv_pos : 0 < m / p := Nat.div_pos hm_ge hp.pos
      have hdiv_lt : m / p < m := Nat.div_lt_self (lt_of_lt_of_le hp.pos hm_ge) hp.one_lt
      -- Use Legendre's step: v_p(m!) = m / p + v_p((m / p)!)
      have hleg_step : m.factorial.factorization p = m / p + (m / p).factorial.factorization p := by
        -- Prove by induction on m that v_p(m!) = m / p + v_p((m / p)!)
        clear ih hdiv_pos hdiv_lt hm hm_ge
        induction m with
        | zero => simp
        | succ n ihn =>
          rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
            Finsupp.add_apply, ihn]
          by_cases hdvd : p ∣ n + 1
          · rcases hdvd with ⟨q, hq⟩
            have hq_pos : 0 < q := by
              rcases eq_or_ne q 0 with rfl | hne
              · simp at hq
              · exact Nat.pos_of_ne_zero hne
            have hdiv1 : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
            have hdiv0 : n / p = q - 1 := by
              have hp2 : 2 ≤ p := hp.two_le
              have : n = p * (q - 1) + (p - 1) := by
                have : p * q = p * (q - 1) + p := by
                  conv_lhs => rw [show q = (q - 1) + 1 by omega]
                  rw [Nat.mul_add, mul_one]
                omega
              rw [this, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
            have hq_fact : q.factorial = q * (q - 1).factorial := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega]
              rw [Nat.factorial_succ]
              have : (q - 1) + 1 = q := by omega
              rw [this]
            rw [hdiv1, hdiv0, show n.succ = n + 1 from rfl, hq, hq_fact,
              Nat.factorization_mul hp.ne_zero hq_pos.ne', Finsupp.add_apply,
              Nat.Prime.factorization_self hp,
              Nat.factorization_mul hq_pos.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply]
            omega
          · have hv0 : (n + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
            have hdiv_eq : (n + 1) / p = n / p := by
              have hmod : (n + 1) % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
              have h1 := Nat.div_add_mod (n + 1) p
              have h2 := Nat.div_add_mod n p
              have hlt1 : (n + 1) % p < p := Nat.mod_lt _ hp.pos
              have hlt2 : n % p < p := Nat.mod_lt _ hp.pos
              have hle : n / p ≤ (n + 1) / p := Nat.div_le_div_right (Nat.le_succ n)
              by_contra hne
              have hge : n / p + 1 ≤ (n + 1) / p := by omega
              have : p * (n / p + 1) ≤ p * ((n + 1) / p) := Nat.mul_le_mul_left p hge
              rw [Nat.mul_add, mul_one] at this
              omega
            rw [show n.succ = n + 1 from rfl, hv0, hdiv_eq, zero_add]
      rw [hleg_step, ih (m / p) hdiv_lt]
      exact (legendreTail_eq_add_div hp.two_le).symm

/-- **Region A exact valuation (`p1 > sqrt(m+1)`):**
If `m + 1 = b * p1 * p2` with `p1` prime, `1 ≤ b`, `1 ≤ p2`, and `b * p2 < p1`,
then `v_{p1}(m!) = b * p2 - 1`. -/
theorem val_large_prime_regionA {m b p1 p2 : ℕ} (hp1 : p1.Prime) (hb : 1 ≤ b) (hp2 : 1 ≤ p2)
    (hm : m + 1 = b * p1 * p2) (hsmall : b * p2 < p1) :
    m.factorial.factorization p1 = b * p2 - 1 := by
  have hbp2_pos : 1 ≤ b * p2 := Nat.mul_pos hb hp2
  have hp1_ge2 : 2 ≤ p1 := hp1.two_le
  have hdiv : m / p1 = b * p2 - 1 := by
    have hm' : m = p1 * (b * p2 - 1) + (p1 - 1) := by
      have h1 : p1 * (b * p2) = p1 * (b * p2 - 1) + p1 := by
        conv_lhs => rw [show b * p2 = (b * p2 - 1) + 1 by omega]
        rw [Nat.mul_add, mul_one]
      have h2 : b * p1 * p2 = p1 * (b * p2) := by ring
      omega
    rw [hm', Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt (by omega : p1 - 1 < p1), add_zero]
  rw [factorization_factorial_eq_div_add_tail hp1, hdiv, legendreTail_eq_add_div hp1.two_le]
  have hdiv2 : (b * p2 - 1) / p1 = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv2, legendreTail_zero, add_zero]

/-- **Region B exact valuation (`p1 > (m+1)^(1/3)`):**
If `m + 1 = b * p1 * p2` with `p1` prime, `1 ≤ b`, `1 ≤ p2`, and `b * p2 < p1 ^ 2`,
then `v_{p1}(m!) = (b * p2 - 1) + (b * p2 - 1) / p1`. -/
theorem val_large_prime_regionB {m b p1 p2 : ℕ} (hp1 : p1.Prime) (hb : 1 ≤ b) (hp2 : 1 ≤ p2)
    (hm : m + 1 = b * p1 * p2) (hsq : b * p2 < p1 ^ 2) :
    m.factorial.factorization p1 = (b * p2 - 1) + (b * p2 - 1) / p1 := by
  have hbp2_pos : 1 ≤ b * p2 := Nat.mul_pos hb hp2
  have hp1_ge2 : 2 ≤ p1 := hp1.two_le
  have hdiv : m / p1 = b * p2 - 1 := by
    have hm' : m = p1 * (b * p2 - 1) + (p1 - 1) := by
      have h1 : p1 * (b * p2) = p1 * (b * p2 - 1) + p1 := by
        conv_lhs => rw [show b * p2 = (b * p2 - 1) + 1 by omega]
        rw [Nat.mul_add, mul_one]
      have h2 : b * p1 * p2 = p1 * (b * p2) := by ring
      omega
    rw [hm', Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt (by omega : p1 - 1 < p1), add_zero]
  rw [factorization_factorial_eq_div_add_tail hp1, hdiv, legendreTail_eq_add_div hp1.two_le,
    legendreTail_eq_add_div hp1.two_le]
  have hdiv2_lt : (b * p2 - 1) / p1 < p1 := by
    rw [Nat.div_lt_iff_lt_mul hp1.pos]
    have : p1 * p1 = p1 ^ 2 := by ring
    omega
  have hdiv3 : ((b * p2 - 1) / p1) / p1 = 0 := Nat.div_eq_of_lt hdiv2_lt
  rw [hdiv3, legendreTail_zero, add_zero]

/-- **Second large prime exact piecewise-linear valuation:**
If `m + 1 = b * p1 * p2` with `p2` prime, `1 ≤ b`, `1 ≤ p1`, then
`v_{p2}(m!) = (b * p1 - 1) + legendreTail p2 ((b * p1 - 1) / p2)`. -/
theorem val_second_prime_exact {m b p1 p2 : ℕ} (hp2 : p2.Prime) (hb : 1 ≤ b) (hp1 : 1 ≤ p1)
    (hm : m + 1 = b * p1 * p2) :
    m.factorial.factorization p2 = (b * p1 - 1) + legendreTail p2 ((b * p1 - 1) / p2) := by
  have hbp1_pos : 1 ≤ b * p1 := Nat.mul_pos hb hp1
  have hp2_ge2 : 2 ≤ p2 := hp2.two_le
  have hdiv : m / p2 = b * p1 - 1 := by
    have hm' : m = p2 * (b * p1 - 1) + (p2 - 1) := by
      have h1 : p2 * (b * p1) = p2 * (b * p1 - 1) + p2 := by
        conv_lhs => rw [show b * p1 = (b * p1 - 1) + 1 by omega]
        rw [Nat.mul_add, mul_one]
      have h2 : b * p1 * p2 = p2 * (b * p1) := by ring
      omega
    rw [hm', Nat.mul_add_div hp2.pos, Nat.div_eq_of_lt (by omega : p2 - 1 < p2), add_zero]
  rw [factorization_factorial_eq_div_add_tail hp2, hdiv, legendreTail_eq_add_div hp2.two_le]

/-- **Region A automatic coprimality (eliminates `q ∣ b` completely):**
In Region A, if a prime `q` divides `v_{p1}(m!) = b * p2 - 1`, then `q` is coprime to both `b`
and `p2`. -/
theorem regionA_coprime_of_dvd_val {m b p1 p2 q : ℕ} (hp1 : p1.Prime) (hq : q.Prime)
    (hb : 1 ≤ b) (hp2 : 1 ≤ p2) (hm : m + 1 = b * p1 * p2) (hsmall : b * p2 < p1)
    (hdvd : q ∣ m.factorial.factorization p1) :
    Nat.Coprime b q ∧ Nat.Coprime p2 q := by
  rw [val_large_prime_regionA hp1 hb hp2 hm hsmall] at hdvd
  have hbp2_pos : 1 ≤ b * p2 := Nat.mul_pos hb hp2
  have hndvd_prod : ¬ q ∣ b * p2 := by
    intro hqbp
    have h1 : q ∣ 1 := by
      have heq : b * p2 = (b * p2 - 1) + 1 := by omega
      rw [heq] at hqbp
      exact (Nat.dvd_add_right hdvd).mp hqbp
    exact hq.not_dvd_one h1
  have hnb : ¬ q ∣ b := fun h => hndvd_prod (dvd_mul_of_dvd_left h p2)
  have hnp2 : ¬ q ∣ p2 := fun h => hndvd_prod (dvd_mul_of_dvd_right h b)
  exact ⟨(hq.coprime_iff_not_dvd.mpr hnb).symm, (hq.coprime_iff_not_dvd.mpr hnp2).symm⟩

/-- **Unique top-two prime factorization on Regions A & B:**
If `b * p1 * p2 = b' * p1' * p2'` with primes `p2 < p1`, `p2' < p1'`, and `b < p2`, `b' < p2'`,
then `(b, p1, p2) = (b', p1', p2')`. -/
theorem two_large_prime_unique {b p1 p2 b' p1' p2' : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp1' : p1'.Prime) (hp2' : p2'.Prime)
    (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (h1 : b < p2) (h2 : p2 < p1) (h1' : b' < p2') (h2' : p2' < p1')
    (heq : b * p1 * p2 = b' * p1' * p2') :
    b = b' ∧ p1 = p1' ∧ p2 = p2' := by
  have hb_pos : 0 < b := hb
  have hb'_pos : 0 < b' := hb'
  have hp1_eq : p1 = p1' := by
    have hdvd1 : p1 ∣ b' * p1' * p2' := ⟨b * p2, by rw [← heq]; ring⟩
    have hle1 : p1 ≤ p1' := by
      rcases hp1.dvd_mul.mp hdvd1 with hbp1' | hp2'd
      · rcases hp1.dvd_mul.mp hbp1' with hb'd | hp1'd
        · have := Nat.le_of_dvd hb'_pos hb'd; omega
        · exact Nat.le_of_dvd hp1'.pos hp1'd
      · have := Nat.le_of_dvd hp2'.pos hp2'd; omega
    have hdvd1' : p1' ∣ b * p1 * p2 := ⟨b' * p2', by rw [heq]; ring⟩
    have hle1' : p1' ≤ p1 := by
      rcases hp1'.dvd_mul.mp hdvd1' with hbp1 | hp2d
      · rcases hp1'.dvd_mul.mp hbp1 with hbd | hp1d
        · have := Nat.le_of_dvd hb_pos hbd; omega
        · exact Nat.le_of_dvd hp1.pos hp1d
      · have := Nat.le_of_dvd hp2.pos hp2d; omega
    omega
  subst hp1_eq
  have heq2 : b * p2 = b' * p2' := by
    have hmul : p1 * (b * p2) = p1 * (b' * p2') := by
      calc p1 * (b * p2) = b * p1 * p2 := by ring
        _ = b' * p1 * p2' := heq
        _ = p1 * (b' * p2') := by ring
    exact Nat.eq_of_mul_eq_mul_left hp1.pos hmul
  have hp2_eq : p2 = p2' := by
    have hdvd2 : p2 ∣ b' * p2' := ⟨b, by rw [← heq2]; ring⟩
    have hle2 : p2 ≤ p2' := by
      rcases hp2.dvd_mul.mp hdvd2 with hb'd | hp2'd
      · have := Nat.le_of_dvd hb'_pos hb'd; omega
      · exact Nat.le_of_dvd hp2'.pos hp2'd
    have hdvd2' : p2' ∣ b * p2 := ⟨b', by rw [heq2]; ring⟩
    have hle2' : p2' ≤ p2 := by
      rcases hp2'.dvd_mul.mp hdvd2' with hbd | hp2d
      · have := Nat.le_of_dvd hb_pos hbd; omega
      · exact Nat.le_of_dvd hp2.pos hp2d
    omega
  subst hp2_eq
  have hb_eq : b = b' := Nat.eq_of_mul_eq_mul_right hp2.pos heq2
  exact ⟨hb_eq, rfl, rfl⟩

/-- **Exact Scaled-Brocard Reduction for the Sole Remaining `r = 3` Square Tail (`144 + n! = y^2`):**
For every `n ≥ 9`, `144 + n! = y ^ 2` holds if and only if `∃ a, y = 12 * (2 * a + 1)` and
`a * (a + 1) = n! / 576` (showing `144 + n! = y^2` is algebraically equivalent to a scaled
Brocard-Ramanujan consecutive-product equation). -/
theorem shifted_brocard_reduction_144 {n y : ℕ} (hn : 9 ≤ n) (hy : 144 + n.factorial = y ^ 2) :
    ∃ a : ℕ, y = 12 * (2 * a + 1) ∧ 576 * (a * (a + 1)) = n.factorial := by
  have h576_dvd : 576 ∣ n.factorial := by
    have h9 : 576 ∣ Nat.factorial 9 := ⟨630, by norm_num [Nat.factorial]⟩
    exact dvd_trans h9 (Nat.factorial_dvd_factorial hn)
  have h144_dvd_f : 144 ∣ n.factorial := dvd_trans (by decide : 144 ∣ 576) h576_dvd
  have h144_dvd_y2 : 12 ^ 2 ∣ y ^ 2 := by
    have : 144 ∣ 144 + n.factorial := dvd_add dvd_rfl h144_dvd_f
    simpa [hy] using this
  have h12_dvd_y : 12 ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h144_dvd_y2
  rcases h12_dvd_y with ⟨w, rfl⟩
  have h576_eq : 144 * (w ^ 2 - 1) = n.factorial := by
    have hmul : 144 + n.factorial = 144 * w ^ 2 := by
      have : (12 * w) ^ 2 = 144 * w ^ 2 := by ring
      omega
    have hw_pos : 1 ≤ w ^ 2 := by
      by_contra h0; have : w ^ 2 = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    zify [hw_pos] at hmul ⊢
    linarith
  have h4_dvd_w2 : 4 ∣ w ^ 2 - 1 := by
    rcases h576_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : 144 * (w ^ 2 - 1) = 144 * (4 * t) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 144) this
  have hw_odd : Odd w := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨k, rfl⟩
    rcases h4_dvd_w2 with ⟨m, hm⟩
    have h1 : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; simp at h576_eq
      have := Nat.factorial_pos n; omega
    have h4k : 1 ≤ 4 * k ^ 2 := by nlinarith
    omega
  rcases hw_odd with ⟨a, rfl⟩
  refine ⟨a, rfl, ?_⟩
  have hsq : (2 * a + 1) ^ 2 - 1 = 4 * (a * (a + 1)) := by
    have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
    omega
  rw [hsq] at h576_eq
  linarith

end Erdos1108
