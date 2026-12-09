import Erdos1108Certs.TwoLargePrimeDensity

/-!
# Erdős #1108 — Two-Scale Exact Arithmetic Engine for Conjecture 4.1 (`dens{G(m) = 1} = 1`)

`Erdos1108Certs.TwoScaleDensityOne`

Formalizes the five exact integer identities and modular reductions underlying the unconditional
density-$1$ proof of Conjecture 4.1 ($\lim_{X \to \infty} \frac{1}{X}\#\{m \le X : G(m) = 1\} = 1$):

1. `val_shift_p1_block_exact`: Inside any $p_1^2$-block, shifting $m_0$ by $t p_1 p_2$ shifts
   $v_{p_1}(m!)$ linearly by $t p_2$ over $\mathbb{N}$ (zero carries, no $q \mid (p_1 - 1)$ restriction).
2. `unique_mod_of_val_shift_p1`: For primes $q < p_2$, $q \mid v_{p_1}((m_0 + t p_1 p_2)!)$
   pins $t$ to a unique residue class modulo $q$ inside each $p_1^2$-block.
3. `val_shift_p2_block_exact`: Along the sub-progression $m'(s) = m_0 + s q p_1 p_2$ on any
   carry-free chunk past $p_2^3$, $v_{p_2}(m'(s)!) = v_{p_2}(m_0!) + q p_1 s + \lfloor (c_0 + q p_1 s)/p_2 \rfloor$
   holds identically over $\mathbb{N}$ (no $q \mid (p_2 - 1)$ restriction).
4. `dvd_val_shift_p2_iff_mod_qp2`: On any carry-free chunk, $q \mid v_{p_2}(m'(s)!)$ holds iff
   $(c_0 + q p_1 s) \bmod (q p_2) \in [r_0 p_2, (r_0 + 1) p_2)$, reducing $q \mid v_{p_2}(m'(s)!)$
   directly to the rational rotation $\{\alpha + (p_1/p_2) s\} \in [r_0/q, (r_0+1)/q)$ for
   Erdős–Turán discrepancy.
5. `carry_hit_mod_cube_band`: Every element of a carry-hit chunk of length $S_0$ lies in the
   narrow modular band $[0, \Delta) \cup [p_2^3 - \Delta, p_2^3) \pmod{p_2^3}$ ($\Delta = S_0 q p_1 p_2$),
   giving an unconditional zero-correlation CRT upper bound on carry-hit chunks.
-/

namespace Erdos1108

/-- **1. Exact Identity 1 (Base-$p_1$ block linearity, zero carries past $p_1^2$):**
For any prime `p1` and `m0, t, p2 : ℕ` staying within the same `p1^2`-block
(`m0 % p1 ^ 2 + t * p1 * p2 < p1 ^ 2`), shifting `m0` by `t * p1 * p2` shifts
`v_{p1}(m!)` by exactly `t * p2` over `ℕ`. -/
theorem val_shift_p1_block_exact {p1 m0 t p2 : ℕ} (hp1 : p1.Prime)
    (hblock : m0 % p1 ^ 2 + t * p1 * p2 < p1 ^ 2) :
    (m0 + t * p1 * p2).factorial.factorization p1 =
      m0.factorial.factorization p1 + t * p2 := by
  have hp1_pos : 0 < p1 := hp1.pos
  have hp1_sq_pos : 0 < p1 ^ 2 := pow_pos hp1_pos 2
  have hdiv1 : (m0 + t * p1 * p2) / p1 = m0 / p1 + t * p2 := by
    have hmul : t * p1 * p2 = (t * p2) * p1 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ hp1_pos]
  have hdiv2 : (m0 + t * p1 * p2) / p1 ^ 2 = m0 / p1 ^ 2 := by
    have h1 : m0 = (m0 / p1 ^ 2) * p1 ^ 2 + m0 % p1 ^ 2 := by
      have := Nat.div_add_mod m0 (p1 ^ 2); linarith
    calc (m0 + t * p1 * p2) / p1 ^ 2
        = ((m0 / p1 ^ 2) * p1 ^ 2 + (m0 % p1 ^ 2 + t * p1 * p2)) / p1 ^ 2 := by
            congr 1; linarith
      _ = m0 / p1 ^ 2 + (m0 % p1 ^ 2 + t * p1 * p2) / p1 ^ 2 := by
            rw [Nat.mul_comm (m0 / p1 ^ 2) (p1 ^ 2), Nat.mul_add_div hp1_sq_pos]
      _ = m0 / p1 ^ 2 := by rw [Nat.div_eq_of_lt hblock, add_zero]
  have hdiv2' : ((m0 + t * p1 * p2) / p1) / p1 = (m0 / p1) / p1 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← sq, hdiv2]
  rw [factorization_factorial_eq_div_add_tail hp1, factorization_factorial_eq_div_add_tail hp1]
  conv_lhs => rw [legendreTail_eq_add_div hp1.two_le]
  conv_rhs => rw [legendreTail_eq_add_div hp1.two_le]
  rw [hdiv2', hdiv1]
  ring

/-- **2. Exact Unique Residue Pinning Mod $q$ inside a $p_1^2$-block:**
For primes `p1`, `p2`, `q` with `q < p2`, if two shifts `t1`, `t2` stay inside the same
`p1^2`-block and both satisfy `q ∣ v_{p1}((m0 + t_i * p1 * p2)!)`, then `t1 % q = t2 % q`. -/
theorem unique_mod_of_val_shift_p1 {p1 p2 q m0 t1 t2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hq : q.Prime) (hqp2 : q < p2)
    (hb1 : m0 % p1 ^ 2 + t1 * p1 * p2 < p1 ^ 2)
    (hb2 : m0 % p1 ^ 2 + t2 * p1 * p2 < p1 ^ 2)
    (hd1 : q ∣ (m0 + t1 * p1 * p2).factorial.factorization p1)
    (hd2 : q ∣ (m0 + t2 * p1 * p2).factorial.factorization p1) :
    t1 % q = t2 % q := by
  rw [val_shift_p1_block_exact hp1 hb1] at hd1
  rw [val_shift_p1_block_exact hp1 hb2] at hd2
  have hcop : Nat.Coprime q p2 := by
    refine hq.coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases (Nat.dvd_prime hp2).mp hdvd with h1 | h2
    · exact hq.ne_one h1
    · omega
  have hsym : ∀ a b : ℕ, a ≤ b →
      q ∣ m0.factorial.factorization p1 + a * p2 →
      q ∣ m0.factorial.factorization p1 + b * p2 →
      a % q = b % q := by
    intro a b hab hda hdb
    have hdiff : q ∣ (b - a) * p2 := by
      have heq : (m0.factorial.factorization p1 + a * p2) + (b - a) * p2 =
          m0.factorial.factorization p1 + b * p2 := by
        have hsub : a * p2 + (b - a) * p2 = b * p2 := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hab]
        omega
      rw [← heq] at hdb
      exact (Nat.dvd_add_right hda).mp hdb
    have hq_sub : q ∣ b - a := hcop.dvd_of_dvd_mul_right hdiff
    rcases hq_sub with ⟨k, hk⟩
    have hb_eq : b = a + k * q := by
      have : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
      rw [hk] at this; linarith
    rw [hb_eq, Nat.add_mul_mod_self_right]
  rcases le_total t1 t2 with hle | hle
  · exact hsym t1 t2 hle hd1 hd2
  · exact (hsym t2 t1 hle hd2 hd1).symm

/-- **3. Exact Identity 2 (Base-$p_2$ carry-free affine-floor formula, zero carries past $p_2^3$):**
For any prime `p2` and `m0, s, q, p1 : ℕ` satisfying `(m0 / p2) % p2 ^ 2 + q * p1 * s < p2 ^ 2`,
shifting `m0` by `s * q * p1 * p2` satisfies
`v_{p2}((m0 + s*q*p1*p2)!) = v_{p2}(m0!) + q*p1*s + ((m0 / p2) % p2 + q*p1*s) / p2`
identically over `ℕ` (with no restriction on `q ∣ (p2 - 1)`). -/
theorem val_shift_p2_block_exact {p2 m0 s q p1 : ℕ} (hp2 : p2.Prime)
    (hcarry : (m0 / p2) % p2 ^ 2 + q * p1 * s < p2 ^ 2) :
    (m0 + s * q * p1 * p2).factorial.factorization p2 =
      m0.factorial.factorization p2 + q * p1 * s + ((m0 / p2) % p2 + q * p1 * s) / p2 := by
  have hp2_pos : 0 < p2 := hp2.pos
  have hp2_sq_pos : 0 < p2 ^ 2 := pow_pos hp2_pos 2
  set a0 := m0 / p2
  have hdiv1 : (m0 + s * q * p1 * p2) / p2 = a0 + q * p1 * s := by
    have hmul : s * q * p1 * p2 = (q * p1 * s) * p2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ hp2_pos]
  have hdiv2 : (a0 + q * p1 * s) / p2 = a0 / p2 + (a0 % p2 + q * p1 * s) / p2 := by
    have ha0 : a0 = p2 * (a0 / p2) + a0 % p2 := (Nat.div_add_mod a0 p2).symm
    calc (a0 + q * p1 * s) / p2
        = (p2 * (a0 / p2) + (a0 % p2 + q * p1 * s)) / p2 := by congr 1; linarith
      _ = a0 / p2 + (a0 % p2 + q * p1 * s) / p2 := Nat.mul_add_div hp2_pos _ _
  have hdiv3 : ((a0 + q * p1 * s) / p2) / p2 = (a0 / p2) / p2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← sq]
    have ha0' : a0 = p2 ^ 2 * (a0 / p2 ^ 2) + a0 % p2 ^ 2 := (Nat.div_add_mod a0 (p2 ^ 2)).symm
    calc (a0 + q * p1 * s) / p2 ^ 2
        = (p2 ^ 2 * (a0 / p2 ^ 2) + (a0 % p2 ^ 2 + q * p1 * s)) / p2 ^ 2 := by
            congr 1; linarith
      _ = a0 / p2 ^ 2 + (a0 % p2 ^ 2 + q * p1 * s) / p2 ^ 2 := Nat.mul_add_div hp2_sq_pos _ _
      _ = a0 / p2 ^ 2 := by rw [Nat.div_eq_of_lt hcarry, add_zero]
  rw [factorization_factorial_eq_div_add_tail hp2, factorization_factorial_eq_div_add_tail hp2,
    hdiv1]
  conv_lhs =>
    rw [legendreTail_eq_add_div hp2.two_le]
    arg 2
    rw [legendreTail_eq_add_div hp2.two_le]
  conv_rhs =>
    arg 1
    arg 1
    rw [legendreTail_eq_add_div hp2.two_le]
    arg 2
    rw [legendreTail_eq_add_div hp2.two_le]
  rw [show m0 / p2 = a0 from rfl, hdiv3, hdiv2]
  ring

/-- Helper: modular floor-division equivalence `(N / p2) % q = r0 ↔ r0 * p2 ≤ N % (q * p2) < (r0 + 1) * p2`. -/
private theorem mod_q_floor_div_iff_mod_qp2 {N p2 q r0 : ℕ} (hp2 : 0 < p2) (hq : 0 < q)
    (hr0 : r0 < q) :
    (N / p2) % q = r0 ↔ r0 * p2 ≤ N % (q * p2) ∧ N % (q * p2) < (r0 + 1) * p2 := by
  have hqp2 : 0 < q * p2 := Nat.mul_pos hq hp2
  set Q := N / (q * p2)
  set R := N % (q * p2)
  have hR_lt : R < q * p2 := Nat.mod_lt N hqp2
  have hN : N = (q * p2) * Q + R := (Nat.div_add_mod N (q * p2)).symm
  have hdiv_eq : N / p2 = q * Q + R / p2 := by
    calc N / p2 = (p2 * (q * Q) + R) / p2 := by congr 1; linarith
      _ = q * Q + R / p2 := Nat.mul_add_div hp2 _ _
  have hRdiv_lt : R / p2 < q := (Nat.div_lt_iff_lt_mul hp2).mpr (by linarith)
  have hmod_eq : (N / p2) % q = R / p2 := by
    rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hRdiv_lt]
  rw [hmod_eq]
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_⟩
    · exact Nat.div_mul_le_self R p2
    · have h1 := Nat.div_add_mod R p2
      have h2 := Nat.mod_lt R hp2
      nlinarith
  · rintro ⟨hle, hlt⟩
    have hge : r0 ≤ R / p2 := (Nat.le_div_iff_mul_le hp2).mpr hle
    have hlt' : R / p2 < r0 + 1 := (Nat.div_lt_iff_lt_mul hp2).mpr hlt
    omega

/-- **4. Exact Rational-Rotation Equivalence (Bridge to Erdős–Turán Discrepancy):**
On any carry-free chunk `(m0 / p2) % p2 ^ 2 + q * p1 * s < p2 ^ 2`, setting
`c0 := (m0 / p2) % p2` and `r0 := (q - (m0.factorial.factorization p2) % q) % q`, we have
`q ∣ v_{p2}((m0 + s * q * p1 * p2)!)` if and only if
`r0 * p2 ≤ (c0 + q * p1 * s) % (q * p2) < (r0 + 1) * p2`. -/
theorem dvd_val_shift_p2_iff_mod_qp2 {p2 q m0 s p1 : ℕ} (hp2 : p2.Prime) (hq : 0 < q)
    (hcarry : (m0 / p2) % p2 ^ 2 + q * p1 * s < p2 ^ 2) :
    q ∣ (m0 + s * q * p1 * p2).factorial.factorization p2 ↔
      ((q - (m0.factorial.factorization p2) % q) % q) * p2 ≤
        ((m0 / p2) % p2 + q * p1 * s) % (q * p2) ∧
      ((m0 / p2) % p2 + q * p1 * s) % (q * p2) <
        (((q - (m0.factorial.factorization p2) % q) % q) + 1) * p2 := by
  rw [val_shift_p2_block_exact hp2 hcarry]
  set v0 := m0.factorial.factorization p2
  set c0 := (m0 / p2) % p2
  set f := (c0 + q * p1 * s) / p2
  set r0 := (q - v0 % q) % q
  have hr0_lt : r0 < q := Nat.mod_lt _ hq
  rw [← mod_q_floor_div_iff_mod_qp2 hp2.pos hq hr0_lt]
  have hmod_step : (v0 + q * p1 * s + f) % q = (v0 % q + f % q) % q := by
    have hmul : q * p1 * s = q * (p1 * s) := by ring
    rw [Nat.add_mod, Nat.add_mod v0 (q * p1 * s), hmul, Nat.mul_mod_right, add_zero,
      Nat.mod_mod]
  rw [Nat.dvd_iff_mod_eq_zero, hmod_step]
  have hv0_lt : v0 % q < q := Nat.mod_lt _ hq
  have hf_lt : f % q < q := Nat.mod_lt _ hq
  constructor
  · intro h0
    by_cases hv : v0 % q = 0
    · have hr0_eq : r0 = 0 := by simp [r0, hv]
      rw [hv, zero_add, Nat.mod_eq_of_lt hf_lt] at h0
      rw [hr0_eq, h0]
    · have hr0_eq : r0 = q - v0 % q := by
        dsimp [r0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hr0_eq]
      by_cases hsum : v0 % q + f % q < q
      · rw [Nat.mod_eq_of_lt hsum] at h0; omega
      · have hsub : (v0 % q + f % q) % q = v0 % q + f % q - q := by
          have hdecomp : v0 % q + f % q = q + (v0 % q + f % q - q) := by omega
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h0
        have heq_q : v0 % q + f % q = q := by omega
        exact Nat.eq_sub_of_add_eq' heq_q
  · intro hf_eq
    rw [hf_eq]
    by_cases hv : v0 % q = 0
    · simp [r0, hv]
    · have hr0_eq : r0 = q - v0 % q := by
        dsimp [r0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hr0_eq]
      have : v0 % q + (q - v0 % q) = q := by omega
      rw [this, Nat.mod_self]

/-- **5. Zero-Correlation Carry-Hit Band Inclusion Mod $p_2^3$:**
If a chunk starting at `m` of length `S0` with step `q * p1 * p2` hits a carry past `p2^3`
(`(m / p2) % p2 ^ 2 + S0 * q * p1 ≥ p2 ^ 2`), and `2 * Δ < p2 ^ 3` where `Δ = S0 * q * p1 * p2`,
then EVERY element `m + s' * q * p1 * p2` (`s' < S0`) in that chunk satisfies
`(m + s' * q * p1 * p2) % p2 ^ 3 < Δ ∨ p2 ^ 3 - Δ ≤ (m + s' * q * p1 * p2) % p2 ^ 3`. -/
theorem carry_hit_mod_cube_band {p2 q p1 S0 m s' : ℕ} (hp2 : 2 ≤ p2)
    (hsmall : 2 * (S0 * q * p1 * p2) < p2 ^ 3)
    (hhit : p2 ^ 2 ≤ (m / p2) % p2 ^ 2 + S0 * q * p1)
    (hs' : s' < S0) :
    (m + s' * q * p1 * p2) % p2 ^ 3 < S0 * q * p1 * p2 ∨
      p2 ^ 3 - S0 * q * p1 * p2 ≤ (m + s' * q * p1 * p2) % p2 ^ 3 := by
  set Δ := S0 * q * p1 * p2
  have hp2_pos : 0 < p2 := by omega
  have hp2_sq_pos : 0 < p2 ^ 2 := pow_pos hp2_pos 2
  have hp2_cube_pos : 0 < p2 ^ 3 := pow_pos hp2_pos 3
  set r := m % p2 ^ 3
  have hr_lt : r < p2 ^ 3 := Nat.mod_lt m hp2_cube_pos
  have hr_div : r / p2 = (m / p2) % p2 ^ 2 := by
    have hm : m = p2 ^ 3 * (m / p2 ^ 3) + r := (Nat.div_add_mod m (p2 ^ 3)).symm
    have hm_div : m / p2 = p2 ^ 2 * (m / p2 ^ 3) + r / p2 := by
      calc m / p2 = (p2 * (p2 ^ 2 * (m / p2 ^ 3)) + r) / p2 := by congr 1; ring_nf; linarith
        _ = p2 ^ 2 * (m / p2 ^ 3) + r / p2 := Nat.mul_add_div hp2_pos _ _
    have hrdiv_lt : r / p2 < p2 ^ 2 := (Nat.div_lt_iff_lt_mul hp2_pos).mpr (by
      calc r < p2 ^ 3 := hr_lt
        _ = p2 ^ 2 * p2 := by ring)
    rw [hm_div, Nat.mul_add_mod, Nat.mod_eq_of_lt hrdiv_lt]
  have hr_ge : p2 ^ 3 - Δ ≤ r := by
    have h1 : p2 ^ 2 ≤ r / p2 + S0 * q * p1 := by rw [hr_div]; exact hhit
    have h2 : p2 ^ 3 ≤ (r / p2) * p2 + Δ := by
      have : p2 ^ 2 * p2 ≤ (r / p2 + S0 * q * p1) * p2 := Nat.mul_le_mul_right p2 h1
      calc p2 ^ 3 = p2 ^ 2 * p2 := by ring
        _ ≤ (r / p2 + S0 * q * p1) * p2 := this
        _ = (r / p2) * p2 + Δ := by dsimp [Δ]; ring
    have h3 : (r / p2) * p2 ≤ r := Nat.div_mul_le_self r p2
    omega
  have hstep_le : s' * q * p1 * p2 ≤ Δ := by
    dsimp [Δ]
    have hle : s' ≤ S0 := Nat.le_of_lt hs'
    have h1 : s' * q ≤ S0 * q := Nat.mul_le_mul_right q hle
    have h2 : s' * q * p1 ≤ S0 * q * p1 := Nat.mul_le_mul_right p1 h1
    exact Nat.mul_le_mul_right p2 h2
  have hstep_lt : s' * q * p1 * p2 < Δ ∨ (q * p1 = 0) := by
    by_cases hqp : q * p1 = 0
    · right; exact hqp
    · left
      have hqp_pos : 0 < q * p1 * p2 := Nat.mul_pos (Nat.pos_of_ne_zero hqp) hp2_pos
      calc s' * q * p1 * p2 = s' * (q * p1 * p2) := by ring
        _ < S0 * (q * p1 * p2) := Nat.mul_lt_mul_of_pos_right hs' hqp_pos
        _ = Δ := by dsimp [Δ]; ring
  have hmod_eq : (m + s' * q * p1 * p2) % p2 ^ 3 = (r + s' * q * p1 * p2) % p2 ^ 3 := by
    simp [r, Nat.add_mod]
  rw [hmod_eq]
  rcases hstep_lt with hlt | hzero
  · by_cases hwrap : r + s' * q * p1 * p2 < p2 ^ 3
    · right
      rw [Nat.mod_eq_of_lt hwrap]
      omega
    · left
      have hsub : (r + s' * q * p1 * p2) % p2 ^ 3 = r + s' * q * p1 * p2 - p2 ^ 3 := by
        have hdecomp : r + s' * q * p1 * p2 = p2 ^ 3 + (r + s' * q * p1 * p2 - p2 ^ 3) := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      omega
  · have hzero' : s' * q * p1 * p2 = 0 := by
      calc s' * q * p1 * p2 = s' * (q * p1) * p2 := by ring
        _ = 0 := by rw [hzero]; ring
    have hΔ0 : Δ = 0 := by
      calc Δ = S0 * (q * p1) * p2 := by dsimp [Δ]; ring
        _ = 0 := by rw [hzero]; ring
    right
    rw [hzero', add_zero, Nat.mod_eq_of_lt hr_lt]
    omega

end Erdos1108
