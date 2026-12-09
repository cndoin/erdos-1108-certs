import Erdos1108Certs.TwoScaleDensityOne

/-!
# Erdős #1108 — Wilson and Generalized Quotient Congruence Obstructions

`Erdos1108Certs.CongruenceObstructions`

Formalizes the modular (congruence-stripping) obstructions that complement $p$-adic valuation
locking when $k \mid v_p(m!)$ (including the prime-successor case $m = p - 1$ where $v_p(m!) = 0$):

1. `factSum_mod_prime_of_min_eq_pred`: If `p` is prime and `min S = p - 1`, then
   `(factSum S : ZMod p) = -1` (Wilson's theorem).
2. `wilson_obstruction_pow`: If `p` is an odd prime, `min S = p - 1`, `k ≥ 1`, and
   `∃ y, y ^ k = factSum S`, then `k.factorization 2 < (p - 1).factorization 2`.
3. `wilson_not_even_pow_of_mod_four_eq_three`: In particular, if `p % 4 = 3` and `2 ∣ k` (`k ≥ 1`),
   then `factSum S` is never a `k`-th power (excluding all squares for half of all prime successors).
4. `factSum_div_pow_mod_prime_of_min_eq_mul_sub_one`: For any prime `p` and `1 ≤ a ≤ p`, if
   `min S = a * p - 1`, then `p ^ (a - 1) ∣ factSum S` and
   `((factSum S / p ^ (a - 1) : ℕ) : ZMod p) = (-1)^a * (a - 1)!`.
5. `quotient_obstruction_pow`: For `1 ≤ a < p`, `min S = a * p - 1`, and `k ≥ 2`, if
   `∃ y, y ^ k = factSum S`, then `k ∣ (a - 1)` AND `(-1)^a * (a - 1)!` is a `k`-th power
   residue modulo `p`.
6. `quotient_not_sq_three_mul_prime`: Concrete family where square valuation-locking fails
   (`v_p((3p - 1)!) = 2` is even): if `p` is prime with `p % 8 = 5 ∨ p % 8 = 7` and
   `min S = 3 * p - 1`, then `factSum S` is never a square (since `(-1)^3 * 2! = -2` is a
   quadratic nonresidue mod `p`).
-/

namespace Erdos1108

open scoped BigOperators

/-- **1. Wilson congruence for `min S = p - 1`:**
If `p` is prime and `S` is nonempty with `S.min' hS = p - 1`, then `(factSum S : ZMod p) = -1`. -/
theorem factSum_mod_prime_of_min_eq_pred {S : Finset ℕ} (hS : S.Nonempty) {p : ℕ} (hp : p.Prime)
    (hmin : S.min' hS = p - 1) :
    (factSum S : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmem : p - 1 ∈ S := by rw [← hmin]; exact Finset.min'_mem S hS
  have hsplit : factSum S = (p - 1).factorial + ∑ n ∈ S.erase (p - 1), n.factorial := by
    unfold factSum
    exact (Finset.add_sum_erase S Nat.factorial hmem).symm
  rw [hsplit, Nat.cast_add, Nat.cast_sum]
  have htail : ∑ n ∈ S.erase (p - 1), (n.factorial : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_mem : n ∈ S := Finset.mem_of_mem_erase hn
    have hn_ne : n ≠ p - 1 := Finset.ne_of_mem_erase hn
    have hn_ge : p - 1 ≤ n := by rw [← hmin]; exact Finset.min'_le S n hn_mem
    have hp_le_n : p ≤ n := by have := hp.two_le; omega
    have hdvd : p ∣ n.factorial := hp.dvd_factorial.mpr hp_le_n
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [htail, add_zero]
  exact ZMod.wilsons_lemma p

/-- **2. Wilson 2-adic exponent obstruction (`m = p - 1`, odd prime `p`):**
If `p` is an odd prime, `S` is nonempty with `S.min' hS = p - 1`, `1 ≤ k`, and
`∃ y : ℕ, y ^ k = factSum S`, then `k.factorization 2 < (p - 1).factorization 2`. -/
theorem wilson_obstruction_pow {S : Finset ℕ} (hS : S.Nonempty) {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hmin : S.min' hS = p - 1) (hk : 1 ≤ k)
    (hpow : ∃ y : ℕ, y ^ k = factSum S) :
    k.factorization 2 < (p - 1).factorization 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hpow with ⟨y, hy⟩
  have hcongr : (y : ZMod p) ^ k = -1 := by
    have h1 := factSum_mod_prime_of_min_eq_pred hS hp hmin
    rw [← hy, Nat.cast_pow] at h1
    exact h1
  by_contra hnotlt
  have hle : (p - 1).factorization 2 ≤ k.factorization 2 := Nat.le_of_not_lt hnotlt
  set e := (p - 1).factorization 2
  have hpm1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have h2e_dvd_pm1 : 2 ^ e ∣ p - 1 := Nat.ordProj_dvd (p - 1) 2
  have h2e_dvd_k : 2 ^ e ∣ k := by
    have hk_ne : k ≠ 0 := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_ne).mpr hle
  rcases h2e_dvd_pm1 with ⟨d, hd⟩
  rcases h2e_dvd_k with ⟨k', hk'⟩
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2d with ⟨d', rfl⟩
    have hpow_dvd : 2 ^ (e + 1) ∣ p - 1 := ⟨d', by rw [hd, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpm1_ne).mp hpow_dvd
    omega
  have hy_ne : (y : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : k ≠ 0)] at hcongr
    have : (1 : ZMod p) = 0 := by
      have := congr_arg Neg.neg hcongr
      simpa using this.symm
    exact one_ne_zero this
  have hflt : (y : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have hlhs : ((y : ZMod p) ^ k) ^ d = 1 := by
    rw [← pow_mul, show k * d = (p - 1) * k' by rw [hk', hd]; ring, pow_mul, hflt, one_pow]
  have hrhs : (-1 : ZMod p) ^ d = -1 := Odd.neg_one_pow hd_odd
  rw [hcongr, hrhs] at hlhs
  have h2zero : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [hlhs]
      _ = 0 := by ring
  have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide) hpdvd2
  have := hp.two_le
  omega

/-- **3. Square / even-power Wilson exclusion for `p ≡ 3 (mod 4)`:**
If `p` is prime with `p % 4 = 3`, `S` is nonempty with `S.min' hS = p - 1`, `1 ≤ k`, and `2 ∣ k`,
then `factSum S` is not a `k`-th power. -/
theorem wilson_not_even_pow_of_mod_four_eq_three {S : Finset ℕ} (hS : S.Nonempty) {p k : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (hmin : S.min' hS = p - 1) (hk : 1 ≤ k) (heven : 2 ∣ k) :
    ¬ ∃ y : ℕ, y ^ k = factSum S := by
  intro hpow
  have hp2 : p ≠ 2 := by omega
  have hlt := wilson_obstruction_pow hS hp hp2 hmin hk hpow
  have h1_le_k : 1 ≤ k.factorization 2 := by
    have hk_ne : k ≠ 0 := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_ne).mp (by simpa using heven)
  have hnot4 : ¬ 4 ∣ p - 1 := by omega
  have hpm1_le : (p - 1).factorization 2 ≤ 1 := by
    by_contra hgt
    have h2le : 2 ≤ (p - 1).factorization 2 := by omega
    have hpm1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    have h4dvd : 2 ^ 2 ∣ p - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpm1_ne).mpr h2le
    exact hnot4 (by simpa using h4dvd)
  omega

/-- Helper: product of `p - 1` consecutive residues `∏ r ∈ Ico 1 p, (a * p + r) ≡ -1 (mod p)`. -/
private theorem prod_shift_Ico_mod_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (∏ r ∈ Finset.Ico 1 p, (a * p + r : ZMod p)) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (∏ r ∈ Finset.Ico 1 p, (a * p + r : ZMod p)) =
      (∏ r ∈ Finset.Ico 1 p, (r : ZMod p)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    simp
  rw [hcast, ← Nat.cast_prod]
  have hprod_fact : (∏ r ∈ Finset.Ico 1 p, r) = (p - 1).factorial := by
    have h1 : ∀ n : ℕ, (∏ r ∈ Finset.Ico 1 (n + 1), r) = n.factorial := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    conv_lhs => rw [hp1]
    exact h1 (p - 1)
  rw [hprod_fact]
  exact ZMod.wilsons_lemma p

/-- Helper: factorial block recurrence `((a + 1) * p - 1)! = (a * p - 1)! * (a * p) * ∏ r ∈ Ico 1 p, (a * p + r)`. -/
private theorem factorial_mul_prime_step {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    ((a + 1) * p - 1).factorial =
      (a * p - 1).factorial * (a * p) * (∏ r ∈ Finset.Ico 1 p, (a * p + r)) := by
  have hprod : ∀ m : ℕ, ((a * p) + m).factorial =
      (a * p).factorial * ∏ r ∈ Finset.Ico 1 (m + 1), (a * p + r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show a * p + (m + 1) = (a * p + m) + 1 by omega, Nat.factorial_succ, ih,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
      ring
  have hstep1 : (a * p).factorial = (a * p) * (a * p - 1).factorial := by
    have hap_pos : 1 ≤ a * p := Nat.mul_pos ha (by omega)
    conv_lhs => rw [show a * p = (a * p - 1) + 1 by omega]
    rw [Nat.factorial_succ, show (a * p - 1) + 1 = a * p by omega]
  have htop : (a + 1) * p - 1 = a * p + (p - 1) := by
    rw [Nat.add_mul, one_mul]; omega
  rw [htop, hprod (p - 1), show (p - 1) + 1 = p by omega, hstep1]
  ring

/-- Helper: exact `p`-adic divisibility and quotient mod `p` for `(a * p - 1)!` (`1 ≤ a ≤ p`). -/
private theorem factorial_mul_prime_sub_one_div_mod {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, 1 ≤ a → a ≤ p →
      p ^ (a - 1) ∣ (a * p - 1).factorial ∧
      (((a * p - 1).factorial / p ^ (a - 1) : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ a * ((a - 1).factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha hap
  induction a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [ZMod.wilsons_lemma]
    | succ k' =>
      set m := k' + 1
      have hm_ge : 1 ≤ m := by omega
      have hm_le : m ≤ p := by omega
      obtain ⟨hdvd_m, hmod_m⟩ := ih hm_ge hm_le
      have hrec := factorial_mul_prime_step hp.two_le hm_ge
      rcases hdvd_m with ⟨Q, hQ⟩
      have hpow_eq : p ^ m = p ^ (m - 1) * p := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hdiv_exact : ((m + 1) * p - 1).factorial =
          p ^ m * (Q * m * ∏ r ∈ Finset.Ico 1 p, (m * p + r)) := by
        rw [hrec, hQ, hpow_eq]; ring
      refine ⟨⟨Q * m * ∏ r ∈ Finset.Ico 1 p, (m * p + r), hdiv_exact⟩, ?_⟩
      have hQ_eq : (m * p - 1).factorial / p ^ (m - 1) = Q := by
        rw [hQ, Nat.mul_div_cancel_left Q (pow_pos hp.pos _)]
      rw [show (m + 1) - 1 = m from rfl, hdiv_exact,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
      push_cast
      rw [← hQ_eq, hmod_m, prod_shift_Ico_mod_prime hp m]
      have hfact : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.factorial_succ, show (m - 1) + 1 = m by omega]
      rw [hfact]
      push_cast
      rw [pow_succ]
      ring

/-- **4. Generalized Wilson-Kummer Quotient Congruence (`min S = a * p - 1`, `1 ≤ a ≤ p`):**
For any prime `p`, `1 ≤ a ≤ p`, and nonempty `S` with `S.min' hS = a * p - 1`, we have
`p ^ (a - 1) ∣ factSum S` and
`((factSum S / p ^ (a - 1) : ℕ) : ZMod p) = (-1 : ZMod p) ^ a * ((a - 1).factorial : ZMod p)`. -/
theorem factSum_div_pow_mod_prime_of_min_eq_mul_sub_one {S : Finset ℕ} (hS : S.Nonempty)
    {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) (hmin : S.min' hS = a * p - 1) :
    p ^ (a - 1) ∣ factSum S ∧
      ((factSum S / p ^ (a - 1) : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ a * ((a - 1).factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hdvd0, hmod0⟩ := factorial_mul_prime_sub_one_div_mod hp a ha hap
  have hmem : a * p - 1 ∈ S := by rw [← hmin]; exact Finset.min'_mem S hS
  have hsplit : factSum S = (a * p - 1).factorial + ∑ n ∈ S.erase (a * p - 1), n.factorial := by
    unfold factSum
    exact (Finset.add_sum_erase S Nat.factorial hmem).symm
  have htail_dvd : p ^ a ∣ ∑ n ∈ S.erase (a * p - 1), n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    have hn_mem : n ∈ S := Finset.mem_of_mem_erase hn
    have hn_ne : n ≠ a * p - 1 := Finset.ne_of_mem_erase hn
    have hn_ge : a * p - 1 ≤ n := by rw [← hmin]; exact Finset.min'_le S n hn_mem
    have hap_le_n : a * p ≤ n := by have := Nat.mul_pos ha hp.pos; omega
    have hv_ge : a ≤ n.factorial.factorization p := by
      have hle_div : a ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hap_le_n
      rw [factorization_factorial_eq_div_add_tail hp n, legendreTail_eq_add_div hp.two_le]
      omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.factorial_ne_zero n)).mpr hv_ge
  have hpow_step : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  rcases htail_dvd with ⟨T, hT⟩
  rcases hdvd0 with ⟨Q, hQ⟩
  have hfact_eq : factSum S = p ^ (a - 1) * (Q + p * T) := by
    rw [hsplit, hQ, hT, hpow_step]; ring
  refine ⟨⟨Q + p * T, hfact_eq⟩, ?_⟩
  rw [hfact_eq, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hQ_eq : (a * p - 1).factorial / p ^ (a - 1) = Q := by
    rw [hQ, Nat.mul_div_cancel_left Q (pow_pos hp.pos _)]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ← hQ_eq, hmod0]

/-- **5. Generalized Quotient Power Obstruction (`min S = a * p - 1`, `1 ≤ a < p`):**
If `p` is prime, `1 ≤ a < p`, `S` is nonempty with `S.min' hS = a * p - 1`, `2 ≤ k`, and
`∃ y : ℕ, y ^ k = factSum S`, then BOTH `k ∣ (a - 1)` AND `(-1)^a * (a - 1)!` is a `k`-th power
residue in `ZMod p`. -/
theorem quotient_obstruction_pow {S : Finset ℕ} (hS : S.Nonempty) {p a k : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hap : a < p) (hmin : S.min' hS = a * p - 1)
    (hk : 2 ≤ k) (hpow : ∃ y : ℕ, y ^ k = factSum S) :
    k ∣ (a - 1) ∧ ∃ z : ZMod p, z ^ k = (-1 : ZMod p) ^ a * ((a - 1).factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hdvd_fs, hmod_fs⟩ :=
    factSum_div_pow_mod_prime_of_min_eq_mul_sub_one hS hp ha (Nat.le_of_lt hap) hmin
  -- Exact valuation of factSum S at p is a - 1 (since RHS is nonzero mod p as a < p)
  have hfs_pos : 0 < factSum S := by
    have hmem : a * p - 1 ∈ S := by rw [← hmin]; exact Finset.min'_mem S hS
    have hle : (a * p - 1).factorial ≤ factSum S :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    exact lt_of_lt_of_le (Nat.factorial_pos _) hle
  have hnot_dvd_q : ¬ p ∣ (factSum S / p ^ (a - 1)) := by
    intro hdvd_q
    have hzero : ((factSum S / p ^ (a - 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_q
    rw [hmod_fs] at hzero
    have hneg_ne : (-1 : ZMod p) ^ a ≠ 0 := pow_ne_zero a (neg_ne_zero.mpr one_ne_zero)
    have hfac_zero : ((a - 1).factorial : ZMod p) = 0 := (mul_eq_zero.mp hzero).resolve_left hneg_ne
    have hpdvd : p ∣ (a - 1).factorial := (ZMod.natCast_eq_zero_iff _ _).mp hfac_zero
    have := hp.dvd_factorial.mp hpdvd
    omega
  have hv_exact : (factSum S).factorization p = a - 1 := by
    have hge : a - 1 ≤ (factSum S).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hfs_pos.ne').mp hdvd_fs
    have hlt : ¬ a ≤ (factSum S).factorization p := by
      intro hle
      have hpa : p ^ a ∣ factSum S :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp hfs_pos.ne').mpr hle
      rcases hdvd_fs with ⟨Q, hQ⟩
      have hQ_eq : factSum S / p ^ (a - 1) = Q := by
        rw [hQ, Nat.mul_div_cancel_left Q (pow_pos hp.pos _)]
      have hpow_step : p ^ a = p ^ (a - 1) * p := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      rw [hpow_step, hQ] at hpa
      have hpQ : p ∣ Q := (mul_dvd_mul_iff_left (pow_pos hp.pos _).ne').mp hpa
      exact hnot_dvd_q (by rw [hQ_eq]; exact hpQ)
    omega
  rcases hpow with ⟨y, hy⟩
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : k ≠ 0)] at hy; omega
  have hkv : k * y.factorization p = a - 1 := by
    have h1 := congr_arg (fun n => n.factorization p) hy
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hv_exact] at h1
    exact h1
  refine ⟨⟨y.factorization p, hkv.symm⟩, ?_⟩
  set e := y.factorization p
  have hpe_dvd_y : p ^ e ∣ y := Nat.ordProj_dvd y p
  rcases hpe_dvd_y with ⟨z, hz⟩
  have hquot : factSum S / p ^ (a - 1) = z ^ k := by
    have h1 : factSum S = p ^ (a - 1) * z ^ k := by
      rw [← hy, hz, mul_pow, ← pow_mul, mul_comm e k, hkv]
    rw [h1, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  refine ⟨(z : ZMod p), ?_⟩
  rw [← Nat.cast_pow, ← hquot, hmod_fs]

/-- **6. Concrete square exclusion where valuation locking fails (`m = 3p - 1`, `v_p(m!) = 2`):**
If `p` is prime with `p % 8 = 5 ∨ p % 8 = 7` and `S` is nonempty with `S.min' hS = 3 * p - 1`,
then `factSum S` is never a square (since `(-1)^3 * 2! = -2` is a quadratic nonresidue mod `p`). -/
theorem quotient_not_sq_three_mul_prime {S : Finset ℕ} (hS : S.Nonempty) {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 5 ∨ p % 8 = 7) (hmin : S.min' hS = 3 * p - 1) :
    ¬ ∃ y : ℕ, y ^ 2 = factSum S := by
  have : Fact p.Prime := ⟨hp⟩
  intro hpow
  have hp_gt3 : 3 < p := by have := hp.two_le; omega
  obtain ⟨_, ⟨z, hz⟩⟩ :=
    quotient_obstruction_pow hS hp (by decide : 1 ≤ 3) hp_gt3 hmin (by decide : 2 ≤ 2) hpow
  have hz_neg2 : IsSquare (-2 : ZMod p) := by
    refine ⟨z, ?_⟩
    have hsimp : (-1 : ZMod p) ^ 3 * ((3 - 1).factorial : ZMod p) = -2 := by norm_num
    rw [hsimp] at hz
    rw [← sq]
    exact hz.symm
  have hp2 : p ≠ 2 := by omega
  have hleg_one : legendreSym p (-2 : ℤ) = 1 := by
    have hne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have : (2 : ZMod p) = 0 := by
        have := congr_arg Neg.neg h0
        simpa using this
      have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using this)
      have := Nat.le_of_dvd (by decide) hpdvd2
      omega
    exact (legendreSym.eq_one_iff p hne).mpr (by simpa using hz_neg2)
  have hleg_split : legendreSym p (-2 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (2 : ℤ) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * (2 : ℤ) by ring, legendreSym.mul]
  rw [hleg_split, legendreSym.at_neg_one hp2, legendreSym.at_two hp2] at hleg_one
  rcases hp8 with h5 | h7
  · have h4 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, show p % 4 = 1 by omega]; rfl
    have h8 : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod p 8, h5]; rfl
    rw [h4, h8] at hleg_one
    norm_num [ZMod.χ₄, ZMod.χ₈] at hleg_one
  · have h4 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, show p % 4 = 3 by omega]; rfl
    have h8 : (p : ZMod 8) = 7 := by rw [← ZMod.natCast_mod p 8, h7]; rfl
    rw [h4, h8] at hleg_one
    norm_num [ZMod.χ₄, ZMod.χ₈] at hleg_one

end Erdos1108
