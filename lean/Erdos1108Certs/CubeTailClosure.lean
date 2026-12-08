import Erdos1108Certs.AnalyticBridge

namespace Erdos1108

open scoped BigOperators

/-- **General Odd-Prime Cyclotomic Splitting Lemma:**
If `q` and `p` are primes with `¬ p ∣ q`, `¬ p ∣ b`, and `p ∣ ∑_{i < q} y^i b^{q-1-i}`,
then `q ∣ p - 1` (i.e. `p ≡ 1 (mod q)`). -/
theorem cyclotomic_prime_dvd_pred {q p b y : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hpq : ¬ p ∣ q) (hpb : ¬ p ∣ b)
    (hdvd : p ∣ ∑ i ∈ Finset.range q, y ^ i * b ^ (q - 1 - i)) :
    q ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    exact hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hsum0 : ∑ i ∈ Finset.range q, (y : ZMod p) ^ i * (b : ZMod p) ^ (q - 1 - i) = 0 := by
    have hcast : ((∑ i ∈ Finset.range q, y ^ i * b ^ (q - 1 - i) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hcast
    exact hcast
  have hyb_ne : (y : ZMod p) ≠ (b : ZMod p) := by
    intro heq
    rw [heq] at hsum0
    have hterm : ∀ i ∈ Finset.range q, (b : ZMod p) ^ i * (b : ZMod p) ^ (q - 1 - i) =
        (b : ZMod p) ^ (q - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum0
    rcases mul_eq_zero.mp hsum0 with hqzero | hbpow
    · exact hq0 hqzero
    · exact pow_ne_zero _ hb0 hbpow
  have hpow_eq : (y : ZMod p) ^ q = (b : ZMod p) ^ q := by
    have hgeom := geom_sum₂_mul (y : ZMod p) (b : ZMod p) q
    rw [hsum0, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro hyz
    rw [hyz, zero_pow hq.ne_zero] at hpow_eq
    exact pow_ne_zero _ hb0 hpow_eq.symm
  let u : (ZMod p)ˣ := Units.mk0 ((y : ZMod p) * (b : ZMod p)⁻¹) (mul_ne_zero hy0 (inv_ne_zero hb0))
  have hu_pow : u ^ q = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, u]
    rw [mul_pow, inv_pow, hpow_eq, mul_inv_cancel₀ (pow_ne_zero _ hb0)]
  have hu_ne : u ≠ 1 := by
    intro hu1
    have hval : (u : ZMod p) = 1 := congrArg Units.val hu1
    simp only [Units.val_mk0, u] at hval
    have : (y : ZMod p) = (b : ZMod p) := by
      calc (y : ZMod p) = ((y : ZMod p) * (b : ZMod p)⁻¹) * (b : ZMod p) := by
            rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
        _ = 1 * (b : ZMod p) := by rw [hval]
        _ = (b : ZMod p) := one_mul _
    exact hyb_ne this
  have hord_dvd : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu_ne (orderOf_eq_one_iff.mp h1)
  have hord_eq : orderOf u = q := (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
  exact hdvd_card

/-- For every prime `p ≡ 5 (mod 6)` and every `y : ℕ`, `p` never divides `y^2 + 2y + 4`. -/
theorem not_dvd_quad_of_mod_six_eq_five {p y : ℕ} (hp : p.Prime) (hp5 : p % 6 = 5) :
    ¬ p ∣ (y ^ 2 + 2 * y + 4) := by
  intro hdvd
  have hsum : ∑ i ∈ Finset.range 3, y ^ i * 2 ^ (3 - 1 - i) = y ^ 2 + 2 * y + 4 := by
    simp [Finset.sum_range_succ]
    ring
  rw [← hsum] at hdvd
  have hp3 : ¬ p ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  have h3dvd : 3 ∣ p - 1 := cyclotomic_prime_dvd_pred Nat.prime_three hp hp3 hp2 hdvd
  omega

/-- Algebraic factorization `n! = (y - 2) * (y^2 + 2y + 4)` whenever `8 + n! = y^3`. -/
theorem cube_tail_factorization {n y : ℕ} (hy : 8 + n.factorial = y ^ 3) :
    2 < y ∧ n.factorial = (y - 2) * (y ^ 2 + 2 * y + 4) := by
  have hfpos : 0 < n.factorial := Nat.factorial_pos n
  have hy_gt2 : 2 < y := by
    by_contra hle
    have hy2 : y ≤ 2 := by omega
    have hpow : y ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hy2 3
    omega
  refine ⟨hy_gt2, ?_⟩
  zify [hy_gt2.le] at hy ⊢
  linarith

/-- If `8 + n! = y^3` with `n ≥ 6`, then `v_2(y^2 + 2y + 4) = 2` and `2^(v_2(n!) - 2) ∣ y - 2`. -/
theorem cube_tail_two_pow_dvd {n y : ℕ} (hn : 6 ≤ n) (hy : 8 + n.factorial = y ^ 3) :
    2 ^ (n.factorial.factorization 2 - 2) ∣ y - 2 := by
  have ⟨hy2, hfac⟩ := cube_tail_factorization hy
  have h2dvd_f : 2 ∣ n.factorial :=
    dvd_trans (by decide : 2 ∣ Nat.factorial 6) (Nat.factorial_dvd_factorial hn)
  have h2dvd_y3 : 2 ∣ y ^ 3 := by
    have : 2 ∣ 8 + n.factorial := dvd_add (by decide) h2dvd_f
    rwa [hy] at this
  have h2dvd_y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow h2dvd_y3
  rcases h2dvd_y with ⟨z, rfl⟩
  have hquad : (2 * z) ^ 2 + 2 * (2 * z) + 4 = 2 ^ 2 * (z ^ 2 + z + 1) := by ring
  have hodd : ¬ 2 ∣ (z ^ 2 + z + 1) := by
    rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · intro ⟨m, hm⟩
      have : (k + k) ^ 2 + (k + k) + 1 = 2 * (2 * k ^ 2 + k) + 1 := by ring
      omega
    · intro ⟨m, hm⟩
      have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
      omega
  have hvq : ((2 * z) ^ 2 + 2 * (2 * z) + 4).factorization 2 = 2 := by
    rw [hquad, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
  have hv_sum : n.factorial.factorization 2 =
      (2 * z - 2).factorization 2 + ((2 * z) ^ 2 + 2 * (2 * z) + 4).factorization 2 := by
    rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
  have hv_sub : n.factorial.factorization 2 - 2 ≤ (2 * z - 2).factorization 2 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hv_sub

/-- If `8 + n! = y^3` with `n ≥ 6`, then `v_3(y^2 + 2y + 4) = 1` and `3^(v_3(n!) - 1) ∣ y - 2`. -/
theorem cube_tail_three_pow_dvd {n y : ℕ} (hn : 6 ≤ n) (hy : 8 + n.factorial = y ^ 3) :
    3 ^ (n.factorial.factorization 3 - 1) ∣ y - 2 := by
  have ⟨hy2, hfac⟩ := cube_tail_factorization hy
  have h3dvd_f : 3 ∣ n.factorial :=
    dvd_trans (by decide : 3 ∣ Nat.factorial 6) (Nat.factorial_dvd_factorial hn)
  have h3dvd_sub : 3 ∣ y - 2 := by
    have h3prod : 3 ∣ (y - 2) * (y ^ 2 + 2 * y + 4) := hfac ▸ h3dvd_f
    rcases Nat.prime_three.dvd_mul.mp h3prod with h | h
    · exact h
    · -- y^2 + 2y + 4 ≡ (y - 2)^2 (mod 3)
      have hrem : y ^ 2 + 2 * y + 4 = (y - 2) ^ 2 + 6 * y := by
        zify [hy2.le]; ring
      have hsq : 3 ∣ (y - 2) ^ 2 := by
        have h6 : 3 ∣ 6 * y := ⟨2 * y, by ring⟩
        have := (Nat.dvd_add_left h6).mp (hrem ▸ h)
        exact this
      exact Nat.prime_three.dvd_of_dvd_pow hsq
  rcases h3dvd_sub with ⟨m, hm⟩
  have hy_eq : y = 3 * m + 2 := by omega
  have hquad : y ^ 2 + 2 * y + 4 = 3 * (3 * m ^ 2 + 6 * m + 4) := by rw [hy_eq]; ring
  have h3ndvd : ¬ 3 ∣ (3 * m ^ 2 + 6 * m + 4) := by omega
  have hvq : (y ^ 2 + 2 * y + 4).factorization 3 = 1 := by
    rw [hquad, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd h3ndvd, add_zero]
  have hv_sum : n.factorial.factorization 3 =
      (y - 2).factorization 3 + (y ^ 2 + 2 * y + 4).factorization 3 := by
    rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
  have hv_sub : n.factorial.factorization 3 - 1 ≤ (y - 2).factorization 3 := by omega
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hv_sub

/-- For every prime `p ≡ 5 (mod 6)`, if `8 + n! = y^3`, then `p^(v_p(n!)) ∣ y - 2`. -/
theorem cube_tail_mod_six_five_pow_dvd {n y p : ℕ} (hp : p.Prime) (hp5 : p % 6 = 5)
    (hy : 8 + n.factorial = y ^ 3) :
    p ^ (n.factorial.factorization p) ∣ y - 2 := by
  have ⟨hy2, hfac⟩ := cube_tail_factorization hy
  have hndvd : ¬ p ∣ (y ^ 2 + 2 * y + 4) := not_dvd_quad_of_mod_six_eq_five hp hp5
  have hvq : (y ^ 2 + 2 * y + 4).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  have hv_sum : n.factorial.factorization p =
      (y - 2).factorization p + (y ^ 2 + 2 * y + 4).factorization p := by
    rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
  have hv_eq : n.factorial.factorization p ≤ (y - 2).factorization p := by omega
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr hv_eq

private theorem prod_prime_pow_dvd_of_forall_dvd {S : Finset ℕ} {f : ℕ → ℕ} {A : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ^ f p ∣ A) :
    (∏ p ∈ S, p ^ f p) ∣ A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ^ f a ∣ A := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p ^ f p) ∣ A :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
         (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes ha_prime hp_prime).mpr hne).pow (f a) (f p)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- **Exact Divisor Bound for `8 + n! = y^3`:**
If `8 + n! = y^3` and `n ≥ 6`, then
`2^(v_2(n!)-2) * 3^(v_3(n!)-1) * ∏_{p ≤ n, p ≡ 5 (mod 6)} p^(v_p(n!)) ≤ y - 2`. -/
theorem cube_tail_divisor_le {n y : ℕ} (hn : 6 ≤ n) (hy : 8 + n.factorial = y ^ 3) :
    2 ^ (n.factorial.factorization 2 - 2) *
      3 ^ (n.factorial.factorization 3 - 1) *
      (∏ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p % 6 = 5),
        p ^ (n.factorial.factorization p)) ≤ y - 2 := by
  have ⟨hy2, _⟩ := cube_tail_factorization hy
  set S5 := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p % 6 = 5)
  have h2dvd := cube_tail_two_pow_dvd hn hy
  have h3dvd := cube_tail_three_pow_dvd hn hy
  have h5dvd : (∏ p ∈ S5, p ^ (n.factorial.factorization p)) ∣ y - 2 := by
    refine prod_prime_pow_dvd_of_forall_dvd ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1
    · intro p hp
      have ⟨hp_prime, hp5⟩ := (Finset.mem_filter.mp hp).2
      exact cube_tail_mod_six_five_pow_dvd hp_prime hp5 hy
  have hcop23 : Nat.Coprime (2 ^ (n.factorial.factorization 2 - 2))
      (3 ^ (n.factorial.factorization 3 - 1)) :=
    ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow _ _
  have h23dvd : 2 ^ (n.factorial.factorization 2 - 2) * 3 ^ (n.factorial.factorization 3 - 1) ∣ y - 2 :=
    hcop23.mul_dvd_of_dvd_of_dvd h2dvd h3dvd
  have hcop23_5 : Nat.Coprime
      (2 ^ (n.factorial.factorization 2 - 2) * 3 ^ (n.factorial.factorization 3 - 1))
      (∏ p ∈ S5, p ^ (n.factorial.factorization p)) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have ⟨hp_prime, hp5⟩ := (Finset.mem_filter.mp hp).2
    have hne2 : (2 : ℕ) ≠ p := by omega
    have hne3 : (3 : ℕ) ≠ p := by omega
    exact (((Nat.coprime_primes Nat.prime_two hp_prime).mpr hne2).pow _ _).mul_left
      (((Nat.coprime_primes Nat.prime_three hp_prime).mpr hne3).pow _ _)
  have hall_dvd := hcop23_5.mul_dvd_of_dvd_of_dvd h23dvd h5dvd
  exact Nat.le_of_dvd (by omega) hall_dvd

/-- Chebyshev theta function for primes `p ≡ 2 (mod 3)`, aligned with BMOR (2018) `θ(m; 3, 2)`. -/
noncomputable def chebyshevThetaMod32 (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = 2), Real.log (p : ℝ)

/-- Exact double-sum identity connecting Legendre's `⌊n/p⌋` terms to `θ(⌊n/k⌋; 3, 2)`:
`∑_{p ≤ n, p ≡ 2 (mod 3)} ⌊n/p⌋ log p = ∑_{k=1}^n θ(⌊n/k⌋; 3, 2)`. -/
theorem sum_floor_div_log_eq_sum_chebyshevThetaMod32 (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p % 3 = 2),
        ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, chebyshevThetaMod32 (n / k) := by
  set P := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p % 3 = 2)
  have hcard : ∀ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ≤ n / k), Real.log (p : ℝ) := by
    intro p hp
    have ⟨hmem, hp_prime, _⟩ := Finset.mem_filter.mp hp
    have hp_pos : 0 < p := hp_prime.pos
    have hset : (Finset.Icc 1 n).filter (fun k => p ≤ n / k) = Finset.Icc 1 (n / p) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hle⟩
        refine ⟨hk1, ?_⟩
        rw [Nat.le_div_iff_mul_le hp_pos]
        have hk_pos : 0 < k := by omega
        have := (Nat.le_div_iff_mul_le hk_pos).mp hle
        linarith
      · rintro ⟨hk1, hkle⟩
        have hle_n : k ≤ n := hkle.trans (Nat.div_le_self n p)
        refine ⟨⟨hk1, hle_n⟩, ?_⟩
        have hk_pos : 0 < k := by omega
        rw [Nat.le_div_iff_mul_le hk_pos]
        have := (Nat.le_div_iff_mul_le hp_pos).mp hkle
        linarith
    rw [hset, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hcard]
  have hswap : (∑ p ∈ P, ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ≤ n / k), Real.log (p : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ P.filter (fun p => p ≤ n / k), Real.log (p : ℝ) := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold chebyshevThetaMod32
  congr 1
  ext p
  simp only [P, Finset.mem_filter, Finset.mem_Icc]
  have hdiv_le : n / k ≤ n := Nat.div_le_self n k
  constructor
  · rintro ⟨⟨⟨h1, _⟩, hp⟩, hpk⟩
    exact ⟨⟨h1, hpk⟩, hp⟩
  · rintro ⟨⟨h1, hpk⟩, hp⟩
    exact ⟨⟨⟨h1, hpk.trans hdiv_le⟩, hp⟩, hpk⟩

private theorem pow_dvd_factorial_mul' {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, p ^ e ∣ (p * e).factorial
  | 0 => by simp
  | e + 1 => by
    have ih := pow_dvd_factorial_mul' hp e
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hmul : p * (e + 1) = (p * e + (p - 1)) + 1 := by
      rw [Nat.mul_add, mul_one]; omega
    have hle : p * e ≤ p * e + (p - 1) := by omega
    rw [pow_succ', hmul, Nat.factorial_succ, ← hmul]
    exact mul_dvd_mul (dvd_mul_right p (e + 1)) (dvd_trans ih (Nat.factorial_dvd_factorial hle))

private theorem div_le_factorization_factorial {n p : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  have hdvd : p ^ (n / p) ∣ n.factorial :=
    dvd_trans (pow_dvd_factorial_mul' hp (n / p)) (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
  exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp hdvd

private theorem two_pow_div_two_add_two_dvd :
    ∀ k : ℕ, 2 ^ ((8 + k) / 2 + 2) ∣ (8 + k).factorial
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_div_two_add_two_dvd k
    have hstep : 8 + (k + 1) = (8 + k) + 1 := by omega
    rw [hstep, Nat.factorial_succ]
    by_cases heven : 2 ∣ (8 + k) + 1
    · have hdiv : ((8 + k) + 1) / 2 + 2 = ((8 + k) / 2 + 2) + 1 := by omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul heven ih
    · have hdiv : ((8 + k) + 1) / 2 + 2 = (8 + k) / 2 + 2 := by omega
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih _

private theorem div_two_add_two_le_val_two {n : ℕ} (hn : 8 ≤ n) :
    n / 2 + 2 ≤ n.factorial.factorization 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
    (two_pow_div_two_add_two_dvd k)

/-- **End-to-End Analytic Bridge for `8 + n! = y^3` (`n ≥ 8`):**
Any solution to `8 + n! = y^3` with `n ≥ 8` must satisfy
`(v_3(n!) - 1) * log 3 + ∑_{k=1}^n θ(⌊n/k⌋; 3, 2) ≤ (1/3) * log(n! + 8)`. -/
theorem cube_tail_log_bound {n y : ℕ} (hn : 8 ≤ n) (hy : 8 + n.factorial = y ^ 3) :
    ((n.factorial.factorization 3 - 1 : ℕ) : ℝ) * Real.log 3 +
      ∑ k ∈ Finset.Icc 1 n, chebyshevThetaMod32 (n / k) ≤
      (1 / 3 : ℝ) * Real.log ((n.factorial + 8 : ℕ) : ℝ) := by
  have ⟨hy2, _⟩ := cube_tail_factorization hy
  have hdiv := cube_tail_divisor_le (by omega) hy
  set S5 := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p % 6 = 5)
  set D := 2 ^ (n.factorial.factorization 2 - 2) *
      3 ^ (n.factorial.factorization 3 - 1) *
      (∏ p ∈ S5, p ^ (n.factorial.factorization p))
  have hDpos : 0 < D := by
    refine Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) ?_
    refine Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _
  have hD_le_y : D ≤ y := le_trans hdiv (Nat.sub_le y 2)
  have hlog_D_le_y : Real.log (D : ℝ) ≤ (1 / 3 : ℝ) * Real.log ((n.factorial + 8 : ℕ) : ℝ) := by
    have hcube : (D : ℝ) ^ 3 ≤ ((n.factorial + 8 : ℕ) : ℝ) := by
      have hnat : D ^ 3 ≤ n.factorial + 8 := by
        calc D ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hD_le_y 3
          _ = 8 + n.factorial := hy.symm
          _ = n.factorial + 8 := add_comm _ _
      exact_mod_cast hnat
    have hlog_cube : Real.log ((D : ℝ) ^ 3) ≤ Real.log ((n.factorial + 8 : ℕ) : ℝ) :=
      Real.log_le_log (pow_pos (Nat.cast_pos.mpr hDpos) 3) hcube
    rw [Real.log_pow] at hlog_cube
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hlog_cube
    linarith
  have hlog_D_eq : Real.log (D : ℝ) =
      ((n.factorial.factorization 2 - 2 : ℕ) : ℝ) * Real.log 2 +
      ((n.factorial.factorization 3 - 1 : ℕ) : ℝ) * Real.log 3 +
      ∑ p ∈ S5, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hprod_ne : ((∏ p ∈ S5, p ^ (n.factorial.factorization p) : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < ∏ p ∈ S5, p ^ (n.factorial.factorization p) :=
        Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _
      exact (Nat.cast_pos.mpr hpos).ne'
    have h2ne : ((2 ^ (n.factorial.factorization 2 - 2) : ℕ) : ℝ) ≠ 0 := by positivity
    have h3ne : ((3 ^ (n.factorial.factorization 3 - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [D, Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero h2ne h3ne) hprod_ne, Real.log_mul h2ne h3ne]
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_prod]
    rw [Real.log_prod]
    · simp only [Real.log_pow]; norm_num
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos
      exact pow_ne_zero _ hp_pos.ne'
  rw [← sum_floor_div_log_eq_sum_chebyshevThetaMod32]
  -- Split P = {p ≤ n : p prime, p % 3 = 2} into {2} ∪ S5
  set P := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p % 3 = 2)
  have h2mem : 2 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, Nat.prime_two, by decide⟩
  have h2not5 : 2 ∉ S5 := by
    simp only [S5, Finset.mem_filter]
    omega
  have hP_eq : P = insert 2 S5 := by
    ext p
    simp only [P, S5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hIcc, hp_prime, hp3⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · right
        have hodd : p % 2 = 1 := by
          rcases hp_prime.eq_two_or_odd with rfl | hodd
          · exact absurd rfl h2
          · exact hodd
        exact ⟨hIcc, hp_prime, by omega⟩
    · rintro (rfl | ⟨hIcc, hp_prime, hp5⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two, by decide⟩
      · exact ⟨hIcc, hp_prime, by omega⟩
  rw [hP_eq, Finset.sum_insert h2not5]
  have h2_le : ((n / 2 : ℕ) : ℝ) * Real.log (2 : ℝ) ≤
      ((n.factorial.factorization 2 - 2 : ℕ) : ℝ) * Real.log 2 := by
    have hnat : n / 2 ≤ n.factorial.factorization 2 - 2 := by
      have := div_two_add_two_le_val_two hn; omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) (Real.log_nonneg (by norm_num))
  have h5_le : ∑ p ∈ S5, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ S5, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2.1
    have hnat : n / p ≤ n.factorial.factorization p := div_le_factorization_factorial hp_prime
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) hlog_nn
  have h2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2_cast]
  linarith

end Erdos1108
