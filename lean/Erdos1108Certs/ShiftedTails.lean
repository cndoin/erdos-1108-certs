import Erdos1108Certs.GeneralPowerLocking

namespace Erdos1108

private theorem fact_dvd_of_le {a b : ℕ} (h : a ≤ b) : a.factorial ∣ b.factorial :=
  Nat.factorial_dvd_factorial h

private theorem factorization_add_of_lt_val {a b p k : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hva : a.factorization p = k) (hvb : p ^ (k + 1) ∣ b) :
    (a + b).factorization p = k := by
  have hpk_a : p ^ k ∣ a := by
    rw [hp.pow_dvd_iff_le_factorization ha, hva]
  have hpk1_na : ¬ p ^ (k + 1) ∣ a := by
    rw [hp.pow_dvd_iff_le_factorization ha, hva]
    omega
  have hpk_b : p ^ k ∣ b := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hvb
  have hpk_sum : p ^ k ∣ a + b := dvd_add hpk_a hpk_b
  have hpk1_nsum : ¬ p ^ (k + 1) ∣ a + b := by
    intro hsum
    have := (Nat.dvd_add_left hvb).mp hsum
    exact hpk1_na this
  have hsum_ne : a + b ≠ 0 := by omega
  have hle : k ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hsum_ne).mp hpk_sum
  have hlt : ¬ k + 1 ≤ (a + b).factorization p := by
    intro hge
    exact hpk1_nsum ((hp.pow_dvd_iff_le_factorization hsum_ne).mpr hge)
  omega

/-- For every `n ≥ 6`, the 2-adic valuation of `8 + n!` is identically `3`. -/
theorem eight_add_factorial_val_two {n : ℕ} (hn : 6 ≤ n) :
    (8 + n.factorial).factorization 2 = 3 := by
  have h16 : (2 : ℕ) ^ 4 ∣ n.factorial :=
    dvd_trans (by decide : (2 : ℕ) ^ 4 ∣ Nat.factorial 6) (fact_dvd_of_le hn)
  have hv8 : (8 : ℕ).factorization 2 = 3 := by
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  exact factorization_add_of_lt_val Nat.prime_two (by decide) hv8 h16

/-- For every `n ≥ 6` and every exponent `k ≥ 2` with `k ≠ 3`, `8 + n!` is not a `k`-th power. -/
theorem eight_add_factorial_not_pow_of_ne_three {n k : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k) (hk3 : k ≠ 3) :
    ¬ ∃ y : ℕ, y ^ k = 8 + n.factorial := by
  rintro ⟨y, hy⟩
  have hval := eight_add_factorial_val_two hn
  rw [← hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have hdvd : k ∣ 3 := ⟨y.factorization 2, hval.symm⟩
  have hle : k ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  interval_cases k
  · norm_num at hdvd
  · exact hk3 rfl

/-- Complete unconditional classification of `2! + 3! + n! = y^k` for `n ≥ 4`, `k ≥ 2`, `k ≠ 3`. -/
theorem eight_add_factorial_pow_complete_ne_three {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hk3 : k ≠ 3) :
    (∃ y : ℕ, y ^ k = Nat.factorial 2 + Nat.factorial 3 + n.factorial) ↔
      (n = 4 ∧ k = 5) ∨ (n = 5 ∧ k = 7) := by
  have h23 : Nat.factorial 2 + Nat.factorial 3 = 8 := by decide
  rw [h23]
  constructor
  · intro h
    by_cases h6 : 6 ≤ n
    · exact absurd h (eight_add_factorial_not_pow_of_ne_three h6 hk hk3)
    · have hlt : n = 4 ∨ n = 5 := by omega
      rcases hlt with rfl | rfl
      · rcases h with ⟨y, hy⟩
        have h32 : 8 + Nat.factorial 4 = 2 ^ 5 := by decide
        rw [h32] at hy
        have hv : (y ^ k).factorization 2 = (2 ^ 5 : ℕ).factorization 2 := congrArg (fun m => m.factorization 2) hy
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_pow Nat.prime_two] at hv
        simp only [Finsupp.single_eq_same] at hv
        have hdvd : k ∣ 5 := ⟨y.factorization 2, hv.symm⟩
        have hle : k ≤ 5 := Nat.le_of_dvd (by decide) hdvd
        interval_cases k
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases h with ⟨y, hy⟩
        have h128 : 8 + Nat.factorial 5 = 2 ^ 7 := by decide
        rw [h128] at hy
        have hv : (y ^ k).factorization 2 = (2 ^ 7 : ℕ).factorization 2 := congrArg (fun m => m.factorization 2) hy
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_pow Nat.prime_two] at hv
        simp only [Finsupp.single_eq_same] at hv
        have hdvd : k ∣ 7 := ⟨y.factorization 2, hv.symm⟩
        have hle : k ≤ 7 := Nat.le_of_dvd (by decide) hdvd
        interval_cases k
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd
        · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩

/-- For every `n ≥ 9`, the 3-adic valuation of `144 + n!` is identically `2`. -/
theorem oneFourFour_add_factorial_val_three {n : ℕ} (hn : 9 ≤ n) :
    (144 + n.factorial).factorization 3 = 2 := by
  have h27 : (3 : ℕ) ^ 3 ∣ n.factorial :=
    dvd_trans (by decide : (3 : ℕ) ^ 3 ∣ Nat.factorial 9) (fact_dvd_of_le hn)
  have hv144 : (144 : ℕ).factorization 3 = 2 := by
    have h144 : (144 : ℕ) = 3 ^ 2 * 16 := by norm_num
    rw [h144, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    have h3n16 : (16 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  exact factorization_add_of_lt_val Nat.prime_three (by decide) hv144 h27

/-- For every `n ≥ 6` and every exponent `k ≥ 3`, `4! + 5! + n!` is never a `k`-th power. -/
theorem oneFourFour_add_factorial_not_pow_of_ge_three {n k : ℕ} (hn : 6 ≤ n) (hk : 3 ≤ k) :
    ¬ ∃ y : ℕ, y ^ k = Nat.factorial 4 + Nat.factorial 5 + n.factorial := by
  have h45 : Nat.factorial 4 + Nat.factorial 5 = 144 := by decide
  rw [h45]
  rintro ⟨y, hy⟩
  by_cases h9 : 9 ≤ n
  · have hval := oneFourFour_add_factorial_val_three h9
    rw [← hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
    have hdvd : k ∣ 2 := ⟨y.factorization 3, hval.symm⟩
    have hle : k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · have hcases : n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- 144 + 6! = 864 = 2^5 * 3^3
      have h864 : 144 + Nat.factorial 6 = 2 ^ 5 * 3 ^ 3 := by decide
      rw [h864] at hy
      have hv2 : (y ^ k).factorization 2 = (2 ^ 5 * 3 ^ 3 : ℕ).factorization 2 :=
        congrArg (fun m => m.factorization 2) hy
      have hv3 : (y ^ k).factorization 3 = (2 ^ 5 * 3 ^ 3 : ℕ).factorization 3 :=
        congrArg (fun m => m.factorization 3) hy
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three] at hv2 hv3
      simp only [Finsupp.single_eq_same] at hv2 hv3
      have h32 : (Finsupp.single 3 3) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
      have h23 : (Finsupp.single 2 5) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
      rw [h32, add_zero] at hv2
      rw [h23, zero_add] at hv3
      have hd5 : k ∣ 5 := ⟨y.factorization 2, hv2.symm⟩
      have hd3 : k ∣ 3 := ⟨y.factorization 3, hv3.symm⟩
      have hle : k ≤ 3 := Nat.le_of_dvd (by decide) hd3
      have hk3 : k = 3 := by omega
      subst hk3
      norm_num at hd5
    · -- 144 + 7! = 5184 = 2^6 * 3^4
      have h5184 : 144 + Nat.factorial 7 = 2 ^ 6 * 3 ^ 4 := by decide
      rw [h5184] at hy
      have hv2 : (y ^ k).factorization 2 = (2 ^ 6 * 3 ^ 4 : ℕ).factorization 2 :=
        congrArg (fun m => m.factorization 2) hy
      have hv3 : (y ^ k).factorization 3 = (2 ^ 6 * 3 ^ 4 : ℕ).factorization 3 :=
        congrArg (fun m => m.factorization 3) hy
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three] at hv2 hv3
      simp only [Finsupp.single_eq_same] at hv2 hv3
      have h32 : (Finsupp.single 3 4) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
      have h23 : (Finsupp.single 2 6) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
      rw [h32, add_zero] at hv2
      rw [h23, zero_add] at hv3
      have hd6 : k ∣ 6 := ⟨y.factorization 2, hv2.symm⟩
      have hd4 : k ∣ 4 := ⟨y.factorization 3, hv3.symm⟩
      have hle : k ≤ 4 := Nat.le_of_dvd (by decide) hd4
      interval_cases k
      · norm_num at hd4
      · norm_num at hd6
    · -- 144 + 8! = 40464 = 3^2 * 4496 with 3 nmid 4496
      have h40464 : 144 + Nat.factorial 8 = 3 ^ 2 * 4496 := by decide
      rw [h40464] at hy
      have hv3 : (y ^ k).factorization 3 = (3 ^ 2 * 4496 : ℕ).factorization 3 :=
        congrArg (fun m => m.factorization 3) hy
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same] at hv3
      have h3n : (4496 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      rw [h3n, add_zero] at hv3
      have hd2 : k ∣ 2 := ⟨y.factorization 3, hv3.symm⟩
      have hle : k ≤ 2 := Nat.le_of_dvd (by decide) hd2
      omega

/-- Unconditional classification of all `k ≥ 4` perfect powers on the two admissible `r = 3` prefixes. -/
theorem three_term_ge_four_power_on_admissible_prefixes {n1 n2 n3 k : ℕ}
    (h12 : n1 < n2) (h23 : n2 < n3) (hk : 4 ≤ k)
    (hpref : (n1 = 2 ∧ n2 = 3) ∨ (n1 = 4 ∧ n2 = 5)) :
    (∃ y : ℕ, y ^ k = n1.factorial + n2.factorial + n3.factorial) ↔
      (n1 = 2 ∧ n2 = 3 ∧ n3 = 4 ∧ k = 5) ∨ (n1 = 2 ∧ n2 = 3 ∧ n3 = 5 ∧ k = 7) := by
  rcases hpref with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := eight_add_factorial_pow_complete_ne_three (n := n3) (k := k) (by omega) (by omega) (by omega)
    constructor
    · intro hex
      rcases h.mp hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    · rintro (⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩)
      · exact h.mpr (Or.inl ⟨rfl, rfl⟩)
      · exact h.mpr (Or.inr ⟨rfl, rfl⟩)
  · constructor
    · intro hex
      exact absurd hex (oneFourFour_add_factorial_not_pow_of_ge_three (n := n3) (k := k) (by omega) (by omega))
    · rintro (⟨h24, _, _, _⟩ | ⟨h24, _, _, _⟩) <;> omega

end Erdos1108
