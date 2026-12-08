import Erdos1108Certs.InfiniteFamilies

namespace Erdos1108

open scoped BigOperators

/-- The gcd of the factorial valuations at the prime divisors of the next index. -/
def GVal (m : ℕ) : ℕ :=
  (m + 1).primeFactors.gcd (fun p => padicValNat p m.factorial)

private theorem digits_sum_pow_mul_sub_one {b a : ℕ} (hb : 1 < b) (ha : 0 < a)
    (t : ℕ) :
    (Nat.digits b (b ^ t * a - 1)).sum = (Nat.digits b (a - 1)).sum + t * (b - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpos : 0 < b ^ t * a := Nat.mul_pos (pow_pos (by omega) _) ha
    have hmul : b * (b ^ t * a - 1) = b * (b ^ t * a) - b := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hn : b ^ (t + 1) * a - 1 = (b - 1) + b * (b ^ t * a - 1) := by
      rw [pow_succ', mul_assoc, hmul]
      have := Nat.le_mul_of_pos_right b hpos
      omega
    rw [hn, Nat.digits_add b hb _ _ (by omega) (Or.inl (by omega))]
    simp only [List.sum_cons, ih, Nat.succ_mul]
    omega

private theorem geom_sum_lower {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    k + 1 + p + k ≤ ∑ i ∈ Finset.range (k + 2), p ^ i := by
  induction k with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    change k + 1 + 1 + p + (k + 1) ≤ ∑ i ∈ Finset.range (k + 2 + 1), p ^ i
    rw [Finset.sum_range_succ]
    have hpow : 2 ≤ p ^ (k + 2) := hp.trans (by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ k + 2)))
    omega

/-- The prime-power formula and its valuation-one classification. -/
theorem prime_power_GVal_eq_one_iff {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    GVal (p ^ e - 1) = (∑ i ∈ Finset.range e, p ^ i) - e ∧
    (GVal (p ^ e - 1) = 1 ↔ p = 2 ∧ e = 2) := by
  have hp1 := hp.one_lt
  have hnext : p ^ e - 1 + 1 = p ^ e := Nat.sub_add_cancel (pow_pos hp.pos _)
  have hval : GVal (p ^ e - 1) = (∑ i ∈ Finset.range e, p ^ i) - e := by
    rw [GVal, hnext, Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp]
    simp only [Finset.gcd_singleton, normalize_eq]
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    have hdigits : (Nat.digits p (p ^ e - 1)).sum = e * (p - 1) := by
      simpa using digits_sum_pow_mul_sub_one hp1 (a := 1) Nat.one_pos e
    have hlegendre := Nat.sub_one_mul_factorization_factorial (n := p ^ e - 1) hp
    rw [hdigits] at hlegendre
    have hgeom := geom_sum_mul_of_one_le (by omega : 1 ≤ p) e
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
    calc
      _ = (p ^ e - 1) - e * (p - 1) := hlegendre
      _ = ((∑ i ∈ Finset.range e, p ^ i) * (p - 1)) - e * (p - 1) :=
        congrArg (fun n => n - e * (p - 1)) hgeom.symm
      _ = _ := by rw [← Nat.sub_mul, Nat.mul_comm]
  refine ⟨hval, ?_⟩
  rw [hval]
  constructor
  · intro h
    have hl := geom_sum_lower hp.two_le (e - 2)
    rw [Nat.sub_add_cancel he] at hl
    omega
  · rintro ⟨rfl, rfl⟩
    norm_num [Finset.sum_range_succ]

/-- An odd prime paired with the factor two gives gcd one. -/
theorem two_mul_prime_GVal_eq_one {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    GVal (2 * p - 1) = 1 := by
  have hnext : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (Nat.mul_pos (by decide) hp.pos)
  rw [GVal, hnext, Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hp.ne_zero,
    Nat.prime_two.primeFactors, hp.primeFactors, Finset.singleton_union, Finset.gcd_insert]
  have hv : padicValNat p (2 * p - 1).factorial = 1 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp,
      factorization_factorial_two_mul_prime_sub_one p hp]
  simp [Finset.gcd_singleton, hv]

/-- The two prime valuations, the binary digit sum, and their gcd for a power-of-two multiplier. -/
theorem pow2_mul_prime_GVal_reduction {t p : ℕ} (ht : 1 ≤ t) (hp : p.Prime)
    (htp : 2 ^ t < p) :
    let m := 2 ^ t * p - 1
    padicValNat p m.factorial = 2 ^ t - 1 ∧
    (Nat.digits 2 m).sum = (Nat.digits 2 (p - 1)).sum + t ∧
    padicValNat 2 m.factorial = 2 ^ t * p - 1 - t - (Nat.digits 2 (p - 1)).sum ∧
    GVal m = Nat.gcd (2 ^ t - 1) (2 ^ t * p - 1 - t - (Nat.digits 2 (p - 1)).sum) := by
  dsimp only
  have hvalp : padicValNat p (2 ^ t * p - 1).factorial = 2 ^ t - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, pow_succ']
    exact factorization_factorial_even_mul_prime_sub_one hp
      (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) k))
      (by simpa [pow_succ'] using htp)
  have hdigits : (Nat.digits 2 (2 ^ t * p - 1)).sum = (Nat.digits 2 (p - 1)).sum + t := by
    simpa using digits_sum_pow_mul_sub_one (b := 2) (by decide) hp.pos t
  have hval2 : padicValNat 2 (2 ^ t * p - 1).factorial =
      2 ^ t * p - 1 - t - (Nat.digits 2 (p - 1)).sum := by
    have hleg := Nat.sub_one_mul_factorization_factorial (n := 2 ^ t * p - 1) Nat.prime_two
    simp only [Nat.reduceSub, one_mul, Nat.factorization_def _ Nat.prime_two, hdigits] at hleg
    rw [Nat.padicValNat_def]
    omega
  refine ⟨hvalp, hdigits, hval2, ?_⟩
  have hnext : 2 ^ t * p - 1 + 1 = 2 ^ t * p := Nat.sub_add_cancel (Nat.mul_pos (by positivity) hp.pos)
  rw [GVal, hnext, Nat.primeFactors_mul (by positivity : 2 ^ t ≠ 0) hp.ne_zero,
    Nat.primeFactors_prime_pow (by omega : t ≠ 0) Nat.prime_two, hp.primeFactors,
    Finset.singleton_union, Finset.gcd_insert]
  simp only [Finset.gcd_singleton, normalize_eq, hvalp, hval2, gcd_eq_nat_gcd]
  exact Nat.gcd_comm _ _

end Erdos1108
