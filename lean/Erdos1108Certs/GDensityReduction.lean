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


/-- The common valuation vanishes precisely at prime successors of positive indices. -/
theorem GVal_eq_zero_iff_succ_prime {m : ℕ} (hm : 1 ≤ m) :
    GVal m = 0 ↔ (m + 1).Prime := by
  constructor
  · intro h
    by_contra hn
    let p := (m + 1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ≤ m := Nat.lt_succ_iff.mp ((Nat.not_prime_iff_minFac_lt (by omega)).mp hn)
    have hmem : p ∈ (m + 1).primeFactors :=
      hp.mem_primeFactors (Nat.minFac_dvd _) (by omega)
    have hzero := Finset.gcd_eq_zero_iff.mp h p hmem
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp] at hzero
    have hpos : 1 ≤ m.factorial.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero m)).mp
        (by simpa only [pow_one] using hp.dvd_factorial.mpr hpm)
    omega
  · intro hp
    rw [GVal, hp.primeFactors, Finset.gcd_singleton, normalize_eq, Nat.padicValNat_def,
      ← Nat.factorization_def _ hp]
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_succ_le_self m)
      (hp.dvd_factorial.mp h))

/-- The common valuation divides the signed difference of the two digit sums. -/
theorem GVal_dvd_digit_sum_sub {m p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hd1 : p1 ∣ m + 1) (hd2 : p2 ∣ m + 1) :
    (GVal m : ℤ) ∣ ((Nat.digits p2 m).sum : ℤ) - ((Nat.digits p1 m).sum : ℤ) := by
  have hdigit (p : ℕ) (hp : p.Prime) (hd : p ∣ m + 1) :
      (GVal m : ℤ) ∣ (m : ℤ) - ((Nat.digits p m).sum : ℤ) := by
    have hg : GVal m ∣ m.factorial.factorization p := by
      rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
      exact Finset.gcd_dvd (hp.mem_primeFactors hd (by omega))
    have hnat : GVal m ∣ m - (Nat.digits p m).sum := by
      rw [← Nat.sub_one_mul_factorization_factorial hp]
      exact dvd_mul_of_dvd_right hg _
    rw [← Nat.cast_sub (Nat.digit_sum_le p m)]
    exact Int.ofNat_dvd.mpr hnat
  have h := dvd_sub (hdigit p1 hp1 hd1) (hdigit p2 hp2 hd2)
  convert h using 1
  ring

private theorem sum_range_getD_eq_sum_mapIdx (l : List ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ j ∈ Finset.range l.length, f j (l.getD j 0)) = (l.mapIdx f).sum := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.mapIdx_cons, List.sum_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]
    exact Nat.add_comm _ _

/-- Modulo the predecessor of the prime, each digit contributes its value times its exponent. -/
theorem padicValNat_factorial_mod_pred {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p m.factorial ≡
      (∑ j ∈ Finset.range (Nat.digits p m).length, j * (Nat.digits p m).getD j 0)
        [MOD (p - 1)] := by
  let l := Nat.digits p m
  let geom (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, p ^ i
  have hsum : (∑ j ∈ Finset.range l.length, l.getD j 0) = l.sum := by
    rw [sum_range_getD_eq_sum_mapIdx l (fun _ a => a)]
    have hid : l.mapIdx (fun _ a => a) = l := by
      apply List.mapIdx_eq_iff.mpr
      intro i
      simp
    rw [hid]
  have hvalue : (∑ j ∈ Finset.range l.length, l.getD j 0 * p ^ j) = m := by
    rw [sum_range_getD_eq_sum_mapIdx l (fun j a => a * p ^ j)]
    exact Nat.eq_mapIdx_digits_sum p m
  have hexpand : (∑ j ∈ Finset.range l.length, l.getD j 0 * p ^ j) =
      ∑ j ∈ Finset.range l.length, (l.getD j 0 + (p - 1) * (geom j * l.getD j 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    have hgeom : geom j * (p - 1) = p ^ j - 1 := geom_sum_mul_of_one_le hp.one_lt.le j
    have hpow : p ^ j = geom j * (p - 1) + 1 := by
      rw [hgeom, Nat.sub_add_cancel (pow_pos hp.pos j)]
    rw [hpow]
    ring
  rw [hvalue, Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hexpand
  have hval : padicValNat p m.factorial =
      ∑ j ∈ Finset.range l.length, geom j * l.getD j 0 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    apply Nat.eq_of_mul_eq_mul_left hp.pred_pos
    have hleg := Nat.sub_one_mul_factorization_factorial (n := m) hp
    exact hleg.trans ((congrArg (fun n : ℕ => n - l.sum) hexpand).trans
      (Nat.add_sub_cancel_left _ _))
  rw [hval]
  apply Nat.ModEq.sum
  intro j _
  have hgeom : geom j ≡ j [MOD (p - 1)] := by
    have hpmod : p ≡ 1 [MOD (p - 1)] := Nat.modEq_sub hp.one_lt.le
    simpa [geom] using
      (Nat.ModEq.sum (s := Finset.range j) (fun i _ => hpmod.pow i))
  exact hgeom.mul_right _

/-- The weighted digit congruence also holds modulo every divisor of the predecessor. -/
theorem padicValNat_factorial_mod_dvd {p q : ℕ} (hp : p.Prime) (hq : q ∣ p - 1) (m : ℕ) :
    padicValNat p m.factorial ≡
      (∑ j ∈ Finset.range (Nat.digits p m).length, j * (Nat.digits p m).getD j 0) [MOD q] :=
  (padicValNat_factorial_mod_pred hp m).of_dvd hq

end Erdos1108
