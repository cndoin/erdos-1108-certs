module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section
namespace Erdos1108.Spectral

variable {n K Q x j p : ℕ}

theorem orders (hx : 0 < x) (hj : 0 < j) (hk : 0 < K) (hq : 0 < Q)
    (hd : K^3 ∣ n.factorial) (he : n.factorial * Q = K * (x*j)) (p : ℕ) :
    3 * K.factorization p ≤ n.factorial.factorization p ∧
    n.factorial.factorization p + Q.factorization p =
      K.factorization p + (x.factorization p + j.factorization p) := by
  have hd' := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hk.ne')
    (Nat.factorial_ne_zero n)).mpr hd p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd'
  refine ⟨hd', ?_⟩
  have h := congrArg (fun t : ℕ => t.factorization p) he
  simpa only [Nat.factorization_mul (Nat.factorial_ne_zero n) hq.ne',
    Nat.factorization_mul hk.ne' (mul_ne_zero hx.ne' hj.ne'),
    Nat.factorization_mul hx.ne' hj.ne', Finsupp.add_apply] using h

private theorem blocks {b : ℕ} (hp : p.Prime) (h : p*b ≤ n) :
    b ≤ n.factorial.factorization p := by
  have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*b))
    (Nat.factorial_ne_zero n)).mpr (Nat.factorial_dvd_factorial h) p
  rw [Nat.factorization_factorial_mul hp] at hle
  omega

theorem small_orders (hn : 30 ≤ n) (hx : 0 < x) (hj : 0 < j) (hk : 0 < K) (hq : 0 < Q)
    (hd : K^3 ∣ n.factorial) (he : n.factorial * Q = K * (x*j)) :
    2 ≤ x.factorization 2 + j.factorization 2 ∧
    5 ≤ x.factorization 3 + j.factorization 3 := by
  have h2 := blocks (n := n) (b := 10) Nat.prime_two (by omega)
  have h3 := blocks (n := n) (b := 10) Nat.prime_three (by omega)
  have := orders hx hj hk hq hd he 2
  have := orders hx hj hk hq hd he 3
  omega

/-- Q pays for every new prime and for any new valuation of one. -/
theorem prime_expenses (hx : 0 < x) (hj : 0 < j) (hk : 0 < K) (hq : 0 < Q)
    (hd : K^3 ∣ n.factorial) (he : n.factorial * Q = K * (x*j)) (hp : p.Prime) :
    let k := x.factorization p + j.factorization p
    (0 < k → 1 ≤ (primorial n * Q).factorization p) ∧
    (k = 1 → 1 ≤ (n.choose (n/2) * (n+1) * Q).factorization p) := by
  have hs := orders hx hj hk hq hd he p
  have hpos := Nat.choose_pos (Nat.div_le_self n 2)
  have ha := hp.factorization_pos_of_dvd (mul_ne_zero (primorial_ne_zero n) hq.ne')
  have hb := hp.factorization_pos_of_dvd
    (mul_ne_zero (mul_ne_zero hpos.ne' (Nat.succ_ne_zero n)) hq.ne')
  by_cases hdq : p ∣ Q
  · exact ⟨fun _ => ha (dvd_mul_of_dvd_right hdq _), fun _ => hb (dvd_mul_of_dvd_right hdq _)⟩
  have hzero := Nat.factorization_eq_zero_of_not_dvd hdq
  have hlim : 0 < x.factorization p + j.factorization p → p ≤ n := by
    intro h
    by_contra! hn
    have := Nat.factorization_factorial_eq_zero_of_lt hn
    omega
  refine ⟨fun h => ha (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr (hlim h)) _), ?_⟩
  intro h
  have lo : n/2 < p := by
    by_contra! hle
    have := blocks (n := n) (b := 2) hp (by omega)
    omega
  apply hb
  apply dvd_mul_of_dvd_left
  by_cases hr : n - n/2 < p
  · exact dvd_mul_of_dvd_left (hp.dvd_choose lo hr (hlim (by omega))) _
  · exact dvd_mul_of_dvd_right (show p ∣ n+1 from ⟨2, by omega⟩) _

end Erdos1108.Spectral
#print axioms Erdos1108.Spectral.orders
#print axioms Erdos1108.Spectral.small_orders
#print axioms Erdos1108.Spectral.prime_expenses
