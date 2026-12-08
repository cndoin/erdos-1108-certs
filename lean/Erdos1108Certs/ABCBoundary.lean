import Mathlib

namespace Erdos1108

open scoped BigOperators

/-- Radical of a natural number: product of its distinct prime divisors. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- For every nonzero natural number, `rad n ∣ n` and hence `rad n ≤ n`. -/
theorem rad_dvd_self (n : ℕ) : rad n ∣ n := by
  unfold rad
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact Nat.prod_primeFactors_dvd n

theorem rad_le_self {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd_self n)

/-- Exact algebraic reduction step in the ABC top-gap bound:
dividing `A` by `g = gcd(A, B)` satisfies `g * rad(A / g) ≤ A`. -/
theorem gcd_mul_rad_div_le {A B : ℕ} (hA : 0 < A) :
    Nat.gcd A B * rad (A / Nat.gcd A B) ≤ A := by
  set g := Nat.gcd A B
  have hg_dvd : g ∣ A := Nat.gcd_dvd_left A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hq_pos : 0 < A / g := Nat.div_pos (Nat.le_of_dvd hA hg_dvd) hg_pos
  calc
    g * rad (A / g) ≤ g * (A / g) := Nat.mul_le_mul_left g (rad_le_self hq_pos)
    _ = A := Nat.mul_div_cancel' hg_dvd

private theorem prod_Icc_one_eq_factorial (m : ℕ) :
    ∏ x ∈ Finset.Icc 1 m, x = m.factorial := by
  have hEq : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hEq]
  exact Finset.prod_Ico_id_eq_factorial m

/-- Every composite integer `N ≥ 6` divides `(N - 1)!`. -/
theorem dvd_pred_factorial_of_composite {N : ℕ} (hN : 6 ≤ N) (hcomp : ¬ N.Prime) :
    N ∣ (N - 1).factorial := by
  have h1lt : 1 < N := by omega
  obtain ⟨d, hd_dvd, hd_ne1, hd_neN⟩ := (Nat.not_prime_iff_exists_dvd_ne (by omega : 2 ≤ N)).mp hcomp
  set q := N / d
  have hmul : d * q = N := Nat.mul_div_cancel' hd_dvd
  have hd_ge2 : 2 ≤ d := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    omega
  have hd_lt : d < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hd_neN
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq_le1 : q ≤ 1 := by omega
    have : d * q ≤ d * 1 := Nat.mul_le_mul_left d hq_le1
    omega
  have hq_lt : q < N := by
    have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd_ge2
    omega
  by_cases hne : d ≠ q
  · -- Distinct factors `d ≠ q` in `[1, N - 1]`, so `d * q ∣ (N - 1)!`
    have hsub : ({d, q} : Finset ℕ) ⊆ Finset.Icc 1 (N - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]
      rcases hx with rfl | rfl <;> omega
    have hprod_dvd : (∏ x ∈ ({d, q} : Finset ℕ), x) ∣ ∏ x ∈ Finset.Icc 1 (N - 1), x :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_pair hne, hmul] at hprod_dvd
    have hfact : ∏ x ∈ Finset.Icc 1 (N - 1), x = (N - 1).factorial :=
      prod_Icc_one_eq_factorial (N - 1)
    simpa [hfact] using hprod_dvd
  · -- Square case `N = d^2` with `d ≥ 3` (since `N ≥ 6`), so `d < 2 * d < d^2 = N`
    push Not at hne
    have hd_ge3 : 3 ≤ d := by
      by_contra hlt
      have hd2 : d = 2 := by omega
      have hN4 : N = 4 := by rw [← hmul, ← hne, hd2]
      omega
    have h2d_lt : 2 * d < N := by
      have h1 : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd_ge3
      have h2 : d * d = N := by
        calc
          d * d = d * q := by rw [hne]
          _ = N := hmul
      omega
    have hsub : ({d, 2 * d} : Finset ℕ) ⊆ Finset.Icc 1 (N - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]
      rcases hx with rfl | rfl <;> omega
    have hprod_dvd : (∏ x ∈ ({d, 2 * d} : Finset ℕ), x) ∣ ∏ x ∈ Finset.Icc 1 (N - 1), x :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hne2 : d ≠ 2 * d := by omega
    rw [Finset.prod_pair hne2] at hprod_dvd
    have hfact : ∏ x ∈ Finset.Icc 1 (N - 1), x = (N - 1).factorial :=
      prod_Icc_one_eq_factorial (N - 1)
    rw [hfact] at hprod_dvd
    have hNdvd : N ∣ d * (2 * d) := by
      refine ⟨2, ?_⟩
      rw [← hmul, ← hne]
      ring
    exact dvd_trans hNdvd hprod_dvd

/-- For every composite `N ≥ 6`, the top-clustered split `A = 1 + (N - 1)!`, `B = N!` is coprime:
`Nat.Coprime (1 + (N - 1)!) N!`. -/
theorem coprime_one_add_pred_factorial_factorial {N : ℕ} (hN : 6 ≤ N) (hcomp : ¬ N.Prime) :
    Nat.Coprime (1 + (N - 1).factorial) N.factorial := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd (1 + (N - 1).factorial) N.factorial).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hp_gcd : p ∣ Nat.gcd (1 + (N - 1).factorial) N.factorial := Nat.minFac_dvd _
  have hp_A : p ∣ 1 + (N - 1).factorial := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
  have hp_B : p ∣ N.factorial := dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
  have hp_le_N : p ≤ N := hp.dvd_factorial.mp hp_B
  have hp_ne_N : p ≠ N := fun h => hcomp (h ▸ hp)
  have hp_le_pred : p ≤ N - 1 := by omega
  have hp_pred_fact : p ∣ (N - 1).factorial := hp.dvd_factorial.mpr hp_le_pred
  have hp_one : p ∣ 1 := (Nat.dvd_add_left hp_pred_fact).mp hp_A
  exact hp.not_dvd_one hp_one

end Erdos1108
